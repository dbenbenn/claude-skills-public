"""Send a carve's timed Lean compiles to a second machine (2026-12-22, dbenbenn: "the proof queue should be able to
send work to Beelink"). `localcheck.run_lean` asks `try_run` first and compiles here whenever it answers None.

Config: $P2M_REMOTE_LEAN, default ~/.config/p2m/remote-lean.json; no file, no remote:
  {"host": "beelink",         an ssh host (keys, no prompt) whose home directory has the same path as here
   "jobs": 6,                 compiles there at once, over all carves of this machine
   "scale": 1.3,              CPU seconds here per CPU second there (measure it: calibrate())
   "accept_under": 60}        see below

**The other machine never decides a close call.** The seconds of these compiles predict prove2.me's 300 s limit and
the learned thresholds (verifierlimits) are in this machine's seconds. So a remote result counts only when it is a
clean compile (exit 0, no error line) of under `accept_under` seconds after scaling; anything else (a failure, a slow
item, which a CPU limit cuts short there, a refusal, a dropped connection) is compiled here as before. Of 63 h of
recorded carve compiles, 46 h were items under 60 s.

What the other machine needs: the same Lean toolchain (elan fetches it), and the prove2.me workspace at the same path
with the same lake-manifest.json, its .lake/packages built. The rest of a file's import closure (carve modules,
workspace builds) is sent when missing or changed, by size and mtime: the worker (WORKER, sent along with each call,
nothing to install) answers which files it lacks. After a failed connection the host is left alone for DOWN_SECS; when
its own Lean slots are all taken (lean-cap has waiters: other work runs there too), or its disk stalls (I/O pressure over
20% for a minute: q900 waited 329 s for 12 s of Lean), it answers "busy", and is left alone
for BUSY_SECS, since waiting there gains nothing.

Every remote compile is one line of ~/.local/state/p2m/remote-lean.jsonl; `python3 remotelean.py status` sums it up.
"""
import contextlib
import fcntl
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import threading
import time

DOWN_SECS, BUSY_SECS = 300, 20
SSH = ['ssh', '-T', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=5', '-o', 'ServerAliveInterval=10', '-o', 'ServerAliveCountMax=3']
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)\s*$', re.M)
DIRECT = re.compile(r'"directImports":(\[(?:\["[^"]*"(?:,(?:true|false))*\],?)*\])')

# Runs on the other machine: python3 -c WORKER ROOT. Requests and replies are one JSON line each, file bytes follow raw.
WORKER = r'''
import hashlib, json, os, re, resource, signal, shutil, subprocess, sys, tempfile, threading      # after leanpeak.py's text
ROOT = sys.argv[1]                       # '' in use; the tests put "the other machine" under a directory
I, O = sys.stdin.buffer, sys.stdout.buffer
def say(d): O.write(json.dumps(d).encode() + b'\n'); O.flush()
def refuse(why): say({'refuse': why}); sys.exit(0)
q = json.loads(I.readline())
at = lambda p: ROOT + p
try: man = hashlib.sha1(open(at(q['manifest']), 'rb').read()).hexdigest()
except OSError: man = None
if man != q['manifest_sha']: refuse('lake-manifest.json differs')
if shutil.disk_usage(at(q['home'])).free < 15 * 2 ** 30 and not ROOT: refuse('under 15 GiB of disk free')
try: waiting = os.listdir(at('/tmp/lean-cap-%d/queue' % os.getuid()))      # lean-cap's queue: every Lean slot is taken
except OSError: waiting = []
try: stall = float(re.search(r'some .*?avg60=([\d.]+)', open(at('/proc/pressure/io')).read())[1])
except (OSError, TypeError): stall = 0
if waiting or stall > 20: refuse('busy')       # a stalling disk: the import closure is read at a crawl
def sha(p):
    with open(p, 'rb') as f: return hashlib.file_digest(f, 'sha1').hexdigest()
missing, touched = [], {}
for i, (p, size, mtime) in enumerate(q['files']):
    try:
        st = os.stat(at(p))
        if st.st_size == size and st.st_mtime_ns == mtime: continue
        if st.st_size == size: touched[i] = sha(at(p)); continue
    except OSError: pass
    missing.append(i)
say({'missing': missing, 'touched': touched})
a = json.loads(I.readline())
for i in a['same']:
    p, size, mtime = q['files'][i]
    os.utime(at(p), ns=(mtime, mtime))
for i in a['send']:
    p, size, mtime = q['files'][i]
    d = os.path.dirname(at(p)); os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=d, prefix='.sync-')
    try:
        with os.fdopen(fd, 'wb') as f:
            left = size
            while left:
                b = I.read(min(left, 1 << 20))
                if not b: sys.exit(1)
                f.write(b); left -= len(b)
        os.utime(tmp, ns=(mtime, mtime)); os.replace(tmp, at(p)); tmp = None     # a new inode: a running Lean keeps the old map
    finally:
        if tmp: os.unlink(tmp)
work = tempfile.mkdtemp(prefix='remote-lean-')
try:
    outs = [os.path.join(work, str(i)) for i in range(len(q['outs']))]
    args = [outs[q['outs'].index(a)] if a in q['outs'] else at(a) if a.startswith('/') else a for a in q['args']]
    env = dict(os.environ, **q['env'])
    env['LEAN_PATH'] = ':'.join(at(x) for x in q['lean_path'])
    # systemd-run --scope execs too, so the limit reaches Lean. Soft limit: SIGXCPU
    lim = lambda: resource.setrlimit(resource.RLIMIT_CPU, (q['cpu_limit'], q['cpu_limit'] + 5))
    out = open(os.path.join(work, 'out'), 'w+b')
    p = subprocess.Popen(args, cwd=work, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=out, start_new_session=True, preexec_fn=lim)
    def stop_with_caller():              # the caller is gone (killed, network): stop its Lean
        while I.read(1): pass
        try: os.killpg(p.pid, signal.SIGKILL)
        except OSError: pass
    threading.Thread(target=stop_with_caller, daemon=True).start()
    peaks, ended = {}, threading.Event()
    if q.get('peaks'):
        sampler = threading.Thread(target=watch, args=(p.pid, ended, peaks), daemon=True)
        sampler.start()
    _, status, ru = os.wait4(p.pid, 0)
    ended.set()
    if q.get('peaks'): sampler.join()
    rc = p.returncode = os.waitstatus_to_exitcode(status)
    out.seek(0)
    have = [open(x, 'rb').read() if rc == 0 and os.path.exists(x) else b'' for x in outs]
    say({'rc': rc, 'cpu': ru.ru_utime + ru.ru_stime, 'rss': ru.ru_maxrss // 1024, 'peaks': peaks,
         'out': out.read().decode('utf-8', 'replace'), 'sizes': [len(b) for b in have]})
    for b in have: O.write(b)
    O.flush()
finally:
    shutil.rmtree(work, ignore_errors=True)
os._exit(0)                              # not waiting for stop_with_caller()
'''


def worker():
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'leanpeak.py'), encoding='utf-8') as f:
        return f.read() + WORKER


class NotRemote(Exception):
    """This compile has to run here; the message says why."""


def config():
    p = os.environ.get('P2M_REMOTE_LEAN', os.path.expanduser('~/.config/p2m/remote-lean.json'))
    if not os.path.exists(p):
        return None
    try:
        with open(p) as f:
            c = json.load(f)
        c = {**{'jobs': 4, 'accept_under': 60, 'ssh': SSH + [c['host']], 'root': ''}, **c}
        c.update(jobs=int(c['jobs']), scale=float(c['scale']), accept_under=float(c['accept_under']))
        return c
    except (OSError, ValueError, KeyError, TypeError) as e:
        print('remotelean: %s is ignored, compiling here only: %r' % (p, e), file=sys.stderr, flush=True)
        return None


def jobs():
    """How many more compiles a parallel step may start at once because of the other machine."""
    c = config()
    return c['jobs'] if c else 0


def _state_dir():
    d = os.environ.get('P2M_REMOTE_LEAN_STATE') or '/tmp/remote-lean-%d' % os.getuid()
    os.makedirs(d, exist_ok=True)
    return d


def log_path():
    return os.environ.get('P2M_REMOTE_LEAN_LOG') or os.path.expanduser('~/.local/state/p2m/remote-lean.jsonl')


def _log(**row):
    try:
        os.makedirs(os.path.dirname(log_path()), exist_ok=True)
        with open(log_path(), 'a') as f:
            f.write(json.dumps(dict(t=int(time.time()), **row)) + '\n')
    except OSError:
        pass


@contextlib.contextmanager
def _slot(n):
    """One of n machine-wide slots, or None when all are taken (never waits: this machine compiles instead)."""
    for i in range(n):
        f = open(os.path.join(_state_dir(), 'slot%d' % i), 'w')
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            f.close()
            continue
        try:
            yield i
        finally:
            f.close()
        return
    yield None


_IMPORTS, _LOCK = {}, threading.Lock()


def _direct_imports(olean):
    """The modules a compiled module imports, from the .ilean beside it."""
    p = olean[:-6] + '.ilean'
    try:
        st = os.stat(p)
        k = (p, st.st_size, st.st_mtime_ns)
        if k not in _IMPORTS:
            with open(p, encoding='utf-8') as f:
                m = DIRECT.search(f.read())
            if not m:
                raise NotRemote('no directImports in ' + p)
            _IMPORTS[k] = [x[0] for x in json.loads(m.group(1))]
        return _IMPORTS[k]
    except OSError:
        raise NotRemote('no .ilean for ' + olean)


def closure_files(text, lean_path):
    """[[path, size, mtime_ns]]: the .olean files the import closure of `text` reads, except the packages' and the
    toolchain's, which the other machine has. A module is looked up as Lean does: first LEAN_PATH entry that has it."""
    out, seen, todo = [], set(), IMPORT.findall(text)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        rel = os.path.join(*m.split('.')) + '.olean'
        p = next((x for x in (os.path.join(d, rel) for d in lean_path) if os.path.exists(x)), None)
        if p is None or '/.lake/packages/' in p:         # None: the toolchain's own (Init, Lean, Std)
            continue
        with _LOCK:
            todo += _direct_imports(p)
        d, base = os.path.dirname(p), os.path.basename(p)
        for f in [base] + [base + s for s in ('.server', '.private') if os.path.exists(p + s)]:
            st = os.stat(os.path.join(d, f))
            out.append([os.path.join(d, f), st.st_size, st.st_mtime_ns])
    return out


def _workspace(lean_path):
    for d in lean_path:
        if '/.lake/packages/' in d:
            return d.split('/.lake/packages/')[0]
    raise NotRemote('no workspace packages on LEAN_PATH')


def request(args, cwd, env, cfg):
    """The worker's request for `lean FLAGS... FILE`, or for `lean --run TOOL.lean MODULE ARGS...` (a tool reading a
    compiled module, as the edge check does); raises NotRemote for a call it cannot make over there."""
    tool = args[0] == 'lean' and args[1] == '--run' and len(args) > 3 and args[2].endswith('.lean')
    if args[0] != 'lean' or not (tool or args[-1].endswith('.lean')):
        raise NotRemote('not a plain lean call')
    lean_path = [os.path.abspath(os.path.join(cwd, d)) for d in (env.get('LEAN_PATH') or '').split(':') if d]
    ws, home = _workspace(lean_path), os.path.expanduser('~')
    k = 2 if tool else len(args) - 1                                 # where the source file is
    args = list(args[:k]) + [os.path.abspath(os.path.join(cwd, args[k]))] + list(args[k + 1:])
    outs = [] if tool else [args[i + 1] for i, a in enumerate(args[:-1]) if a in ('-o', '-i')]
    if not all(os.path.isabs(o) for o in outs):
        raise NotRemote('relative output path')
    with open(args[k], encoding='utf-8') as f:
        text = f.read()
    st = os.stat(args[k])
    files = closure_files('import %s\n' % args[3] if tool else text, lean_path) + [[args[k], st.st_size, st.st_mtime_ns]]
    if tool and len(files) < 2:
        raise NotRemote('no .olean of ' + args[3])
    if not all(p.startswith(home + '/') for p, _, _ in files):
        raise NotRemote('a file outside the home directory')
    man = os.path.join(ws, 'lake-manifest.json')
    with open(man, 'rb') as f:
        sha = hashlib.sha1(f.read()).hexdigest()
    with open(os.path.join(cwd, 'lean-toolchain')) as f:
        tc = f.read().strip()
    e = {'ELAN_TOOLCHAIN': tc, 'LEAN_PRIORITY': '7'}      # short: ahead of a bulk build waiting for slots there
    if env.get('LEAN_NUM_THREADS'):
        e['LEAN_NUM_THREADS'] = env['LEAN_NUM_THREADS']
    return {'manifest': man, 'manifest_sha': sha, 'home': home, 'files': files, 'args': args, 'outs': outs,
            'lean_path': lean_path, 'env': e, 'cpu_limit': max(5, int(cfg['accept_under'] / cfg['scale']) + 2)}


def _exact(f, n):
    b = f.read(n)
    if len(b) != n:
        raise ConnectionError('connection closed')
    return b


def _line(f):
    b = f.readline()
    if not b.endswith(b'\n'):
        raise ConnectionError('connection closed')
    return json.loads(b)


def call(req, cfg):
    """(reply, output files' bytes, bytes sent)."""
    cmd = cfg['ssh'] + ['python3 -I -c %s %s' % (shlex.quote(worker()), shlex.quote(cfg['root']))]
    with tempfile.TemporaryFile() as err:
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
        try:
            p.stdin.write(json.dumps(req).encode() + b'\n')
            p.stdin.flush()
            r = _line(p.stdout)
            if 'refuse' in r:
                raise NotRemote(r['refuse'])
            def data(i):
                path, size, mtime = req['files'][i]
                with open(path, 'rb') as f:
                    b = f.read()
                    st = os.fstat(f.fileno())
                if len(b) != size or st.st_mtime_ns != mtime:
                    raise NotRemote('changed while being sent: ' + path)
                return b
            # same size, another mtime: carve_measure copies the published modules anew on every run, so compare contents
            same = [int(i) for i, h in r['touched'].items() if hashlib.sha1(data(int(i))).hexdigest() == h]
            send = r['missing'] + [int(i) for i in r['touched'] if int(i) not in same]
            p.stdin.write(json.dumps({'same': same, 'send': send}).encode() + b'\n')
            p.stdin.flush()
            sent = 0
            for i in send:
                b = data(i)
                p.stdin.write(b)
                sent += len(b)
            p.stdin.flush()
            r = _line(p.stdout)                          # stdin stays open: closing it would stop the compile
            return r, [_exact(p.stdout, n) for n in r['sizes']], sent
        except (OSError, ValueError) as e:
            err.seek(0)
            raise ConnectionError('%s %s' % (e, err.read()[-300:].decode('utf-8', 'replace').strip()))
        finally:
            p.kill()
            p.wait()
            for f in (p.stdin, p.stdout):
                with contextlib.suppress(OSError):
                    f.close()


def _write(path, data):
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix='.remote-')
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    os.chmod(tmp, 0o644)
    os.replace(tmp, path)


def try_run(args, cwd, env=None, peaks=None):
    """run_lean's (returncode, output, CPU seconds, peak RSS MiB) from the other machine, or None: compile here.
    With `peaks` the other machine samples its run too: it can be short of memory as well."""
    cfg = config()
    if not cfg or args[0] != 'lean':
        return None
    down, busy = (os.path.join(_state_dir(), x) for x in ('down', 'busy'))
    for f, secs in ((down, DOWN_SECS), (busy, BUSY_SECS)):
        with contextlib.suppress(OSError):
            if time.time() - os.stat(f).st_mtime < secs:
                return None
    with _slot(cfg['jobs']) as slot:
        if slot is None:
            return None
        t0, name = time.time(), os.path.basename(args[-1])
        try:
            req = request(args, cwd, dict(os.environ) if env is None else env, cfg)
            if peaks is not None:
                req['peaks'] = True
            r, data, sent = call(req, cfg)
        except NotRemote as e:
            if str(e) == 'busy':
                with open(busy, 'w'):
                    pass
            _log(file=name, used=False, why=str(e)[:300], wall=round(time.time() - t0, 1))
            return None
        except ConnectionError as e:
            with open(down, 'w') as f:
                f.write(str(e))
            _log(file=name, used=False, why='connection: ' + str(e)[:300], wall=round(time.time() - t0, 1))
            return None
        except OSError as e:                             # a file of the closure vanished: let the local compile say so
            _log(file=name, used=False, why=repr(e)[:300], wall=round(time.time() - t0, 1))
            return None
        cpu = r['cpu'] * cfg['scale']
        why = None
        if r['rc'] != 0 or ': error' in r['out']:
            first = next((l for l in r['out'].split('\n') if ': error' in l), r['out'][:200])
            why = 'rc %s, %.0f s there: %s' % (r['rc'], r['cpu'], first[-200:])
        elif cpu >= cfg['accept_under']:
            why = 'slow: %.0f s after scaling' % cpu
        elif not all(data):
            why = 'an output file is missing'
        _log(file=name, used=why is None, wall=round(time.time() - t0, 1), cpu=round(r['cpu'], 1), secs=round(cpu, 1),
             sent=sent, rss=r['rss'], **({'why': why} if why else {}))
        if why:
            return None
        for path, b in zip(req['outs'], data):
            _write(path, b)
        if peaks is None:
            return 0, r['out'], cpu, r['rss']
        peaks.update(r['peaks'], maxrss=r['rss'])
        return 0, r['out'], cpu, max(r['rss'], peaks.get('private', 0) + peaks.get('mapped', 0))


def status(hours=24):
    rows = []
    with contextlib.suppress(OSError):
        with open(log_path()) as f:
            rows = [x for x in map(json.loads, f) if x['t'] > time.time() - hours * 3600]
    used = [x for x in rows if x['used']]
    print('last %d h: %d compiles used from the other machine (%.1f CPU h), %d done here after all, %.1f GB sent' % (
        hours, len(used), sum(x['cpu'] for x in used) / 3600, len(rows) - len(used), sum(x.get('sent', 0) for x in rows) / 1e9))
    why = {}
    for x in rows:
        if not x['used']:
            k = re.sub(r'\d+', 'N', x['why'])[:90]
            why[k] = why.get(k, 0) + 1
    for k, n in sorted(why.items(), key=lambda kv: -kv[1])[:10]:
        print('  %5d  %s' % (n, k))


def calibrate(carve, n=24, at_once=6):
    """Compile n of a measured carve's cached-ok pieces (5 to 40 s) here and there, `at_once` in parallel as in use, and
    print the seconds-here per second-there of each and overall. Set `scale` a little above the overall figure: too
    high only sends borderline items back here."""
    from concurrent.futures import ThreadPoolExecutor
    from . import localcheck as L
    cfg = dict(config(), accept_under=1e6)
    times = json.load(open(os.path.join(carve, 'work', 'times.json')))
    src = json.load(open(os.path.join(carve, 'config.json')))['src']
    plan = json.load(open(os.path.join(carve, 'work', 'plan.json')))
    lp = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=src, capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, LEAN_PATH=os.path.join(carve, 'olean') + ':' + lp, P2M_REMOTE_LEAN='/nonexistent')
    from . import carve as C
    files = [os.path.join(carve, 'chk', 'Chk_%s.lean' % C.slug(C.statement_name(plan, k.split(':', 1)[1]))) for k, v in sorted(times.items())
             if k.startswith('piece:') and v.get('ok') and 5 <= v.get('secs', 0) <= 40]
    files = [f for f in files if os.path.exists(f)]
    files = files[::max(1, len(files) // n)][:n]

    def here(f):
        p = subprocess.Popen(['lean', '-j1', *L.VERIFIER_FLAGS, f], cwd=src, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        _, st, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(st)
        return p.returncode, ru.ru_utime + ru.ru_stime

    def there(f):
        try:
            r, _, _ = call(dict(request(['lean', '-j1', *L.VERIFIER_FLAGS, f], src, env, cfg), cpu_limit=3000), cfg)
        except NotRemote as e:
            return str(e), 0
        return r['rc'], r['cpu']
    with ThreadPoolExecutor(at_once) as ex:
        a, b = ex.map(here, files), ex.map(there, files)
        rows = list(zip(files, a, b))
    good = [(f, x[1], y[1]) for f, x, y in rows if x[0] == y[0] == 0]
    for f, x, y in good:
        print('%6.1f s here %6.1f s there  x%.2f  %s' % (x, y, x / y, os.path.basename(f)[:80]))
    print('%d of %d compiled on both; overall x%.3f, max x%.2f' % (
        len(good), len(rows), sum(x for _, x, _ in good) / sum(y for _, _, y in good), max(x / y for _, x, y in good)))


if __name__ == '__main__':
    status(int(sys.argv[2]) if len(sys.argv) > 2 else 24)
