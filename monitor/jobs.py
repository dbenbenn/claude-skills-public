"""Job cards: a plain process run as its own systemd user unit, its section's state read from systemd.

`section.py run ID --title T -- CMD` (launch) writes the section, then starts the unit `job-ID`. The unit is not
part of whatever launched it, so it outlives a headless agent, whose own unit takes every child with it when it
ends (2026-12-22: two 13-point runs died that way at 09:34 while their cards went on saying "running").
The unit's ExecStopPost (`section.py job-ended`) records how it ended, also when it was killed. The monitor asks
systemd about each job every sample (refresh); a unit that is gone without that record (a power cut) is `lost`.
"""
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time

import section as S

TAIL_BYTES, TAIL_LINES, LINE_CHARS = 65536, 12, 300
FAILED = 'The job failed: '
START_GRACE = 60          # a section is written just before its unit starts
UNIT_PROPS = 'Id,LoadState,ActiveState,MainPID,ControlGroup,CPUUsageNSec'
ANSI = re.compile(r'\x1b\[[0-9;?]*[A-Za-z]')


def unit_of(sid):
    return 'job-%s.service' % sid


def query(units):
    """{unit: its properties} from systemd, or None when it can't be asked."""
    if not units:
        return {}
    try:
        r = subprocess.run(['systemctl', '--user', 'show', '-p', UNIT_PROPS, '--'] + list(units),
                           capture_output=True, text=True, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return None
    out = {}
    for block in r.stdout.strip().split('\n\n'):
        d = dict(l.split('=', 1) for l in block.splitlines() if '=' in l)
        if d.get('Id'):
            out[d['Id']] = d
    return out if all(u in out for u in units) else None


def alive(u):
    return u.get('ActiveState') in ('active', 'activating', 'deactivating', 'reloading')


# ---- the producer's side: launch, ended, stop -----------------------------------------------------

def resolve(cmd, cwd):
    """The command with its program as an absolute path (systemd looks up neither ./x nor our PATH)."""
    p = os.path.join(cwd, cmd[0]) if '/' in cmd[0] else shutil.which(cmd[0])
    if not p or not os.path.isfile(p) or not os.access(p, os.X_OK):
        raise ValueError('%s: no such program' % cmd[0])
    return [os.path.normpath(p)] + list(cmd[1:])


def counters_of(specs, totals, counts=()):
    """--counter NAME=REGEX, --count NAME=REGEX (how many lines match) and --total NAME=N or NAME=~N (an estimate) -> the job's counters."""
    out = []
    for name, rx in specs:
        if re.compile(rx).groups < 1:
            raise ValueError('counter %r: the regex needs a group around the number' % name)
        out.append({'name': name, 'match': rx, 'total': 0, 'estimated': False})
    for name, rx in counts:
        re.compile(rx)
        out.append({'name': name, 'match': rx, 'total': 0, 'estimated': False, 'lines': True})
    for name, t in totals:
        c = next((c for c in out if c['name'] == name), None)
        if c is None:
            raise ValueError('total %r: no counter of that name' % name)
        c['estimated'] = t.startswith('~')
        c['total'] = number(t.lstrip('~'))
    return out


def number(x):
    x = x.replace(',', '').replace('_', '')
    return float(x) if re.search(r'[.eE]', x) else int(x)


def _python():
    return shutil.which('python3') or sys.executable


def launch(sid, title, cmd, cwd=None, log=None, out=None, env=(), nice=10, counters=(), note='', owner='',
           links=(), expires_secs=86400, push=False, home=None, run=subprocess.run, ask=query):
    """Start cmd as the unit job-<sid> with a card; returns the section. Raises ValueError when it can't."""
    if not S.ID.match(sid or ''):
        raise ValueError('id %r: lowercase letters, digits and dashes' % sid)
    cwd = os.path.abspath(cwd or os.getcwd())
    cmd = resolve(cmd, cwd)
    unit = unit_of(sid)
    st = ask([unit])
    if st is None:
        raise ValueError("can't reach the systemd user manager")
    if alive(st[unit]):
        raise ValueError('%s is already running (section.py stop %s)' % (unit, sid))
    home = os.path.abspath(S.home_dir(home))
    log = os.path.abspath(log or os.path.join(home, 'logs', sid + '.log'))
    out = os.path.abspath(out) if out else log
    froms = {}
    for f in {log, out}:
        os.makedirs(os.path.dirname(f), exist_ok=True)
        froms[f] = os.path.getsize(f) if os.path.exists(f) else 0    # an earlier run's output is not this run's
    job = {'unit': unit, 'command': shlex.join(cmd), 'cwd': cwd, 'log': log, 'out': out, 'log_from': froms[log],
           'out_from': froms[out], 'started': int(time.time()), 'by': S.writer(home), 'counters': list(counters)}
    sec = {'title': title, 'updated': job['started'], 'state': 'running', 'note': note, 'owner': owner,
           'heartbeat_secs': 300, 'expires_secs': expires_secs, 'alerts': [], 'processes': [], 'links': list(links),
           'phases': [], 'job': job}
    if push:
        sec['push'] = True
    path, before = S.path_of(sid, home), None
    if os.path.exists(path):
        before = open(path).read()
    S.write(sid, sec, home)
    q = lambda s: '"%s"' % s.replace('\\', '\\\\').replace('"', '\\"').replace('%', '%%')
    post = ' '.join(q(x) for x in (_python(), os.path.abspath(S.__file__), '--home', home, 'job-ended', sid))
    args = ['systemd-run', '--user', '--collect', '--quiet', '--unit=' + unit, '--description=' + title,
            '--expand-environment=no', '--working-directory=' + cwd, '-p', 'Nice=%d' % nice,
            '-p', 'StandardOutput=append:' + out, '-p', 'StandardError=append:' + log, '-p', 'ExecStopPost=' + post,
            '-E', 'PATH=' + os.environ.get('PATH', '')]
    for e in env:
        args += ['-E', e]
    r = run(args + ['--'] + cmd, capture_output=True, text=True)
    if r.returncode:
        if before is None:
            S.remove(sid, home)
        else:
            with open(path, 'w') as o:
                o.write(before)
        raise ValueError('systemd-run: ' + (r.stderr or r.stdout).strip())
    return sec


def outcome(env, stopped=False):
    """(section state, result, words) from the variables systemd gives ExecStopPost."""
    res, code, status = (env.get(k, '') for k in ('SERVICE_RESULT', 'EXIT_CODE', 'EXIT_STATUS'))
    if stopped:
        return 'done', 'stopped', 'stopped on request'
    if res == 'oom-kill':
        return 'failed', 'killed', 'killed: out of memory'
    if code == 'exited':
        return ('done', 'exited', 'exit code 0') if res == 'success' else ('failed', 'exited', 'exit code ' + status)
    if code in ('killed', 'dumped'):
        if res == 'success':
            return 'failed', 'killed', 'stopped by SIG%s (systemctl stop, or the machine shutting down)' % status
        return 'failed', 'killed', 'killed by SIG%s%s' % (status, ', dumped core' if code == 'dumped' else '')
    return 'failed', 'unknown', 'ended: %s' % (res or 'unknown result')


def ended(sid, env=None, home=None, now=None, ask=query):
    """ExecStopPost: record how the job ended."""
    env = os.environ if env is None else env
    with S.locked(home):
        try:
            sec = json.load(open(S.path_of(sid, home)))
        except FileNotFoundError:
            return None
        job = sec.get('job')
        if not job:
            return None
        state, result, words = outcome(env, bool(job.get('stop_requested')))
        u = (ask([job['unit']]) or {}).get(job['unit'], {})
        if u.get('CPUUsageNSec', '').isdigit():
            job['cpu_secs'] = int(u['CPUUsageNSec']) // 10**9
        return _finish(sid, sec, state, result, words, int(now or time.time()), home)


def _finish(sid, sec, state, result, words, now, home):
    sec['job'].update(ended=now, result=result, words=words)
    sec.update(state=state, updated=now)
    if state == 'failed':
        sec['alerts'] = sec.get('alerts', []) + [FAILED + words]
    S.write(sid, sec, home)
    return sec


def stop(sid, home=None, run=subprocess.run):
    with S.locked(home):
        try:
            sec = json.load(open(S.path_of(sid, home)))
        except FileNotFoundError:
            raise ValueError('no section ' + sid)
        if not sec.get('job') or sec['job'].get('ended'):
            raise ValueError('%s is not a running job' % sid)
        sec['job']['stop_requested'] = int(time.time())
        S.write(sid, sec, home)
    r = run(['systemctl', '--user', 'stop', sec['job']['unit']], capture_output=True, text=True)   # not locked: ended() runs in it
    if r.returncode:
        with S.locked(home):                    # still running: a later failure is not "stopped on request"
            sec = json.load(open(S.path_of(sid, home)))
            if not sec['job'].get('ended'):
                sec['job'].pop('stop_requested', None)
                S.write(sid, sec, home)
        raise ValueError('systemctl stop: ' + (r.stderr or r.stdout).strip())


# ---- the monitor's side ---------------------------------------------------------------------------

def tail(path, start=0):
    """The end of a log from byte `start` on, as clean text (a progress line redrawn with \\r keeps its last form)."""
    try:
        with open(path, 'rb') as f:
            size = f.seek(0, 2)
            if size < start:
                start = 0                       # truncated since
            at = max(start, size - TAIL_BYTES)
            f.seek(at)
            text = f.read(TAIL_BYTES).decode(errors='replace')
    except OSError:
        return ''
    if at > start:
        text = text.split('\n', 1)[-1]          # a partial first line
    return '\n'.join(l.rstrip('\r').rsplit('\r', 1)[-1] for l in ANSI.sub('', text).split('\n'))


def last_lines(text, n=TAIL_LINES):
    return [l[:LINE_CHARS] for l in text.split('\n') if l.strip()][-n:]


def last_count(texts, rx):
    for t in texts:
        m = None
        for m in re.finditer(rx, t, re.M):
            pass
        if m:
            try:
                return number(m.group(1))
            except (ValueError, TypeError):
                return None
    return None


def count_lines(path, start, rx, st):
    """How many whole lines from byte `start` on match; `st` {pos, n} remembers how far it has read."""
    try:
        with open(path, 'rb') as f:
            size = f.seek(0, 2)
            if st.get('pos', start) > size:
                st.clear()                      # truncated since
                start = 0
            f.seek(st.get('pos', start))
            data = f.read()
    except OSError:
        return st.get('n')
    data = data[:data.rfind(b'\n') + 1]
    st['pos'] = st.get('pos', start) + len(data)
    st['n'] = st.get('n', 0) + sum(1 for l in data.decode(errors='replace').split('\n') if re.search(rx, l))
    return st['n']


def anon_gib(cgroup, base='/sys/fs/cgroup'):
    try:
        for l in open(base + cgroup + '/memory.stat'):
            if l.startswith('anon '):
                return round(int(l.split()[1]) / 2**30, 2)
    except (OSError, ValueError):
        pass
    return None


def refresh(secs, mem, hist, now, home=None, ask=query):
    """Fill each job section (in place) from systemd and its log: state, `job.now` {known, pid, cores, gib},
    `job.tail`, and its counters as phases. `mem` keeps {id: {t, cpu, seen, counts}} between samples."""
    js = [s for s in secs if s.get('job')]
    for sid in list(mem):
        if sid not in {s['id'] for s in js}:
            del mem[sid]
    units = ask([s['job']['unit'] for s in js])
    for s in js:
        if s['job'].get('ended') and (units or {}).get(s['job']['unit'], {}).get('ActiveState') == 'active':
            _restarted(s, now, home)
        m = mem.get(s['id'], {})
        if m.get('started') != s['job']['started']:             # a new run under the same id starts afresh
            m = {'started': s['job']['started'], 'counts': {}}
            hist.pop(s['id'], None)
        mem[s['id']] = m
        if not s['job'].get('ended'):
            u = (units or {}).get(s['job']['unit'])
            if u and not alive(u) and now - s['job']['started'] >= START_GRACE:
                _gone(s, m, now, home)
            else:
                s['job']['now'] = _reading(u, m, now) if u and alive(u) else {'known': False}
        job = s['job']
        log = tail(job['log'], job.get('log_from', 0))
        out = tail(job['out'], job.get('out_from', 0)) if job['out'] != job['log'] else ''
        job['tail'], job['out_tail'] = last_lines(log), last_lines(out)
        s['phases'] = []
        for c in job.get('counters', []):
            if c.get('lines'):
                sc = m.setdefault('scan', {}).setdefault(c['name'], {'log': {}, 'out': {}})
                ns = [count_lines(job['log'], job.get('log_from', 0), c['match'], sc['log'])]
                if job['out'] != job['log']:
                    ns.append(count_lines(job['out'], job.get('out_from', 0), c['match'], sc['out']))
                v = sum(n or 0 for n in ns)
            else:
                v = last_count([log, out], c['match'])
            if v is not None:
                m['counts'][c['name']] = v
            v = m['counts'].get(c['name'])
            s['phases'].append({'name': c['name'], 'done': v or 0, 'total': c['total'], 'estimated': c['estimated'],
                                'state': s['state'], 'note': 'not in the log yet' if v is None else ''})


def _restarted(s, now, home):
    """The unit runs although its end is recorded: `systemctl restart` ran ExecStopPost, then started it again without
    `launch` (2026-12-23: a restarted watchdog showed as failed for an hour). Back to running, as a new run."""
    with S.locked(home):
        try:
            sec = json.load(open(S.path_of(s['id'], home)))
        except (OSError, ValueError):
            return
        job = sec.get('job')
        if not job or job.get('ended') != s['job']['ended']:
            return                              # replaced meanwhile: the next sample shows it
        for k in ('ended', 'result', 'words', 'cpu_secs', 'stop_requested'):
            job.pop(k, None)
        job['started'] = now
        sec.update(state='running', updated=now, alerts=[a for a in sec.get('alerts', []) if not a.startswith(FAILED)])
        S.write(s['id'], sec, home)
    s.update({k: sec[k] for k in ('state', 'updated', 'alerts', 'job')}, age_secs=0)
    if s.pop('handled_by', None):
        s['note'] = sec.get('note', '')


def _reading(u, m, now):
    r = {'known': True, 'pid': int(u.get('MainPID') or 0), 'gib': anon_gib(u.get('ControlGroup', '')), 'cores': None}
    if u.get('CPUUsageNSec', '').isdigit():
        cpu = int(u['CPUUsageNSec']) / 1e9
        if m.get('t') and now > m['t'] and cpu >= m['cpu']:
            r['cores'] = round((cpu - m['cpu']) / (now - m['t']), 1)
        m.update(t=now, cpu=cpu)
    m['seen'] = now
    return r


def _gone(s, m, now, home):
    """The unit is not there: it ended since this sample read the file, or vanished without a record."""
    with S.locked(home):
        try:
            sec = json.load(open(S.path_of(s['id'], home)))
        except (OSError, ValueError):
            return
        if not sec.get('job') or sec['job']['started'] != s['job']['started']:
            return                              # replaced meanwhile: the next sample shows it
        if not sec['job'].get('ended'):
            seen = m.get('seen')
            words = 'its unit is gone and left no exit record (power cut or crash?)' + \
                (', last seen running at ' + time.strftime('%Y-%m-%d %H:%M %Z', time.localtime(seen)) if seen else '')
            _finish(s['id'], sec, 'failed', 'lost', words, now, home)
    s.update({k: sec[k] for k in ('state', 'updated', 'alerts', 'job')}, age_secs=int(now - sec['updated']))
