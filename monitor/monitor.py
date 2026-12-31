#!/usr/bin/env python3
"""The machine monitoring page (the `monitor` skill): one process that samples the machine every
30 s, reads the section files projects write (see section.py), and serves the page on port 8765.

State lives in MONITOR_HOME (default ~/claude/monitor): sections/*.json (written by producers),
state/resources.json and state/history.json (48 h of samples), state/status.json (what the page
shows; handy for reading from a shell). No Claude involvement: it runs as the systemd user unit
monitor.service."""
import datetime
import glob
import gzip
import html
import json
import os
import re
import shutil
import socket
import subprocess
import threading
import time
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import agents as AG
import energy as EN
import jobs as JOBS
import net as NET
import section as S

HERE = os.path.dirname(os.path.abspath(__file__))
PORT = int(os.environ.get('MONITOR_PORT', '8765'))
INTERVAL = 30
KEEP = 48 * 3600
CLK = os.sysconf('SC_CLK_TCK')
G = 2 ** 30
STATIC = {'.js': 'text/javascript', '.css': 'text/css', '.html': 'text/html; charset=utf-8', '.svg': 'image/svg+xml',
          '.png': 'image/png', '.ico': 'image/x-icon'}    # served from www/ (uPlot 1.6.30, MIT, is in www/vendor)
SEGMENT = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]*$')
HEALTH_FLAGS = os.path.expanduser('~/.local/state/lean-health.flags')


# ---- the machine ---------------------------------------------------------------------------

def parse_psi(texts):
    """{'cpu': text, 'memory': text, 'io': text} from /proc/pressure -> avg10 percentages
    [cpu some, memory some, memory full, io some, io full], or None."""
    out = []
    try:
        for r, kinds in (('cpu', ('some',)), ('memory', ('some', 'full')), ('io', ('some', 'full'))):
            lines = {l.split()[0]: l for l in texts[r].splitlines() if l.strip()}
            for k in kinds:
                out.append(float(lines[k].split()[1].split('=')[1]))
    except (KeyError, IndexError, ValueError):
        return None
    return out


def read_psi():
    try:
        return parse_psi({r: open('/proc/pressure/' + r).read() for r in ('cpu', 'memory', 'io')})
    except OSError:
        return None


def pressure_alerts(psi, free_gib, disk_free_gib=None):
    """The conditions under which the machine feels frozen (full = every non-idle task waited), or
    stops: a full disk (2026-11-01: four agents died and the queue crash-looped for 23 h unseen)."""
    a = []
    if psi:
        if psi[2] > 5:
            a.append('memory stalls %.0f%% (full)' % psi[2])
        if psi[4] > 20:
            a.append('I/O stalls %.0f%% (full)' % psi[4])
        if psi[0] > 50:
            a.append('CPU stalls %.0f%%' % psi[0])
    if free_gib is not None and free_gib < 4:
        a.append('only %.1f GiB of memory and swap free' % free_gib)
    if disk_free_gib is not None and disk_free_gib < DISK_LOW_GIB:
        a.append('only %.1f GiB of disk free' % disk_free_gib)
    return a


def classify(args, groups):
    """'lean' for Lean and lake; else the id of the first section with a matching pattern; else None.
    groups: [(section id, [regex, ...])]."""
    a0 = args.split()[0] if args.split() else ''
    if re.match(r'(\S*/)?(lean|lake)$', a0):
        return 'lean'
    for sid, pats in groups:
        if any(re.search(p, args) for p in pats):
            return sid
    return None


# The charts' categories (dbenbenn 2026-10-27: one group per section gave ~100 "Headless agent"
# entries): where a process lives, not which section claims it. The rest is the remainder.
CATS = ('lean', 'queue', 'claude')
CAT_LABELS = {'lean': 'Lean', 'queue': 'Queue workers', 'claude': 'Claude sessions', 'rest': 'Rest of the machine'}
QUEUE_UNIT = re.compile(r'/(headless-[^/\s]*|oai-queue|carve-[^/\s]*)\.service\s*$', re.M)


def _argv0(args):
    a = args.split()
    return a[0] if a else ''


def category(args, cgroup, ancestors):
    """'lean' (Lean, lake, anything in lean.slice), 'queue' (in the queue supervisor's, a headless
    agent's or a detached carve driver's unit), 'claude' (under an interactive `claude`), or None.
    ancestors: the command lines of the process's parents, nearest first."""
    if re.match(r'(\S*/)?(lean|lake|lake\.orig)$', _argv0(args)) or '/lean.slice/' in cgroup:
        return 'lean'
    if QUEUE_UNIT.search(cgroup):
        return 'queue'
    # the CLI is `claude`, or the versioned binary it runs (~/.local/share/claude/versions/2.1.310)
    if any(re.match(r'(\S*/)?claude$|\S*/claude/versions/[\w.-]+$', _argv0(x)) for x in [args] + list(ancestors)):
        return 'claude'
    return None


def fold_row(row):
    """A history row from before the categories, its per-section groups folded into them."""
    for k in ('mem', 'cpu'):
        d = row.get(k)
        if d is None:
            continue
        out = {c: 0.0 for c in CATS}
        for g, v in d.items():
            if g in CATS or g == 'rest':
                out[g] = out.get(g, 0.0) + v
            else:
                c = 'queue' if g.startswith(('headless-', 'oaiq', 'oai-queue', 'carve')) else 'claude'
                out[c] += v
        row[k] = {g: round(v, 2) for g, v in out.items()}
    return row


def inboxes(path, now):
    """[{label, dir, count, items, oldest_s}] for each directory listed in PATH (a JSON list of
    {label, dir, ignore}): what is waiting for someone, so the page can say so."""
    try:
        conf = json.load(open(path))
    except (OSError, ValueError):
        return []
    out = []
    for c in conf:
        d = os.path.expanduser(c['dir'])
        e = {'label': c.get('label', d), 'dir': d, 'count': 0, 'items': [], 'oldest_s': None}
        if not os.path.isdir(d):
            e['missing'] = True
            out.append(e)
            continue
        names = sorted(f for f in os.listdir(d) if not f.startswith('.') and f not in c.get('ignore', ())
                       and os.path.isfile(os.path.join(d, f)))
        if names:
            e.update(count=len(names), items=names[:10],
                     oldest_s=int(now - min(os.path.getmtime(os.path.join(d, f)) for f in names)))
        out.append(e)
    return out


def proc_table(groups):
    """Every process in a chart category or a section, with its own memory (Pss_Anon: shared pages
    split, file cache excluded), memory-mapped files (Pss_File), CPU ticks, age and working directory."""
    boot = time.time() - float(open('/proc/uptime').read().split()[0])
    info = {}
    for d in os.listdir('/proc'):
        if not d.isdigit():
            continue
        try:
            args = open('/proc/%s/cmdline' % d, 'rb').read().replace(b'\0', b' ').decode(errors='replace').strip()
            ppid = open('/proc/%s/stat' % d).read().rsplit(')', 1)[1].split()[1]
            cg = open('/proc/%s/cgroup' % d).read()
        except (OSError, ValueError, IndexError):
            continue
        info[d] = (args, ppid, cg)

    def ancestors(d):
        out, seen = [], set()
        while d in info and d not in seen and len(out) < 64:
            seen.add(d)
            d = info[d][1]
            if d in info:
                out.append(info[d][0])
        return out
    out = []
    for d, (args, _, cg) in info.items():
        try:
            g = classify(args, groups)
            cat = category(args, cg, ancestors(d))
            if not g and not cat:
                continue
            p = {'pid': d, 'args': args, 'group': g, 'cat': cat, 'anon': 0, 'file': 0}
            for l in open('/proc/%s/smaps_rollup' % d):
                if l.startswith('Pss_Anon:'):
                    p['anon'] = int(l.split()[1]) * 1024
                elif l.startswith('Pss_File:'):
                    p['file'] = int(l.split()[1]) * 1024
            st = open('/proc/%s/stat' % d).read().rsplit(')', 1)[1].split()
            p['ticks'] = int(st[11]) + int(st[12])
            p['age'] = time.time() - (boot + int(st[19]) / CLK)
            try:
                p['cwd'] = os.readlink('/proc/%s/cwd' % d)
            except OSError:
                p['cwd'] = ''
            out.append(p)
        except (OSError, ValueError, IndexError):
            continue
    return out


def read_meminfo():
    mi = {}
    for l in open('/proc/meminfo'):
        k, v = l.split(':')
        mi[k] = int(v.split()[0]) * 1024
    return mi


def read_stat():
    cpu = [int(x) for x in open('/proc/stat').readline().split()[1:]]
    return [sum(cpu[:8]), cpu[3] + cpu[4]]


USER_CG = '/sys/fs/cgroup/user.slice/user-%d.slice/user@%d.service' % (os.getuid(), os.getuid())


def cgroup_usage(base=USER_CG):
    """{'lean': {cgroup: usage_usec}, 'queue': {...}}: CPU time of the Lean slots' slice and of the queue's
    units, exited processes included (per-process ticks miss every Lean compile that lives only
    seconds: lean.slice used 3.66 cores while they showed 1.01, 2026-10-27)."""
    out = {'lean': {}, 'queue': {}}
    paths = [('lean', os.path.join(base, 'lean.slice'))] + \
        [('queue', p) for p in glob.glob(os.path.join(base, 'app.slice', '*.service'))
         if QUEUE_UNIT.search('/' + os.path.basename(p))]
    for cat, p in paths:
        try:
            for l in open(os.path.join(p, 'cpu.stat')):
                if l.startswith('usage_usec'):
                    out[cat][p] = int(l.split()[1])
        except (OSError, ValueError, IndexError):
            continue
    return out


def machine_row(now, procs, meminfo, stat, prev, ncpu=None, clk=CLK, cg=None):
    """{'t', 'total', 'mem': {category: GiB, 'rest': GiB}, 'cpu': {category: cores, 'rest': cores} or None,
    'swap', 'swap_total'} (GiB). Memory in use = MemTotal - MemAvailable; the rest is what no category accounts for. CPU of a
    category with cgroup usage (`cg`, from cgroup_usage) comes from it: a unit seen for the first time
    counts from 0, one gone since the last sample drops out; the others' from their processes' ticks."""
    ncpu = ncpu or os.cpu_count()
    used = meminfo['MemTotal'] - meminfo['MemAvailable']
    procs = [p for p in procs if p.get('cat')]
    mem = {c: 0 for c in CATS}
    for p in procs:
        mem[p['cat']] += p['anon']
    row = {'t': now, 'total': round(meminfo['MemTotal'] / G, 1),
           'mem': dict({g: round(v / G, 2) for g, v in mem.items()}, rest=round(max(0, used - sum(mem.values())) / G, 2)),
           'cpu': None,
           'swap': round((meminfo.get('SwapTotal', 0) - meminfo.get('SwapFree', 0)) / G, 2),
           'swap_total': round(meminfo.get('SwapTotal', 0) / G, 1)}
    if prev and now > prev['t']:
        dt = now - prev['t']
        cpu = {g: 0.0 for g in mem}
        for p in procs:
            cpu[p['cat']] += max(0, p['ticks'] - prev['ticks'].get(p['pid'], p['ticks'])) / clk / dt
        if cg and prev.get('cg'):
            for cat, units in cg.items():
                old = prev['cg'].get(cat, {})
                cpu[cat] = sum(max(0, v - old.get(u, 0)) for u, v in units.items()) / 1e6 / dt
        dtot, didle = stat[0] - prev['stat'][0], stat[1] - prev['stat'][1]
        busy = (dtot - didle) / dtot * ncpu if dtot > 0 else 0.0
        row['cpu'] = dict({g: round(v, 2) for g, v in cpu.items()}, rest=round(max(0.0, busy - sum(cpu.values())), 2))
    return row, {'t': now, 'ticks': {p['pid']: p['ticks'] for p in procs}, 'stat': stat, 'cg': cg}


# ---- disk ----------------------------------------------------------------------------------
# dbenbenn 2026-11-02, after the disk filled on 2026-11-01: disk in use over time, split by what holds it.
# The split needs a walk of millions of files (du, at idle I/O priority), so it runs hourly in its own
# thread; the total comes from statvfs every sample.

DISK_CATS = ('lean_build', 'lean_lib', 'jobs', 'sources', 'cache')
DISK_LABELS = {'lean_build': 'Lean build output', 'lean_lib': 'Lean libraries and toolchains',
               'jobs': 'Agent job scratch', 'sources': 'Repos and sources', 'cache': 'Caches, /tmp, transcripts',
               'rest': 'Nix store, swap file and the rest'}
DISK_EVERY = 3600
DISK_KEEP = 30 * 86400
DISK_LOW_GIB = 20          # the banner; the OAI queue already holds launches below 40
IONICE = shutil.which('ionice') or '/run/current-system/sw/bin/ionice'


# ---- GPU (2026-12-20, dbenbenn: a GPU usage graph on the System page) ----
# bosgame's GPU is the AMD APU (amdgpu). gpu_busy_percent is an instantaneous reading, so a 1 s thread
# (gpu_loop) accumulates it and each 30 s sample takes the mean and peak since the last one (gpu_take).
# Memory: VRAM (the BIOS carve-out) + GTT (system RAM mapped for the GPU, where most of an APU's use lives).
def gpu_dev(base='/sys/class/drm'):
    for d in sorted(glob.glob(os.path.join(base, 'card*', 'device'))):
        if os.path.exists(os.path.join(d, 'gpu_busy_percent')):
            return d
    return None


def _read_int(p):
    try:
        with open(p) as f:
            return int(f.read().strip())
    except (OSError, ValueError):
        return None


class GPU:
    lock = threading.Lock()
    acc = []          # busy % readings since the last take


def gpu_loop(dev, every=1.0):
    while True:
        v = _read_int(os.path.join(dev, 'gpu_busy_percent'))
        if v is not None:
            with GPU.lock:
                GPU.acc.append(v)
        time.sleep(every)


def gpu_take(dev):
    """{busy (mean %), busy_max, mem (GiB used, VRAM+GTT), mem_total} for the sample, or None without a GPU."""
    if not dev:
        return None
    with GPU.lock:
        acc, GPU.acc = GPU.acc, []
    if not acc:
        v = _read_int(os.path.join(dev, 'gpu_busy_percent'))
        acc = [v] if v is not None else []
    r = {}
    if acc:
        r['busy'] = round(sum(acc) / len(acc), 1)
        r['busy_max'] = max(acc)
    m = [_read_int(os.path.join(dev, f)) for f in ('mem_info_vram_used', 'mem_info_gtt_used', 'mem_info_vram_total', 'mem_info_gtt_total')]
    if None not in m:
        r['mem'] = round((m[0] + m[1]) / G, 2)
        r['mem_total'] = round((m[2] + m[3]) / G, 1)
    return r or None


def disk_roots(home=os.path.expanduser('~')):
    j = lambda *a: os.path.join(home, *a)
    return {'claude': j('claude'), 'dotclaude': j('.claude'), 'cache': j('.cache'), 'elan': j('.elan'), 'tmp': '/tmp'}


def _quiet(cmd):
    """cmd at idle I/O priority and lowest CPU priority when ionice exists."""
    return ([IONICE, '-c3'] if os.path.exists(IONICE) else []) + ['nice', '-n19'] + cmd


def du(paths, depth=0, exclude=None):
    """{path: bytes on disk} from `du -x -B1 -d depth` (one walk for all paths; missing paths skipped)."""
    paths = [p for p in paths if os.path.isdir(p)]
    if not paths:
        return {}
    cmd = ['du', '-x', '-B1', '-d', str(depth)] + (['--exclude=' + exclude] if exclude else []) + ['--'] + paths
    out = subprocess.run(_quiet(cmd), capture_output=True, text=True).stdout   # unreadable entries: skipped
    sizes = {}
    for line in out.splitlines():
        n, _, p = line.partition('\t')
        if n.isdigit():
            sizes[p] = int(n)
    return sizes


def find_lakes(root):
    """Every outermost .lake directory under root (a library's own .lake inside .lake/packages is not one)."""
    if not os.path.isdir(root):
        return []
    cmd = ['find', root, '-xdev', '(', '-name', '.git', '-prune', ')', '-o',
           '(', '-name', '.lake', '-type', 'd', '-prune', '-print', ')']
    return sorted(l for l in subprocess.run(_quiet(cmd), capture_output=True, text=True).stdout.splitlines() if l)


def disk_scan(roots=None):
    """{category: bytes}: Lean build output (.lake outside packages, under ~/claude); Lean libraries and
    toolchains (.lake/packages, ~/.elan, ~/.cache/mathlib); agent job scratch (~/.claude/jobs); repos and
    sources (~/claude outside .lake); caches, /tmp and transcripts (the rest of ~/.cache and ~/.claude)."""
    r = roots or disk_roots()
    lakes = find_lakes(r['claude'])
    lk = du(lakes, depth=1)
    lib = sum(lk.get(os.path.join(l, 'packages'), 0) for l in lakes)
    build = sum(lk.get(l, 0) for l in lakes) - lib
    src = du([r['claude']], exclude='.lake').get(r['claude'], 0)
    dc = du([r['dotclaude']], depth=1)
    jobs = dc.get(os.path.join(r['dotclaude'], 'jobs'), 0)
    ca = du([r['cache']], depth=1)
    mcache = ca.get(os.path.join(r['cache'], 'mathlib'), 0)
    elan = du([r['elan']]).get(r['elan'], 0)
    tmp = du([r['tmp']]).get(r['tmp'], 0)
    return {'lean_build': build, 'lean_lib': lib + elan + mcache, 'jobs': jobs, 'sources': src,
            'cache': ca.get(r['cache'], 0) - mcache + dc.get(r['dotclaude'], 0) - jobs + tmp}


def disk_now(path='/'):
    """{'used', 'total', 'free'} GiB of the filesystem holding path (free = what a user may still write)."""
    st = os.statvfs(path)
    return {'used': round((st.f_blocks - st.f_bfree) * st.f_frsize / G, 1),
            'total': round(st.f_blocks * st.f_frsize / G, 1), 'free': round(st.f_bavail * st.f_frsize / G, 1)}


def disk_row(t, cats, now, secs=None):
    """One history row: GiB per category, and the rest (OS, Nix store, ...) as what statvfs counts beyond them."""
    c = {k: round(v / G, 1) for k, v in cats.items()}
    c['rest'] = round(max(0.0, now['used'] - sum(c.values())), 1)
    return {'t': t, 'used': now['used'], 'total': now['total'], 'secs': secs, 'cats': c}


def disk_due(rows, now):
    return not rows or now - rows[-1]['t'] >= DISK_EVERY


def disk_keep(rows, now):
    return [r for r in rows if r['t'] >= now - DISK_KEEP]


def disk_loop(home):
    """The hourly category scan, in its own thread: state/disk.json {'rows': [...]}."""
    p = os.path.join(home, 'state', 'disk.json')
    while True:
        try:
            rows = load_json(p, {}).get('rows', [])
            if disk_due(rows, time.time()):
                t0 = time.time()
                cats = disk_scan()
                row = disk_row(int(t0), cats, disk_now(), secs=round(time.time() - t0))
                save_json(p, {'rows': disk_keep(rows, row['t']) + [row]})
        except Exception as e:                 # a failed scan must not end the thread
            print('disk scan failed: %r' % e, flush=True)
        time.sleep(60)


def cores_of(p, prev, now):
    if not prev or now <= prev['t'] or p['pid'] not in prev['ticks']:
        return None
    return round(max(0, p['ticks'] - prev['ticks'][p['pid']]) / CLK / (now - prev['t']), 2)


def short_path(p):
    h = os.path.expanduser('~')
    return '~' + p[len(h):] if p.startswith(h) else p


def proc_view(p, prev, now, label):
    return {'what': label, 'pid': int(p['pid']), 'age_min': round(p.get('age', 0) / 60, 1),
            'cores': cores_of(p, prev, now), 'own_gib': round(p['anon'] / G, 2),
            'shared_gib': round(p['file'] / G, 2), 'cwd': short_path(p.get('cwd', ''))}


def lean_view(procs, prev, now):
    out = []
    for p in procs:
        if p.get('cat') != 'lean':
            continue
        a = p['args'].split()
        what = os.path.basename(a[0]) + (' ' + ' '.join(os.path.basename(x) for x in a[1:3]) if len(a) > 1 else '')
        out.append(proc_view(p, prev, now, what[:80]))
    return sorted(out, key=lambda r: -r['own_gib'])


HEALTH_EVERY = 600         # lean-health.timer's interval
NUM = re.compile(r'(?<!pid )\b\d+(?:\.\d+)?\b')     # a flag's measurements; pids name it
RACE = re.compile(r"race: '([^']*)' started by pid (\d+) .* while pid (\d+) is already on it")


def severity(text):
    """Orders reports of one flag, worst last: by their numbers; for 'only N GiB free', fewer is worse."""
    nums = tuple(float(x) for x in NUM.findall(text))
    return tuple(-x for x in nums) if text.startswith('only ') else nums


def add_report(eps, t, text, gap):
    """Counts a report of `text` at time t into the episode of the same flag (its numbers aside)
    last seen at most `gap` s before, or opens a new one. An episode keeps the latest text and the worst."""
    key = NUM.sub('#', text)
    e = next((e for e in reversed(eps) if e['key'] == key and t - e['last'] <= gap), None)
    if e is None:
        eps.append({'key': key, 'text': text, 'worst': text, 'first': t, 'last': t, 'n': 1})
        return
    e.update(text=text, last=t, n=e['n'] + 1)
    if severity(text) > severity(e['worst']):
        e['worst'] = text


def pid_running(pid, needle):
    """pid is alive and still the job it was (its command line mentions needle)."""
    try:
        return needle in open('/proc/%s/cmdline' % pid, 'rb').read().decode(errors='replace')
    except OSError:
        return False


def health_flags(path, now, alive=pid_running, home=os.path.expanduser('~'), window=86400):
    """Lean health flags (lean-health.timer, and lean-cap's race reports) from the last day, as episodes
    {text, worst, first, last, n, active}. Active: a race while both jobs still run; an OOM kill for
    an hour; any other flag while the latest check (every 10 min) still reports it."""
    try:
        text = open(path, errors='replace').read()
    except OSError:
        return []
    eps, t = [], None
    for l in text.splitlines():
        m = re.match(r'^=== (\d{4}-\d\d-\d\d \d\d:\d\d:\d\d)', l)
        if m:
            try:
                t = datetime.datetime.strptime(m.group(1), '%Y-%m-%d %H:%M:%S').timestamp()
            except ValueError:
                t = None
        elif t is not None and now - t <= window and l.startswith('FLAG:'):
            add_report(eps, t, l[len('FLAG:'):].strip().replace(home + '/', '~/'), gap=2.5 * HEALTH_EVERY)
    for e in eps:
        race = RACE.search(e['text'])
        if race:
            target = race.group(1)
            needle = re.split(r'[|/.]', target[:-5] if target.endswith('.lean') else target)[-1]
            e['active'] = alive(race.group(2), needle) and alive(race.group(3), needle)
        elif 'OOM' in e['text']:
            e['active'] = now - e['last'] <= 3600
        else:
            e['active'] = now - e['last'] <= 1.5 * HEALTH_EVERY
    return eps


# ---- the sections ----------------------------------------------------------------------------

WORKER_LINK = re.compile(r'/page/agent\.html\?name=([\w.-]+)$')


def worker_on_it(sec, worker_alive):
    """The agent repairing a failed section: its `worker log` link names a headless agent that is still
    running. dbenbenn 2026-11-10: q222/q225 carves showed red "stopped at build" alerts while their queue
    workers were fixing exactly those modules (a worker's normal port repair, not trouble)."""
    if sec.get('state') != 'failed' or worker_alive is None:
        return None
    for l in sec.get('links') or []:
        m = WORKER_LINK.search(l.get('url') or '')
        if m and worker_alive(m.group(1)):
            return m.group(1)
    return None


QUEUE_OWNER = re.compile(r'^queue worker ([\w.-]+)')


def queue_batch(sec, superseded):
    """The queue batch a section belongs to, when the queue's overview lists it as superseded: the agent's own
    section (`<batch>`), its wrapper's (`headless-<batch>`), or a carve section whose owner or worker log
    names the batch."""
    sid = sec['id']
    cands = [sid, sid[len('headless-'):] if sid.startswith('headless-') else None]
    m = QUEUE_OWNER.match(sec.get('owner') or '')
    cands.append(m and m.group(1))
    cands += [m.group(1) for m in (WORKER_LINK.search(l.get('url') or '') for l in sec.get('links') or []) if m]
    return next((c for c in cands if c and c in superseded), None)


def load_sections(d, now, worker_alive=None, superseded=None, agent_of=None):
    """(sections, problems): every valid section file, newest state, marked stale when a running or
    waiting one missed three heartbeats; done/failed ones past expires_secs are left off. A failed one whose
    worker agent is still running (worker_on_it; worker_alive(name) -> bool) shows as waiting on that worker,
    its alerts moved into the note: the alert comes back if the worker ends without restarting the carve.
    A section of a queue batch the queue has moved on from (`superseded`, from queue/overview.json: {batch:
    {by, why}}) keeps its alerts as `warnings` with `superseded` set, so it leaves Needs you (2026-11-11).
    A carve section gets `agent` ({name, state, ended}: agent_of(sec), the headless agent whose dir holds the
    carve); a failed one whose agent then finished `done` is superseded the same way (2026-12-02: q610's first
    carve failed at check_text at 03:05, the agent proved its goals by other carves and ended at 04:15, and the
    alert sat in Needs you for a day). A job's `agent` is the one that started it, so its failure goes the same way:
    waiting while that agent runs, set aside once it ended `done`, an alert if the agent failed or had already ended
    (dbenbenn 2026-12-23: could not tell whether the parent would fix it or needed a nudge)."""
    secs, problems = [], []
    for f in sorted(os.listdir(d)) if os.path.isdir(d) else []:
        if not f.endswith('.json'):
            continue
        sid = f[:-5]
        try:
            sec = json.load(open(os.path.join(d, f)))
            assert isinstance(sec, dict)
        except (OSError, ValueError, AssertionError) as e:
            problems.append('section file %s: unreadable (%s)' % (f, str(e)[:80]))
            continue
        bad = validate_id(sid) + S.validate(sec)
        if bad:
            problems.append('section file %s: %s' % (f, '; '.join(bad)))
            continue
        age = now - sec['updated']
        if sec['state'] in ('done', 'failed') and age > sec.get('expires_secs', 86400):
            continue
        sec = dict(sec, id=sid, kind=S.kind_of(sid, sec), age_secs=int(age),
                   stale=not sec.get('job') and sec['state'] in ('running', 'waiting') and age > 3 * sec.get('heartbeat_secs', 300))
        ag = agent_of(sec) if agent_of else None
        # a carve its running agent set aside or is repairing: that agent's business, not a person's (q876, 2026-12-22)
        w = worker_on_it(sec, worker_alive) or (
            ag['name'] if ag and ag.get('state') == 'running' and sec['state'] == 'failed' else None)
        if w:
            what = ('failed (%s); left to its agent %s, still running. ' % (sec['job'].get('words', 'no record'), w) + sec.get('note', '')
                    if sec.get('job') else 'worker %s is repairing it; %s' % (w, sec.get('note') or 'stopped'))
            sec.update(state='waiting', stale=False, alerts=[], handled_by=w, note=what.strip())
        b = queue_batch(sec, superseded or {}) if not w and (sec.get('alerts') or sec['state'] == 'failed') else None
        if b:
            sec.update(warnings=sec.get('alerts') or [], alerts=[], superseded=dict(superseded[b], batch=b))
        if ag:
            sec['agent'] = ag
            if (not w and not b and ag.get('state') == 'done' and (ag.get('ended') or 0) > sec['updated']
                    and (sec.get('alerts') or sec['state'] == 'failed')):
                sec.update(warnings=sec.get('alerts') or [], alerts=[],
                           superseded={'why': 'agent %s finished after this %s stopped' % (ag['name'], 'job' if sec.get('job') else 'carve'), 'agent': ag['name']})
        secs.append(sec)
    rank = lambda s: (0 if s.get('alerts') or (s['state'] == 'failed' and not s.get('superseded')) else 1 if s['state'] != 'done' else 2, s['title'].lower())
    return sorted(secs, key=rank), problems


def validate_id(sid):
    return [] if S.ID.match(sid) else ['file name: lowercase letters, digits and dashes']


def track(hist, sections, now):
    """Keeps each phase's [t, done] history (a point when it changes, or every 10 min) and adds
    rate_per_min and eta (unix time) to running phases, from the last 30 minutes."""
    live = {s['id']: {p['name'] for p in s.get('phases', [])} for s in sections}
    for sid in list(hist):
        if sid not in live:
            del hist[sid]
            continue
        for name in list(hist[sid]):
            if name not in live[sid]:
                del hist[sid][name]
    for s in sections:
        for p in s.get('phases', []):
            h = hist.setdefault(s['id'], {}).setdefault(p['name'], [])
            if not h or h[-1][1] != p['done'] or now - h[-1][0] >= 600:
                h.append([now, p['done']])
            h[:] = [x for x in h if x[0] >= now - KEEP]
            if p.get('state', 'running') != 'running':
                continue
            w = [x for x in h if x[0] >= now - 1800]
            if len(w) < 2:
                w = h[-2:]
            if len(w) >= 2 and w[-1][0] > w[0][0] and w[-1][1] > w[0][1]:
                rate = (w[-1][1] - w[0][1]) / (w[-1][0] - w[0][0])
                p['rate_per_min'] = round(rate * 60, 2)
                if p['total'] > p['done']:
                    p['eta'] = int(now + (p['total'] - p['done']) / rate)


def parent_name(sec, exists):
    """The headless agent a section belongs to: the one that created it; for a section written before that was
    recorded (2026-12-22), the agent of the same name or one its owner names."""
    by = (sec.get('job') or sec).get('by')
    if by:
        return by.get('agent')
    return next((n for n in [sec['id'].removeprefix('headless-')] + re.findall(r'[\w.-]+', sec.get('owner') or '') if exists(n)), None)


# A healthy agent's log is silent for at most 2.0 h, the harness's limit on a background command (14 days, 241
# agents, 2026-12-22: 79 silences of 1 to 2.5 h, three longer).
AGENT_SILENT = 9000


def judge_agents(secs, now):
    """While its agent runs and that agent's log moves, an old report card is an old note, not trouble: `note_old`
    instead of `stale` (2026-12-22, dbenbenn: q876 was "stale" in Needs you while compiling). An agent whose log
    stopped for AGENT_SILENT gets `silent` (since when) on its own card, which does go to Needs you."""
    for s in secs:
        p = s.get('parent') or {}
        if p.get('state') != 'running' or not p.get('active'):
            continue
        quiet = now - p['active'] >= AGENT_SILENT
        if s['kind'] == 'agent' and quiet:
            s['silent'] = p['active']
        if s['kind'] == 'report' and s.get('stale') and not quiet:
            s.update(stale=False, note_old=True)


SESSION_GRACE = 86400


def retire(secs, since, now, agent_state, handoffs=(), superseded=None):
    """A stale report whose writer is gone is a note nobody will change, not status (2026-12-22: q857's card said
    "waiting" two days after its agent ended, while the work went on in a carve). It is shown as done, with
    `retired` {why, handoff, section, agent: what took over}, so it moves to the Finished page and leaves after its
    expires_secs. Its file is untouched: any new write brings it back. Gone means its agent and its last writer have
    ended; one with no agent (an interactive session's) after a day without an update. A card with an alert or a
    live process stays. `since` keeps {id: when retired}. Returns the sections still to show."""
    out, kept = [], {}
    for s in secs:
        last_by = (s.get('last_by') or {}).get('agent')
        parent = (s.get('parent') or {}).get('name')
        if (s['kind'] != 'report' or not s.get('stale') or s.get('alerts') or s.get('running')
                or any(a and agent_state(a) == 'running' for a in (parent, last_by))
                or not parent and not last_by and s['age_secs'] < SESSION_GRACE):
            out.append(s)
            continue
        t = kept[s['id']] = since.get(s['id'], now)
        if now - t > s.get('expires_secs', 86400):
            continue
        who = parent or last_by
        r = {'was': s['state'], 'since': t, 'why': 'its agent %s has ended' % who if who else 'no update for a day'}
        h = next((h for h in handoffs if who and h.get('state') != 'done'
                  and (h.get('from') == who or '/%s/' % who in (h.get('hold') or ''))), None)
        by = ((superseded or {}).get(who) or {}).get('by')
        if h:
            r.update(handoff=h['key'], section=h.get('section'))
        elif by:
            r['agent'] = by
        s.update(state='done', stale=False, retired=r)
        s.pop('no_process', None)
        out.append(s)
    since.clear()
    since.update(kept)
    return out


UNSEEN = 1200


def unseen(secs, since, now):
    """`no_process` (since when) on a running section whose declared processes have all been absent for 20 min,
    or at once when it is stale as well: it may have died without saying so. Shorter gaps are normal between the steps of a batch."""
    gone = {s['id'] for s in secs if s['state'] == 'running' and s.get('processes') and not s.get('running')}
    for sid in list(since):
        if sid not in gone:
            del since[sid]
    for s in secs:
        if s['id'] in gone and (now - since.setdefault(s['id'], now) >= UNSEEN or s.get('stale')):
            s['no_process'] = since[s['id']]


def build_status(now, sections, problems, system, flags, lean, trouble=None):
    """alerts: machine trouble going on now (the page's top banner and its red icon). Trouble from the
    last day that has stopped is listed as cleared: Lean health episodes that are no longer active
    (flags, from health_flags) and stall/low-memory episodes, which `trouble` keeps across samples
    (updated in place). A section's own alerts and staleness show in that section; unreadable section
    files are listed apart as problems."""
    trouble = [] if trouble is None else trouble
    psi = system['psi'][-1][1:] if system.get('psi') else None
    free = system.get('free_gib')
    if free is not None:
        free += system.get('swap_free_gib', 0)   # with swap, low free RAM alone is normal under load
    disk = (system.get('disk') or {}).get('now') or {}
    now_alerts = pressure_alerts(psi, free, disk.get('free'))
    for a in now_alerts:
        add_report(trouble, now, a, gap=600)
    trouble[:] = [e for e in trouble if now - e['last'] <= 86400]
    since = lambda t: time.strftime('%H:%M', time.localtime(t))
    alerts = now_alerts + ['Lean health: %s (since %s)' % (e['text'], since(e['first'])) for e in flags if e['active']]
    cleared = [dict(what='machine', **e) for e in trouble if e['last'] < now] + \
              [dict(what='Lean health', **e) for e in flags if not e['active']]
    cleared = [{k: e[k] for k in ('what', 'first', 'last', 'n')} | {'text': e['worst']}
               for e in sorted(cleared, key=lambda e: -e['last'])]
    try:
        ha = EN.ha_health(State.home, now)
    except Exception as e:                     # noqa: BLE001
        ha = {'error': repr(e)[:200]}
    return {'updated': now, 'host': socket.gethostname(), 'features': features(State.home), 'alerts': alerts, 'ha': ha, 'cleared': cleared, 'problems': problems,
            'system': dict(system, lean=lean), 'sections': sections}


def features(home):
    """Which of the page's parts this machine has data for (2026-12-22: beelink runs the same page as bosgame, without
    agents, missions or home power). The page hides elements whose `data-needs` names a feature that is False. Each
    follows from what is on disk, so there is nothing to configure: a part appears once its source does. Energy
    needs a Home Assistant token (its loops start only at startup, so restart after adding one)."""
    here = lambda *p: os.path.exists(os.path.join(*p))
    return {'energy': here(EN.HA_TOKEN), 'quota': here(AG.CREDENTIALS), 'agents': here(AG.AGENTS_DIR),
            'missions': here(home, 'missions.json'), 'handoffs': here(home, 'handoffs.json'),
            'publishing': here(home, 'publish-jobs.json')}


# ---- the loop and the server -----------------------------------------------------------------

def load_json(p, default):
    try:
        return json.load(open(p))
    except (OSError, ValueError):
        return default


def save_json(p, x):
    with open(p + '.tmp', 'w') as o:
        json.dump(x, o, ensure_ascii=False)
    os.replace(p + '.tmp', p)


class State:
    gpu_dev = None
    status = b'{}'
    costs = {}                      # agent -> [[t, cost]], from the sampler
    agents = (0, b'{}')             # (time, body) cache of /agents.json
    inboxes_conf = os.path.expanduser('~/claude/monitor/inboxes.json')   # step() sets MONITOR_HOME's
    home = os.path.expanduser('~/claude/monitor')                       # main() sets MONITOR_HOME


def step(home, now=None):
    now = int(now or time.time())
    sd, st = os.path.join(home, 'sections'), os.path.join(home, 'state')
    os.makedirs(sd, exist_ok=True)
    os.makedirs(st, exist_ok=True)
    res = load_json(os.path.join(st, 'resources.json'), {})
    hist = load_json(os.path.join(st, 'history.json'), {})
    args = AG.process_args()

    def worker_alive(name):
        st = load_json(os.path.join(AG.AGENTS_DIR, name, 'state.json'), {})
        return isinstance(st, dict) and AG.checked_state(AG.AGENTS_DIR, name, st, args).get('state') == 'running'
    ov = load_json(os.path.join(AG.AGENTS_DIR, 'queue', 'overview.json'), {})
    reg = load_json(os.path.join(AG.AGENTS_DIR, 'queue', 'registry.json'), None)
    def agent_of(sec):
        name = (sec['job'].get('by') or {}).get('agent') if sec.get('job') else AG.carve_agent(AG.carve_dir(sec), registry=reg)
        if not name:
            return None
        st = load_json(os.path.join(AG.AGENTS_DIR, name, 'state.json'), {})
        st = AG.checked_state(AG.AGENTS_DIR, name, st, args) if isinstance(st, dict) else {}
        return {'name': name, 'state': st.get('state'), 'ended': AG.parse_time(st.get('ended'))}
    secs, problems = load_sections(sd, now, worker_alive, (ov or {}).get('superseded') or {}, agent_of)
    def agent_view(name):
        x = load_json(os.path.join(AG.AGENTS_DIR, name, 'state.json'), {})
        return AG.checked_state(AG.AGENTS_DIR, name, x, args) if isinstance(x, dict) else {}
    def log_time(name):
        try:
            return int(os.path.getmtime(os.path.join(AG.AGENTS_DIR, name, 'transcript.jsonl')))
        except OSError:
            return None
    for s in secs:
        n = parent_name(s, lambda n: os.path.isfile(os.path.join(AG.AGENTS_DIR, n, 'state.json')))
        if n:
            s['parent'] = {'name': n, 'state': agent_view(n).get('state'), 'active': log_time(n)}
    JOBS.refresh(secs, res.setdefault('jobs', {}), hist, now, home)
    # when each alert was first seen (Needs you shows its age; 2026-12-02, dbenbenn could not tell how long one
    # had been there): first seen here, or the section's last update if earlier (that write held the alert).
    seen, keep = load_json(os.path.join(st, 'alerts_seen.json'), {}), {}
    for s in secs:
        for a in s.get('alerts') or []:
            k = s['id'] + '\n' + a
            keep[k] = seen.get(k, now)
            s.setdefault('alert_since', {})[a] = min(keep[k], s['updated'])   # the alert was in that write
    save_json(os.path.join(st, 'alerts_seen.json'), keep)
    groups = [(s['id'], [p['match'] for p in s.get('processes', [])]) for s in secs if s.get('processes')]
    procs = proc_table(groups)
    mi = read_meminfo()
    prev = res.get('prev')
    row, res['prev'] = machine_row(now, procs, mi, read_stat(), prev, cg=cgroup_usage())
    row['load1'] = float(open('/proc/loadavg').read().split()[0])
    g = gpu_take(State.gpu_dev)
    if g:
        row['gpu'] = g
    n = NET.take()
    if n:
        row['net'] = n
    res['machine'] = [fold_row(r) for r in res.get('machine', []) if r['t'] >= now - KEEP] + [row]
    psi = read_psi()
    if psi:
        res['psi'] = [r for r in res.get('psi', []) if r[0] >= now - KEEP] + [[now] + psi]
    res['labels'] = dict(CAT_LABELS)
    track(hist, secs, now)
    costs = load_json(os.path.join(st, 'agent_costs.json'), {})
    AG.record_costs(costs, AG.AGENTS_DIR, now)
    qapi = load_json(os.path.join(st, 'quota_api.json'), {})
    quota = AG.update_quota(load_json(os.path.join(st, 'quota.json'), {}), AG.AGENTS_DIR, now, api=qapi)
    State.costs = costs
    for s in secs:
        s['history'] = hist.get(s['id'], {})
        g = AG.carve_goals(s, reg)
        if g:
            s['goals'] = g
        sl = AG.carve_step_log(AG.carve_dir(s), s) if s['state'] == 'failed' else None
        if sl:
            s['step_log'] = {'step': sl[0], 'url': '/carvelog/%s/%s' % (s['id'], sl[0])}
        pats = [(p['label'], p['match']) for p in s.get('processes', [])]
        s['running'] = [proc_view(p, prev, now, next((l for l, m in pats if re.search(m, p['args'])), '?'))
                        for p in procs if p['group'] == s['id']]
    unseen(secs, res.setdefault('unseen', {}), now)
    judge_agents(secs, now)
    secs = retire(secs, res.setdefault('retired', {}), now, lambda n: agent_view(n).get('state'),
                  (load_json(os.path.join(home, 'handoffs.json'), {}) or {}).get('handoffs') or [],
                  (ov or {}).get('superseded') or {})
    system = {'machine': res['machine'], 'psi': res.get('psi', []), 'labels': res['labels'],
              'free_gib': round(mi['MemAvailable'] / G, 1), 'cores_total': os.cpu_count(),
              'swap_free_gib': round(mi.get('SwapFree', 0) / G, 1), 'swap_total_gib': round(mi.get('SwapTotal', 0) / G, 1)}
    try:
        dn = disk_now()
        row['disk'] = dn['used']
    except OSError:
        dn = None
    system['disk'] = {'now': dn, 'rows': load_json(os.path.join(st, 'disk.json'), {}).get('rows', []),
                      'labels': DISK_LABELS, 'every_secs': DISK_EVERY}
    res['trouble'] = res.get('trouble', [])
    status = build_status(now, secs, problems, system, health_flags(HEALTH_FLAGS, now), lean_view(procs, prev, now),
                          trouble=res['trouble'])
    State.inboxes_conf = os.path.join(home, 'inboxes.json')
    status['inboxes'] = inboxes(State.inboxes_conf, now)
    status['quota'] = {'source': quota.get('source'), 'api_t': qapi.get('t'), 'api_error': qapi.get('error'), 'series': quota['series'], 'columns': ['t', 'five_hour %', 'five_hour resets', 'seven_day %', 'seven_day resets']}
    save_json(os.path.join(st, 'resources.json'), res)
    save_json(os.path.join(st, 'history.json'), hist)
    save_json(os.path.join(st, 'agent_costs.json'), costs)
    save_json(os.path.join(st, 'quota.json'), quota)
    save_json(os.path.join(st, 'status.json'), status)
    if 'ok_t' in status['ha']:                        # ha_health itself failed: don't read that as "cleared"
        threading.Thread(target=_ha_push, args=(home, status['ha']), daemon=True).start()
    threading.Thread(target=_alert_push, args=(home, secs), daemon=True).start()
    State.status = json.dumps(status, ensure_ascii=False).encode()


def host_title(page, host):
    """The page with the hostname first in its <title>, to tell two machines' tabs apart: 'monitor' ->
    'bosgame', 'monitor: finished' -> 'bosgame · finished'. Scripts that set a title of their own keep
    the part before the first ' · '."""
    def title(m):
        rest = re.sub(r'^monitor(: )?', '', m[1].decode())
        return ('<title>%s</title>' % html.escape(host + (' · ' + rest if rest else ''))).encode()
    return re.sub(rb'<title>(.*?)</title>', title, page, count=1)


def www_file(path):
    """(bytes, content type) for a request path under www/ (an allowlisted extension, plain path
    segments, nothing resolving outside www/), or None. /page/<name>.html is www/<name>.html."""
    if path.startswith('/page/'):
        path = '/' + path[len('/page/'):]
    segs = path.strip('/').split('/') if path != '/' else ['index.html']
    ext = os.path.splitext(segs[-1])[1]
    if ext not in STATIC or not all(SEGMENT.match(x) for x in segs):
        return None
    www = os.path.realpath(os.path.join(HERE, 'www'))
    p = os.path.realpath(os.path.join(www, *segs))
    if not p.startswith(www + os.sep) or not os.path.isfile(p):
        return None
    body = open(p, 'rb').read()
    return host_title(body, socket.gethostname()) if ext == '.html' else body, STATIC[ext]


def agent_file(path, query):
    """(status, body, content type, extra headers) for /agent/<name>/<file>[?from=N&max=M]."""
    parts = path.strip('/').split('/')
    p = AG.safe_path(AG.AGENTS_DIR, parts[1], parts[2]) if len(parts) == 3 else None
    if not p:
        return 404, b'not found', 'text/plain', {}
    q = dict(x.split('=', 1) for x in query.split('&') if '=' in x)
    try:
        start, limit = int(q.get('from', '0')), min(int(q.get('max', AG.MAX_BYTES)), AG.MAX_BYTES)
    except ValueError:
        return 400, b'bad range', 'text/plain', {}
    if parts[2] == 'transcript.jsonl':
        body, s, e, size = AG.read_range(p, start, limit)
        return 200, body, 'text/plain; charset=utf-8', {'X-Start': s, 'X-End': e, 'X-Size': size}
    size = os.path.getsize(p)
    with open(p, 'rb') as f:
        body = f.read(min(limit, AG.MAX_BYTES))
    if parts[2] == 'state.json':
        body = AG.state_view(AG.AGENTS_DIR, parts[1], body)
    return 200, body, AG.FILES[parts[2]] + '; charset=utf-8', {'X-Start': 0, 'X-End': len(body), 'X-Size': size}


CARVE_ROOTS = [os.path.expanduser('~/claude'), os.path.expanduser('~/.claude/jobs')]
STEP = re.compile(r'^[a-z][a-z0-9_]{0,40}$')


def carve_log(path):
    """(status, body) for /carvelog/<section id>/<step>: the tail (512 KiB) of logs/<step>.log in the carve dir
    that section reports on, a dir under ~/claude or ~/.claude/jobs (read-only; no symlinks)."""
    parts = path.strip('/').split('/')
    if len(parts) != 3 or not S.ID.match(parts[1]) or not STEP.match(parts[2]):
        return 404, b'not found'
    sec = load_json(os.path.join(State.home, 'sections', parts[1] + '.json'), None)
    d = AG.carve_dir(dict(sec, id=parts[1])) if isinstance(sec, dict) else None
    if not d or not any((d + os.sep).startswith(os.path.realpath(r) + os.sep) for r in CARVE_ROOTS):
        return 404, b'not found'
    p = os.path.join(d, 'logs', parts[2] + '.log')
    if os.path.islink(p) or not os.path.isfile(p) or os.path.dirname(os.path.realpath(p)) != os.path.join(d, 'logs'):
        return 404, b'not found'
    size = os.path.getsize(p)
    with open(p, 'rb') as f:
        f.seek(max(0, size - AG.MAX_BYTES))
        body = f.read()
    return 200, (b'[... first %d bytes cut ...]\n' % (size - AG.MAX_BYTES) if size > AG.MAX_BYTES else b'') + body


DECISION_KEY = re.compile(r'^[a-z0-9][a-z0-9-]{0,40}$')


def decisions_file(path):
    """(status, body) for /decisions/<key>.json: the open gap-review rows of a mission, as the mission
    tracker writes them to MONITOR_HOME/decisions/<key>.json (read by www/decisions.html)."""
    parts = path.strip('/').split('/')
    key = parts[1][:-len('.json')] if len(parts) == 2 and parts[1].endswith('.json') else ''
    if not DECISION_KEY.match(key):
        return 404, b'{"error": "not found"}'
    try:
        return 200, open(os.path.join(State.home, 'decisions', key + '.json'), 'rb').read()
    except OSError:
        return 404, b'{"error": "not found"}'


def inbox_file(path):
    """(status, body, content type) for /inbox/<n>/<file>: file <file> of the n-th directory in
    inboxes.json, read-only: a plain visible name, no symlink, inside that directory, capped."""
    parts = path.strip('/').split('/')
    if len(parts) != 3 or not parts[1].isdigit():
        return 404, b'not found', 'text/plain'
    name = urllib.parse.unquote(parts[2])
    try:
        conf = json.load(open(State.inboxes_conf))
        d = os.path.realpath(os.path.expanduser(conf[int(parts[1])]['dir']))
    except (OSError, ValueError, IndexError, KeyError, TypeError):
        return 404, b'not found', 'text/plain'
    if not name or name.startswith('.') or '/' in name or os.sep in name:
        return 404, b'not found', 'text/plain'
    p = os.path.join(d, name)
    if os.path.islink(p) or not os.path.isfile(p) or os.path.dirname(os.path.realpath(p)) != d:
        return 404, b'not found', 'text/plain'
    with open(p, 'rb') as f:
        return 200, f.read(AG.MAX_BYTES), 'text/plain; charset=utf-8'


def agents_body(now=None):
    now = now or time.time()
    if now - State.agents[0] > 5:
        reg = load_json(os.path.join(AG.AGENTS_DIR, 'queue', 'registry.json'), None)
        ov = load_json(os.path.join(AG.AGENTS_DIR, 'queue', 'overview.json'), None)
        State.agents = (now, json.dumps(AG.agents_json(AG.AGENTS_DIR, now, reg, State.costs, queue=ov),
                                        ensure_ascii=False).encode())
    return State.agents[1]


REQUEST_ACTIONS = ('check', 'start', 'submit')    # submit: the mission tracker's Retry submit only
REQUEST_KEY = re.compile(r'^[a-z0-9][a-z0-9-]{0,39}$')
# which service a click is for -> the directory it reads (each service removes what it reads)
REQUEST_DIRS = {'mission': 'requests', 'handoff': 'handoff-requests'}


def missions_body():
    """MONITOR_HOME/missions.json as written by the mission tracker (claude-private/tools/mission-tracker),
    or an empty list when no tracker runs."""
    try:
        return open(os.path.join(State.home, 'missions.json'), 'rb').read()
    except OSError:
        return b'{"missions": []}'


def handoffs_body():
    """MONITOR_HOME/handoffs.json as written by the hand-off service (claude-private/tools/handoff),
    or an empty list when none runs."""
    try:
        return open(os.path.join(State.home, 'handoffs.json'), 'rb').read()
    except OSError:
        return b'{"handoffs": []}'


def publish_jobs_body():
    """MONITOR_HOME/publish-jobs.json as written by the publish-jobs poller (claude-private/tools/publish-jobs):
    dbenbenn's prove2.me bundle and statement publish jobs, for /page/publishing.html."""
    try:
        return open(os.path.join(State.home, 'publish-jobs.json'), 'rb').read()
    except OSError:
        return b'{"missing": true}'


def publish_slots_body():
    """MONITOR_HOME/publish-slots.json, the publish-jobs poller's 48 h of slot use by every running split_run
    publisher (in flight, waiting for a slot, cap) and of our publish jobs PENDING / COMPILING on prove2.me."""
    try:
        return open(os.path.join(State.home, 'publish-slots.json'), 'rb').read()
    except OSError:
        return b'{"missing": true}'


# Responses are gzipped (2026-12-20, dbenbenn: the top charts sometimes took ~10 s to appear). status.json is
# ~2 MB and energy.json ~16 MB of JSON, fetched together on load; over Tailscale from a phone or Wi-Fi the 16 MB
# shared the line with status.json, which the glance charts wait for. Gzip makes them ~0.25 and ~0.4 MB. The
# compressed copy of a body that is reused (status.json between samples, cached agents.json) is kept.
GZIP_MIN = 1024
_GZ = {'src': None, 'gz': None}
_GZ_LOCK = threading.Lock()


def gzipped(body):
    with _GZ_LOCK:
        if _GZ['src'] is body:
            return _GZ['gz']
    gz = gzip.compress(body, 5, mtime=0)
    if body is State.status:              # the one big body every page polls
        with _GZ_LOCK:
            _GZ['src'], _GZ['gz'] = body, gz
    return gz


def post_request(headers, body):
    """(status, reply) for POST /request: queue {action, key} as a file for the service `kind` names:
    the mission tracker (MONITOR_HOME/requests/, the default) or the hand-off service
    (MONITOR_HOME/handoff-requests/). The page never runs anything itself; the service validates the
    key against its own records and decides. Only same-origin script requests pass: a custom header (which a
    cross-site form cannot send without a preflight this server never answers), a JSON body, a small
    one, and an Origin, when sent, naming this host."""
    if headers.get('X-Monitor-Request') != '1' or not (headers.get('Content-Type') or '').startswith('application/json'):
        return 403, {'error': 'not a page request'}
    origin, host = headers.get('Origin'), headers.get('Host') or ''
    if origin and urllib.parse.urlparse(origin).netloc != host:
        return 403, {'error': 'cross-origin'}
    if len(body) > 1024:
        return 413, {'error': 'too large'}
    try:
        r = json.loads(body)
    except ValueError:
        return 400, {'error': 'bad json'}
    if not isinstance(r, dict) or r.get('action') not in REQUEST_ACTIONS or not REQUEST_KEY.match(str(r.get('key', ''))) \
            or r.get('kind', 'mission') not in REQUEST_DIRS \
            or r['action'] == 'submit' and r.get('kind', 'mission') != 'mission':
        return 400, {'error': 'want {action: check|start|submit, key, kind?: mission|handoff} (submit: missions only)'}
    d = os.path.join(State.home, REQUEST_DIRS[r.get('kind', 'mission')])
    os.makedirs(d, exist_ok=True)
    rid = '%d-%s' % (time.time_ns(), r['key'])
    save_json(os.path.join(d, rid + '.json'), {'action': r['action'], 'key': r['key'], 'at': int(time.time())})
    return 202, {'queued': rid}


class Handler(BaseHTTPRequestHandler):
    def do_POST(self):
        path = self.path.partition('?')[0]
        try:
            n = int(self.headers.get('Content-Length') or 0)
            if path != '/request':
                code, reply = 404, {'error': 'not found'}
            elif n > 1024:
                code, reply = 413, {'error': 'too large'}
            else:
                code, reply = post_request(self.headers, self.rfile.read(n))
        except Exception as e:                 # noqa: BLE001
            code, reply = 500, {'error': repr(e)}
        body = json.dumps(reply).encode()
        self.send_response(code)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Cache-Control', 'no-store')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        path, _, query = self.path.partition('?')
        extra = {}
        try:
            code, ctype = 200, 'application/json'
            if path == '/status.json':
                body = State.status
            elif path == '/agents.json':
                body = agents_body()
            elif path == '/missions.json':
                body = missions_body()
            elif path == '/handoffs.json':
                body = handoffs_body()
            elif path == '/energy.json':
                body = EN.energy_json(State.home)
            elif path == '/battery.json':
                body = EN.battery_json()
            elif path == '/publish-jobs.json':
                body = publish_jobs_body()
            elif path == '/publish-slots.json':
                body = publish_slots_body()
            elif path.startswith('/agent/'):
                code, body, ctype, extra = agent_file(path, query)
            elif path.startswith('/carvelog/'):
                code, body = carve_log(path)
                ctype = 'text/plain; charset=utf-8'
            elif path.startswith('/decisions/'):
                code, body = decisions_file(path)
            elif path.startswith('/inbox/'):
                code, body, ctype = inbox_file(path)
            else:
                f = www_file(path)
                if not f:
                    self.send_error(404)
                    return
                body, ctype = f
        except Exception as e:                 # a bad request must not kill the thread's connection silently
            code, body, ctype = 500, repr(e).encode(), 'text/plain'
        enc = None
        if len(body) >= GZIP_MIN and re.search(r'\bgzip\b', self.headers.get('Accept-Encoding', '')) \
                and not ctype.startswith(('image/png',)):
            body, enc = gzipped(body), 'gzip'
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Cache-Control', 'no-store')
        self.send_header('Vary', 'Accept-Encoding')
        if enc:
            self.send_header('Content-Encoding', enc)
        self.send_header('Content-Length', str(len(body)))
        for k, v in extra.items():
            self.send_header(k, str(v))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *a):
        pass


USAGE_EVERY = 300


def usage_loop(home):
    """Polls the subscription usage endpoint every 5 min, in its own thread: state/quota_api.json
    {'t', 'windows', 'error', 'error_t'} (the last good reading is kept through failures)."""
    p = os.path.join(home, 'state', 'quota_api.json')
    while True:
        cur = load_json(p, {})
        try:
            cur.update(t=int(time.time()), windows=AG.fetch_usage(), error=None, error_t=None)
        except Exception as e:                 # expired token, network, a changed reply: fall back
            cur.update(error=str(e)[:300], error_t=int(time.time()))
        try:
            save_json(p, cur)
        except OSError as e:
            print('usage poll save failed: %r' % e, flush=True)
        time.sleep(USAGE_EVERY)


_HA_PUSH_LOCK = threading.Lock()


_ALERT_PUSH_LOCK = threading.Lock()


def _alert_push(home, secs):
    if not _ALERT_PUSH_LOCK.acquire(blocking=False):
        return
    try:
        EN.alert_push(home, secs)
    except Exception as e:                             # noqa: BLE001
        print('alert_push: %r' % e, flush=True)
    finally:
        _ALERT_PUSH_LOCK.release()


def _ha_push(home, ha):
    if not _HA_PUSH_LOCK.acquire(blocking=False):      # a slow ntfy call: skip this round, next one retries
        return
    try:
        EN.ha_push(home, ha)
    except Exception as e:                             # noqa: BLE001
        print('ha_push: %r' % e, flush=True)
    finally:
        _HA_PUSH_LOCK.release()


def main():
    home = S.home_dir()
    State.home = home
    st = load_json(os.path.join(home, 'state', 'status.json'), None)
    if st:
        State.status = json.dumps(st, ensure_ascii=False).encode()
    srv = ThreadingHTTPServer(('', PORT), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    threading.Thread(target=disk_loop, args=(home,), daemon=True).start()
    State.gpu_dev = gpu_dev()
    if State.gpu_dev:
        threading.Thread(target=gpu_loop, args=(State.gpu_dev,), daemon=True).start()
    threading.Thread(target=NET.ping_loop, daemon=True).start()
    has = features(home)
    if has['quota']:
        threading.Thread(target=usage_loop, args=(home,), daemon=True).start()
    if has['energy']:
        threading.Thread(target=EN.price_loop, args=(home,), daemon=True).start()
        threading.Thread(target=EN.usage_loop, args=(home,), daemon=True).start()
    while True:
        try:
            step(home)
        except Exception as e:                 # one bad sample must not take the page down
            print('sample failed: %r' % e, flush=True)
        time.sleep(INTERVAL)


if __name__ == '__main__':
    main()
