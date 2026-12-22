#!/usr/bin/env python3
"""Publish a section of the machine monitoring page (http://<hostname>:8765/, the `monitor` skill).

A section is one JSON file, MONITOR_HOME/sections/<id>.json (default ~/claude/monitor). The monitor
reads every file there every 30 s; it keeps the history of each phase and works out rates and ETAs,
so a producer only writes its current counts.

From Python:

    sys.path.insert(0, os.path.expanduser('~/.claude/skills/monitor'))
    import section
    section.publish('erdos3-v2', title='Erdős 3 v2', state='running',
                    phases=[{'name': 'Bundles', 'done': 235, 'total': 311, 'note': '7 in flight'}],
                    processes=[{'label': 'publisher', 'match': r'split_run\\.py'}])

From a shell (merges into the existing file; phases are matched by name):

    python3 ~/.claude/skills/monitor/section.py set erdos3-v2 --title 'Erdős 3 v2' \\
        --phase 'Bundles=235/311:running:7 in flight' --process 'publisher=split_run\\.py'
    python3 ~/.claude/skills/monitor/section.py set erdos3-v2 --state done
    python3 ~/.claude/skills/monitor/section.py remove erdos3-v2

A plain long-running process gets a job card instead (jobs.py): its own systemd unit, no heartbeats:

    python3 ~/.claude/skills/monitor/section.py run my-search --title 'My search' --log search.log \\
        --counter 'Nodes=nodes (\\d+)' --total 'Nodes=~2000000' -- ./search 13 0.45
"""
import argparse
import contextlib
import fcntl
import json
import os
import re
import sys
import time

# Card types, by who writes the state (kind_of): a headless agent's launcher, a carve driver, systemd (jobs.py),
# a script, or a Claude by hand.
KINDS = ('agent', 'carve', 'job', 'script', 'report')
SCRIPT_OWNER = re.compile(r'\.(service|timer)\b|\bsystemd user unit\b')
STATES = ('running', 'waiting', 'paused', 'done', 'failed')
ID = re.compile(r'^[a-z0-9][a-z0-9-]{0,63}$')


def home_dir(home=None):
    return home or os.environ.get('MONITOR_HOME') or os.path.expanduser('~/claude/monitor')


def path_of(sid, home=None):
    return os.path.join(home_dir(home), 'sections', sid + '.json')


def kind_of(sid, sec):
    """The card type. A section says 'script' or 'report' itself (publish writes script, `set` report); one
    written before 2026-12-22 is a script's if its owner is a unit."""
    if sec.get('job'):
        return 'job'
    if sid.startswith('headless-'):
        return 'agent'
    if sid.startswith('carve-'):
        return 'carve'
    return sec.get('kind') or ('script' if SCRIPT_OWNER.search(sec.get('owner') or '') else 'report')


def writer(home=None, cgroup=None):
    """Who is writing: {'agent': name} for a headless agent (its unit, or the name its launcher exports) or a job
    one started, else {'session': id} in a Claude session, else {}."""
    try:
        cgroup = open('/proc/self/cgroup').read() if cgroup is None else cgroup
    except OSError:
        cgroup = ''
    m = re.search(r'/headless-([\w.-]+)\.service', cgroup)
    if m or os.environ.get('HEADLESS_AGENT_NAME'):
        return {'agent': m.group(1) if m else os.environ['HEADLESS_AGENT_NAME']}
    m = re.search(r'/job-([a-z0-9-]+)\.service', cgroup)
    if m:
        try:
            return dict(json.load(open(path_of(m.group(1), home)))['job']['by'])
        except (OSError, ValueError, KeyError, TypeError):
            return {}
    s = os.environ.get('CLAUDE_CODE_SESSION_ID')
    return {'session': s[:8]} if s else {}


@contextlib.contextmanager
def locked(home=None):
    """Held around a read-modify-write of a section, so a job's end and a `set` don't undo each other."""
    d = os.path.join(home_dir(home), 'sections')
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, '.lock'), 'w') as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def validate(sec):
    """Every problem with a section dict, as a list of strings (empty: fine)."""
    p = []
    if not isinstance(sec.get('title'), str) or not sec.get('title').strip():
        p.append('title: a non-empty string')
    if not isinstance(sec.get('updated'), (int, float)):
        p.append('updated: a unix time')
    if sec.get('state') not in STATES:
        p.append('state: one of ' + ', '.join(STATES))
    for k in ('heartbeat_secs', 'expires_secs'):
        if k in sec and not (isinstance(sec[k], (int, float)) and sec[k] > 0):
            p.append(k + ': a positive number of seconds')
    for i, ph in enumerate(sec.get('phases', [])):
        if not isinstance(ph, dict) or not isinstance(ph.get('name'), str) or not ph.get('name'):
            p.append('phases[%d].name: a non-empty string' % i)
            continue
        for k in ('done', 'total'):
            if not isinstance(ph.get(k), (int, float)) or isinstance(ph.get(k), bool) or ph.get(k) < 0:
                p.append('phases[%d].%s: a number >= 0' % (i, k))
        if ph.get('state', 'running') not in STATES:
            p.append('phases[%d].state: one of %s' % (i, ', '.join(STATES)))
    if sec.get('kind', 'script') not in ('script', 'report'):
        p.append('kind: script or report (the other types are recognized)')
    if not isinstance(sec.get('push', False), bool):
        p.append('push: true or false')
    for k in ('alerts',):
        if not all(isinstance(a, str) for a in sec.get(k, [])):
            p.append(k + ': strings')
    for i, pr in enumerate(sec.get('processes', [])):
        try:
            re.compile(pr['match'])
            assert isinstance(pr['label'], str)
        except (re.error, KeyError, TypeError, AssertionError):
            p.append('processes[%d]: {"label": str, "match": a Python regex}' % i)
    if 'job' in sec:
        j = sec['job']
        if not (isinstance(j, dict) and all(isinstance(j.get(k), str) for k in ('unit', 'command', 'cwd', 'log', 'out'))
                and isinstance(j.get('started'), int) and isinstance(j.get('counters', []), list)):
            p.append('job: written by section.py run only')
    for i, ln in enumerate(sec.get('links', [])):
        if not (isinstance(ln, dict) and isinstance(ln.get('label'), str) and isinstance(ln.get('url'), str)):
            p.append('links[%d]: {"label": str, "url": str}' % i)
    return p


def write(sid, sec, home=None):
    """Validate and write atomically; raises ValueError on any problem."""
    if not ID.match(sid or ''):
        raise ValueError('id %r: lowercase letters, digits and dashes' % sid)
    probs = validate(sec)
    if probs:
        raise ValueError('section %s: %s' % (sid, '; '.join(probs)))
    f = path_of(sid, home)
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.tmp', 'w') as o:
        json.dump(sec, o, ensure_ascii=False, indent=1)
    os.replace(f + '.tmp', f)
    return f


def publish(sid, title, state='running', phases=(), alerts=(), processes=(), links=(), note='', owner='',
            heartbeat_secs=300, expires_secs=86400, home=None, now=None, push=False, kind='script'):
    """Write the whole section. A phase is {'name', 'done', 'total'} plus optional 'state' and 'note'.
    heartbeat_secs: how often this producer updates; three missed updates mark the section stale.
    expires_secs: a done or failed section leaves the page this long after its last update.
    push: each new alert of this section also pings dbenbenn's phone (energy.alert_push)."""
    sec = {'title': title, 'updated': int(now if now is not None else time.time()), 'state': state,
           'note': note, 'owner': owner, 'heartbeat_secs': heartbeat_secs, 'expires_secs': expires_secs,
           'kind': kind, 'alerts': list(alerts), 'processes': list(processes), 'links': list(links),
           'phases': [dict({'state': 'running', 'note': ''}, **p) for p in phases]}
    sec['by'] = sec['last_by'] = writer(home)
    if push:
        sec['push'] = True
    return write(sid, sec, home)


def remove(sid, home=None):
    try:
        os.remove(path_of(sid, home))
    except FileNotFoundError:
        pass


def parse_phase(spec):
    """'NAME=DONE/TOTAL[:STATE[:NOTE]]' -> phase dict (the note may contain colons)."""
    m = re.match(r'^([^=]+)=(\d+(?:\.\d+)?)/(\d+(?:\.\d+)?)(?::([a-z]+))?(?::(.*))?$', spec)
    if not m:
        raise argparse.ArgumentTypeError('phase %r: NAME=DONE/TOTAL[:STATE[:NOTE]]' % spec)
    num = lambda x: float(x) if '.' in x else int(x)
    return {'name': m.group(1).strip(), 'done': num(m.group(2)), 'total': num(m.group(3)),
            'state': m.group(4) or 'running', 'note': m.group(5) or ''}


def pair(kind, a, b):
    def f(spec):
        if '=' not in spec:
            raise argparse.ArgumentTypeError('%s %r: LABEL=VALUE' % (kind, spec))
        x, y = spec.split('=', 1)
        return {a: x, b: y}
    return f


def main(argv=None):
    ap = argparse.ArgumentParser(description='Publish a section of the monitoring page.')
    ap.add_argument('--home', help='monitor home (default $MONITOR_HOME or ~/claude/monitor)')
    sub = ap.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('set', help='create or update a section (merges into the existing file)')
    s.add_argument('id')
    s.add_argument('--title')
    s.add_argument('--state', choices=STATES)
    s.add_argument('--note')
    s.add_argument('--kind', choices=('script', 'report'),
                   help='card type: script when a script calls this on its own (default: report, written by hand)')
    s.add_argument('--owner', help='who runs it, e.g. "Claude session 777b33f5"')
    s.add_argument('--phase', action='append', type=parse_phase, default=[], help='NAME=DONE/TOTAL[:STATE[:NOTE]]')
    s.add_argument('--drop-phase', action='append', default=[], metavar='NAME')
    s.add_argument('--alert', action='append', default=[])
    s.add_argument('--clear-alerts', action='store_true')
    s.add_argument('--push', action=argparse.BooleanOptionalAction,
                   help='each new alert of this section also pings the phone via ntfy (kept until --no-push)')
    s.add_argument('--process', action='append', type=pair('process', 'label', 'match'), default=[],
                   help='LABEL=REGEX matched against process command lines')
    s.add_argument('--link', action='append', type=pair('link', 'label', 'url'), default=[], help='LABEL=URL')
    s.add_argument('--heartbeat', type=int, metavar='SECS')
    s.add_argument('--expires', type=int, metavar='SECS')
    j = sub.add_parser('run', help='run a command as its own systemd unit with a job card',
                       description='Run a command as the systemd user unit job-ID, which outlives the caller, with a '
                       'card whose state comes from systemd. The command line and the log are shown on the page.')
    j.add_argument('id')
    j.add_argument('--title', required=True)
    j.add_argument('--log', help='stderr, and stdout unless --out (appended; default MONITOR_HOME/logs/ID.log)')
    j.add_argument('--out', help='a separate file for stdout')
    j.add_argument('--counter', action='append', type=pair('counter', 'k', 'v'), default=[], metavar='NAME=REGEX',
                   help='chart a number from the log: the last match of group 1')
    j.add_argument('--count', action='append', type=pair('count', 'k', 'v'), default=[], metavar='NAME=REGEX',
                   help='chart how many lines of the log match so far')
    j.add_argument('--total', action='append', type=pair('total', 'k', 'v'), default=[], metavar='NAME=N',
                   help="the counter's end value, for a percentage and ETA; ~N for an estimate")
    j.add_argument('--cwd', help='default: here')
    j.add_argument('--env', action='append', default=[], metavar='K=V', help='PATH is passed anyway, nothing else is')
    j.add_argument('--nice', type=int, default=10)
    j.add_argument('--note', default='')
    j.add_argument('--owner', default='')
    j.add_argument('--link', action='append', type=pair('link', 'label', 'url'), default=[], help='LABEL=URL')
    j.add_argument('--expires', type=int, default=86400, metavar='SECS')
    j.add_argument('--push', action='store_true', help='ping the phone if it fails')
    j.add_argument('command', nargs='+', metavar='-- COMMAND')
    k = sub.add_parser('stop', help='stop a job started with run')
    k.add_argument('id')
    e = sub.add_parser('job-ended', help="(the job unit's ExecStopPost)")
    e.add_argument('id')
    r = sub.add_parser('remove', help='take a section off the page')
    r.add_argument('id')
    sub.add_parser('list', help='list sections')
    a = ap.parse_args(argv)
    if a.cmd in ('run', 'stop', 'job-ended'):
        import jobs
        try:
            if a.cmd == 'run':
                sec = jobs.launch(a.id, a.title, a.command, cwd=a.cwd, log=a.log, out=a.out, env=a.env, nice=a.nice,
                                  counters=jobs.counters_of([(c['k'], c['v']) for c in a.counter],
                                                            [(t['k'], t['v']) for t in a.total],
                                                            [(c['k'], c['v']) for c in a.count]),
                                  note=a.note, owner=a.owner, links=a.link, expires_secs=a.expires, push=a.push,
                                  home=a.home)
                print('started %s, log %s' % (sec['job']['unit'], sec['job']['log']))
            elif a.cmd == 'stop':
                jobs.stop(a.id, a.home)
            else:
                jobs.ended(a.id, home=a.home)
        except (ValueError, re.error) as e:
            ap.error(str(e))
        return
    if a.cmd == 'remove':
        try:
            job = json.load(open(path_of(a.id, a.home))).get('job')
        except (OSError, ValueError):
            job = None
        if job and not job.get('ended'):
            ap.error('%s is a running job: section.py stop it first' % a.id)
        remove(a.id, a.home)
        return
    if a.cmd == 'list':
        d = os.path.join(home_dir(a.home), 'sections')
        for f in sorted(os.listdir(d)) if os.path.isdir(d) else []:
            if f.endswith('.json'):
                try:
                    x = json.load(open(os.path.join(d, f)))
                    print('%-24s %-8s %s' % (f[:-5], x.get('state'), x.get('title')))
                except ValueError:
                    print('%-24s MALFORMED' % f[:-5])
        return
    with locked(a.home):
        _set(ap, a)


def _set(ap, a):
    try:
        sec = json.load(open(path_of(a.id, a.home)))
    except FileNotFoundError:
        if not a.title:
            ap.error('a new section needs --title')
        sec = {'heartbeat_secs': 300, 'expires_secs': 86400, 'note': '', 'owner': '', 'kind': 'report', 'by': writer(a.home)}
    for k in ('title', 'state', 'note', 'owner', 'kind'):
        if getattr(a, k) is not None:
            sec[k] = getattr(a, k)
    if sec.get('job') and (a.state or a.phase):
        ap.error('%s is a job: its state and counters come from systemd and its log' % a.id)
    sec.setdefault('state', 'running')
    if a.push is not None:
        sec['push'] = a.push
    if a.heartbeat:
        sec['heartbeat_secs'] = a.heartbeat
    if a.expires:
        sec['expires_secs'] = a.expires
    phases = [p for p in sec.get('phases', []) if p['name'] not in a.drop_phase]
    for p in a.phase:
        i = next((j for j, q in enumerate(phases) if q['name'] == p['name']), None)
        if i is None:
            phases.append(p)
        else:
            phases[i] = p
    sec['phases'] = phases
    sec['alerts'] = ([] if a.clear_alerts else sec.get('alerts', [])) + a.alert
    procs = {p['label']: p for p in sec.get('processes', [])}
    procs.update({p['label']: p for p in a.process})
    sec['processes'] = list(procs.values())
    links = {x['label']: x for x in sec.get('links', [])}
    links.update({x['label']: x for x in a.link})
    sec['links'] = list(links.values())
    sec['last_by'] = writer(a.home)
    if not sec.get('job'):                      # a job's is when it started or ended
        sec['updated'] = int(time.time())
    try:
        print(write(a.id, sec, a.home))
    except ValueError as e:
        ap.error(str(e))


if __name__ == '__main__':
    main(sys.argv[1:])
