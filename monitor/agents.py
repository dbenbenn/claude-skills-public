"""The monitor's headless-agent views (no tokens): the agents summary, carve-pipeline phases, the safe
file server behind the log viewer, and the subscription-quota sampler.

Everything is read from files under ~/claude/headless-agents/<name>/ (meta.json, state.json, usage.json,
last_text.txt, transcript.jsonl, brief.md; written by claude-private/tools/headless-agent) and from the
carve directories those agents work in (pipeline_state.json from carve_pipeline.py, run_state.json from
split_run). An agent whose state.json says running but that has no process (its launcher `--dir <its
directory>`, or `claude --name headless-<name>`) is shown as `died`: an agent killed outright (a full
disk, 2026-11-01) never writes its final state."""
import datetime
import glob
import hashlib
import json
import os
import re
import time
import urllib.request

PROC_DIR = '/proc'
DIED_NOTE = 'no process: died without writing its final state (state.json still says running)'
AGENTS_DIR = os.environ.get('AGENTS_DIR', os.path.expanduser('~/claude/headless-agents'))
JOBS_DIR = os.environ.get('JOBS_DIR', os.path.expanduser('~/.claude/jobs'))
PORTS_DIR = os.environ.get('PORTS_DIR', os.path.expanduser('~/claude/p2m-standalone/openai-ports'))
# a mission agent carves in missions/<agent>/ (q610-aesd-kenc8/carve128, 2026-12-02: its card listed no carve)
MISSIONS_DIR = os.environ.get('MISSIONS_DIR', os.path.expanduser('~/claude/p2m-standalone/missions'))
KEEP = 48 * 3600
QUOTA_KEEP = 7 * 86400
FINISHED_WINDOW = 24 * 3600
FILES = {'transcript.jsonl': 'text/plain', 'state.json': 'application/json', 'usage.json': 'application/json',
         'meta.json': 'application/json', 'brief.md': 'text/plain'}
MAX_BYTES = 512 * 1024
NAME = re.compile(r'^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$')

# the compact stages shown on the bar, and the carve_pipeline.py steps each one covers
STAGES = [('fetch', ['fetch', 'filter_patches']), ('port', ['port']), ('build', ['build', 'wsbuild', 'config']),
          ('graph', ['graph', 'extdefs']), ('plan', ['plan']), ('gen', ['gen', 'order']),
          ('measure', ['measure', 'calibrate']), ('prose', ['publish_prep', 'prose']),
          ('check', ['check_text', 'dryrun']), ('publish', ['publish'])]


# ---- safe file serving -----------------------------------------------------------------------

def safe_path(root, name, fname):
    """The real path of root/name/fname if name is a plain directory name, fname is on the allowlist
    and the resolved file stays inside root/name (no symlink out); else None."""
    if not NAME.match(name or '') or fname not in FILES:
        return None
    d = os.path.join(os.path.realpath(root), name)
    if os.path.islink(d) or not os.path.isdir(d):
        return None
    p = os.path.realpath(os.path.join(d, fname))
    if os.path.dirname(p) != d or not os.path.isfile(p):
        return None
    return p


def read_range(path, start, limit=MAX_BYTES):
    """(bytes, start, end, size) holding whole lines only. start < 0 counts from the end; a range that
    begins mid-line skips to the next line; the last, unfinished line is left for the next read
    (poll again from `end`). A single line longer than the cap is skipped."""
    size = os.path.getsize(path)
    start = max(0, size + start) if start < 0 else min(start, size)
    with open(path, 'rb') as f:
        mid = False
        if start > 0:
            f.seek(start - 1)
            mid = f.read(1) != b'\n'
        data = f.read(min(limit, size - start))
    capped = start + len(data) < size
    if mid:
        i = data.find(b'\n')
        if i < 0:
            return b'', start, (start + len(data) if capped else start), size
        data, start = data[i + 1:], start + i + 1
    j = data.rfind(b'\n')
    if j < 0:
        return b'', start, (start + len(data) if capped else start), size
    data = data[:j + 1]
    return data, start, start + len(data), size


# ---- the summary -----------------------------------------------------------------------------

def load(p, default=None):
    try:
        return json.load(open(p))
    except (OSError, ValueError):
        return default


def parse_time(s):
    for fmt in ('%Y-%m-%dT%H:%M:%S%z', '%Y-%m-%dT%H:%M:%S'):
        try:
            return datetime.datetime.strptime(s, fmt).timestamp()
        except (ValueError, TypeError):
            pass
    return None


def stage_status(stage_steps, steps):
    got = [steps[s]['status'] for s in stage_steps if s in steps]
    if not got:
        return 'pending'
    if 'failed' in got:
        return 'failed'
    if 'running' in got:
        return 'running'
    if len(got) == len(stage_steps) and all(g in ('done', 'skipped') for g in got):
        return 'done'
    return 'partial' if any(g in ('done', 'skipped') for g in got) else 'pending'


def pipeline_view(state):
    """{'stages': [{name, status}], 'current'} from one pipeline_state.json."""
    steps = state.get('steps', {}) if isinstance(state, dict) else {}
    stages = [{'name': n, 'status': stage_status(ss, steps)} for n, ss in STAGES]
    cur = next((s['name'] for s in stages if s['status'] in ('running', 'failed')), None) \
        or next((s['name'] for s in stages if s['status'] != 'done'), None)
    return {'stages': stages, 'current': cur}


def items_live(run_state):
    """(live, total) bundles and pieces in a split_run run_state.json; the statement: rows repeat pieces."""
    rows = [v for k, v in (run_state or {}).items() if k.startswith(('bundle:', 'piece:')) and isinstance(v, dict)]
    return sum(1 for v in rows if v.get('state') == 'live'), len(rows)


def carve_dirs(name, jobs=None, ports=None, missions=None):
    """Directories with a pipeline_state.json that belong to agent `name`: the job dir (to depth 3)
    and the ports and missions dirs of the same name."""
    jobs, ports, missions = jobs or JOBS_DIR, ports or PORTS_DIR, missions or MISSIONS_DIR
    found = []
    for base in (os.path.join(jobs, name), os.path.join(ports, name), os.path.join(missions, name)):
        for depth in range(0, 4):
            found += [os.path.dirname(p) for p in glob.glob(os.path.join(base, *['*'] * depth, 'pipeline_state.json'))]
    return sorted(set(found))


_targets = {}   # pipeline.json path -> (mtime, targets)


def carve_targets(d):
    p = os.path.join(d, 'pipeline.json')
    try:
        mt = os.stat(p).st_mtime
        if _targets.get(p, (None,))[0] != mt:
            t = json.load(open(p)).get('targets') or []
            _targets[p] = (mt, frozenset(x for x in t if isinstance(x, str)))
        return _targets[p][1]
    except (OSError, ValueError, AttributeError):
        return frozenset()


def goal_agent(d, registry, agents=None):
    """The queue agent working on carve dir `d` by its goals, for a dir not named after it (2026-12-22: q876 carved
    in ports/TateDivisors and its card said "setting up" for ten hours): the latest batch whose goals include all the
    carve's targets and which was running when the carve's state last changed."""
    agents = agents or AGENTS_DIR
    targets = carve_targets(d)
    if not targets:
        return None
    try:
        mt = os.path.getmtime(os.path.join(d, 'pipeline_state.json'))
    except OSError:
        return None
    groups = (registry or {}).get('groups') or {}
    for b in sorted(((registry or {}).get('batches') or {}).values(), key=lambda b: -(b.get('launched') or 0)):
        n = b.get('name') or ''
        if not NAME.match(n) or not targets <= {g for m in b.get('modules', []) for g in (groups.get(m) or {}).get('goals', [])}:
            continue
        st = load(os.path.join(agents, n, 'state.json'), {})
        start, end = parse_time(st.get('started')), parse_time(st.get('ended'))
        if start and start <= mt and (end is None or mt <= end):
            return n
    return None


def goal_carves(name, registry, ports=None, missions=None, agents=None):
    """The carve dirs that are `name`'s by their goals (goal_agent), not by their path."""
    ports, missions = ports or PORTS_DIR, missions or MISSIONS_DIR
    mine = {g['name'] for g in goals_for(name, registry)}
    if not mine:
        return []
    out = []
    for base in (ports, missions):
        for depth in ('*', os.path.join('*', '*')):
            for p in glob.glob(os.path.join(base, depth, 'pipeline.json')):
                d = os.path.dirname(p)
                t = carve_targets(d)
                if t and t <= mine and not carve_agent(d, agents, (base,)) and goal_agent(d, registry, agents) == name:
                    out.append(d)
    return sorted(out)


def earlier_batches(name, registry):
    """Names of the queue batches launched before batch `name` on any of its modules, newest first: a
    retry resumes their carves (q141-boltzmann-retry worked in ports/oaiq-080/bz)."""
    bs = list((registry or {}).get('batches', {}).values())
    me = next((b for b in bs if b.get('name') == name), None)
    if not me:
        return []
    mods = set(me.get('modules', []))
    prior = [b for b in bs if b.get('name') != name and mods & set(b.get('modules', []))
             and (b.get('launched') or 0) < (me.get('launched') or 0)]
    return [b['name'] for b in sorted(prior, key=lambda b: -(b.get('launched') or 0))]


def dir_view(d, label, earlier=None):
    st = load(os.path.join(d, 'pipeline_state.json'))
    if not isinstance(st, dict):
        return None
    v = pipeline_view(st)
    live = total = None
    for rs in (d, os.path.join(d, 'publish'), os.path.join(d, 'work')):
        r = load(os.path.join(rs, 'run_state.json'))
        if isinstance(r, dict):
            live, total = items_live(r)
            break
    # the carve's monitoring section (prove2me carvemonitor.section_id): the card charts its history
    sec = 'carve-' + hashlib.sha1(os.path.realpath(d).encode()).hexdigest()[:10]
    return dict(v, name=label, earlier=earlier, live=live, total=total, section=sec,
                mtime=int(os.path.getmtime(os.path.join(d, 'pipeline_state.json'))))


def phases_for(name, jobs=None, ports=None, registry=None, missions=None, agents=None):
    """None when the agent has no carve state yet, else {'dirs': [{name, stages, current, live, total,
    earlier}]}: its own carve dirs, then those of the earlier queue batches on its modules, labelled
    '<earlier batch>/<dir>' (earlier = that batch's name)."""
    jobs, ports, missions = jobs or JOBS_DIR, ports or PORTS_DIR, missions or MISSIONS_DIR
    out = [dir_view(d, os.path.basename(d)) for d in
           carve_dirs(name, jobs, ports, missions) + goal_carves(name, registry, ports, missions, agents)]
    for e in earlier_batches(name, registry):
        for d in carve_dirs(e, jobs, ports, missions):
            base = next((b for b in (os.path.join(r, e) for r in (jobs, ports, missions))
                         if (d + os.sep).startswith(b + os.sep)), os.path.dirname(d))
            rel = os.path.relpath(d, base)
            out.append(dir_view(d, e if rel == '.' else e + '/' + rel, e))
    out = [x for x in out if x]
    return {'dirs': out} if out else None


def goals_for(name, registry):
    """[{name, id, url}] for a queue agent (batch `name`), from the queue's registry.json."""
    out = []
    for b in (registry or {}).get('batches', {}).values():
        if b.get('name') != name:
            continue
        for mod in b.get('modules', []):
            g = registry.get('groups', {}).get(mod, {})
            for goal in g.get('goals', []):
                tid = g.get('ids', {}).get(goal)
                out.append({'name': goal, 'id': tid, 'url': 'https://prove2.me/theorems/' + tid if tid else None})
    return out


CARVE_TITLE = re.compile(r'^(?:\S+ carve |Carve )(\S+): ')
_run_ids = {}   # run_state.json path -> (mtime, {piece name: id})


def carve_goals(sec, registry):
    """[{name, id, url}]: the prove2.me goals a carve section works towards (2026-11-17, dbenbenn could not tell
    which carve was for which goal). The carve dir is in the driver's title; its pipeline.json (or config.json)
    lists the targets by name. Ids from the queue registry (groups[*].ids), else from the carve's own
    publish/run_state.json (a carve outside the queue that published its goal itself, as q361v3 did)."""
    m = CARVE_TITLE.match(sec.get('title') or '')
    if not str(sec.get('id', '')).startswith('carve-') or not m:
        return []
    d = os.path.expanduser(m.group(1))
    targets = []
    for f in ('pipeline.json', 'config.json'):
        try:
            targets = json.load(open(os.path.join(d, f))).get('targets') or []
        except (OSError, ValueError, AttributeError):
            continue
        if targets:
            break
    ids = {}
    for g in ((registry or {}).get('groups') or {}).values():
        ids.update(g.get('ids') or {})
    if any(t not in ids for t in targets):
        rs = os.path.join(d, 'publish', 'run_state.json')
        try:
            mt = os.stat(rs).st_mtime
            if _run_ids.get(rs, (None,))[0] != mt:
                st = json.load(open(rs))
                _run_ids[rs] = (mt, {k[6:]: v['id'] for k, v in st.items()
                                     if k.startswith('piece:') and isinstance(v, dict) and v.get('id')})
            ids = dict(_run_ids[rs][1], **ids)
        except (OSError, ValueError, AttributeError):
            pass
    return [{'name': t, 'id': ids.get(t), 'url': 'https://prove2.me/theorems/' + ids[t] if ids.get(t) else None}
            for t in targets if isinstance(t, str)]


def carve_dir(sec):
    """The carve directory a `carve-*` section reports on (from the driver's title), or None."""
    m = CARVE_TITLE.match(sec.get('title') or '')
    if not str(sec.get('id', '')).startswith('carve-') or not m:
        return None
    return os.path.realpath(os.path.expanduser(m.group(1)))


def carve_agent(d, agents=None, bases=None, registry=None):
    """The headless agent whose carve dir `d` is: <base>/<agent>/... for the jobs, ports and missions bases,
    when headless-agents/<agent>/state.json exists; else, with a registry, the one whose goals it carves."""
    agents = agents or AGENTS_DIR
    for b in bases or (JOBS_DIR, PORTS_DIR, MISSIONS_DIR):
        b = os.path.realpath(b)
        if d and (d + os.sep).startswith(b + os.sep) and d != b:
            name = os.path.relpath(d, b).split(os.sep)[0]
            if NAME.match(name) and os.path.isfile(os.path.join(agents, name, 'state.json')):
                return name
    return goal_agent(d, registry, agents) if d and registry else None


STOPPED_AT = re.compile(r'^stopped at ([a-z][a-z0-9_]{0,40})\b')


def carve_step_log(d, sec):
    """(step, path) of the log of the step a failed carve stopped at (its note 'stopped at <step>: ...'), or None."""
    m = STOPPED_AT.match(sec.get('note') or '') or next(
        (STOPPED_AT.match(a) for a in sec.get('alerts') or sec.get('warnings') or [] if STOPPED_AT.match(a)), None)
    if not d or not m:
        return None
    p = os.path.join(d, 'logs', m.group(1) + '.log')
    return (m.group(1), p) if os.path.isfile(p) and not os.path.islink(p) else None


def process_args():
    """Every argument of every process's command line, as a set (one /proc scan per refresh)."""
    out = set()
    for pid in os.listdir(PROC_DIR) if os.path.isdir(PROC_DIR) else []:
        try:
            with open(os.path.join(PROC_DIR, pid, 'cmdline'), 'rb') as f:
                out.update(a.decode(errors='replace').rstrip('/') for a in f.read().split(b'\0') if a)
        except OSError:
            continue
    return out


def alive(root, name, args=None):
    args = process_args() if args is None else args
    return os.path.join(root, name).rstrip('/') in args or 'headless-' + name in args


def checked_state(root, name, st, args=None):
    """state.json's dict, with a running agent that has no process marked `died`."""
    if st.get('state') == 'running' and not alive(root, name, args):
        st = dict(st, state='died', note=DIED_NOTE)
    return st


def state_view(root, name, body):
    """The bytes /agent/<name>/state.json serves: the file, a dead running agent marked `died`."""
    try:
        st = json.loads(body)
    except ValueError:
        return body
    if not isinstance(st, dict):
        return body
    got = checked_state(root, name, st)
    return body if got is st else json.dumps(got, indent=1).encode()


def started_by(name, meta, registry=None):
    """{kind, name} of what started the agent: its meta.json `by` (headless-agent/started_by.py); for one launched
    before that was recorded (2026-12-22), the queue's registry or the name the hand-off service or tracker gives."""
    if meta.get('by'):
        return meta['by']
    if any(b.get('name') == name for b in ((registry or {}).get('batches') or {}).values()):
        return {'kind': 'queue', 'name': 'oai-queue'}
    if name.startswith('w-'):
        return {'kind': 'handoff', 'name': 'handoff'}
    if re.match(r'm-.+-(submitted|approved)(-\d+)?$', name):
        return {'kind': 'tracker', 'name': 'mission-tracker'}
    return None


def summarize(name, root, now, registry=None, cost_hist=None, jobs=None, ports=None, args=None, full=True):
    """full=False skips goals and phases (the carve-dir globbing, ~4 ms an agent): agents_json fills them in only for
    the agents it shows (2026-12-20: 1,100 hidden finished agents made agents.json take 5-16 s)."""
    d = os.path.join(root, name)
    meta, st, us = (load(os.path.join(d, f), {}) for f in ('meta.json', 'state.json', 'usage.json'))
    st = checked_state(root, name, st, args)
    try:
        last = open(os.path.join(d, 'last_text.txt'), errors='replace').read().strip().replace('\n', ' ')[:300]
    except OSError:
        last = ''
    try:
        tmtime = os.path.getmtime(os.path.join(d, 'transcript.jsonl'))
    except OSError:
        tmtime = None
    key = st.get('apiKeySource', 'none')
    started = parse_time(st.get('started') or meta.get('launched'))
    ended = parse_time(st.get('ended'))
    return {'name': name, 'model': st.get('model') or meta.get('model'), 'mode': st.get('mode') or meta.get('mode'),
            'auth': 'subscription' if key in (None, 'none') else 'key', 'state': st.get('state', 'unknown'),
            'note': st.get('note', ''), 'started': started, 'ended': ended,
            'cost': us.get('estimated_cost_usd'), 'cost_exact': us.get('cost_is_exact'),
            'by': started_by(name, meta, registry), 'budget': meta.get('budget_usd'), 'cost_series': (cost_hist or {}).get(name, []),
            'last_text': last, 'active': int(tmtime) if tmtime else None,
            **({'goals': goals_for(name, registry), 'phases': phases_for(name, jobs, ports, registry)} if full else {})}


def agents_json(root, now, registry=None, cost_hist=None, jobs=None, ports=None, queue=None):
    """Running first, then agents that finished in the last 24 h (newest first); `queue` is the OAI queue's
    overview.json (waiting, retry_waiting, running, needs_person), passed through for the card's header."""
    rows, args = [], process_args()
    for n in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        if not NAME.match(n) or not os.path.isfile(os.path.join(root, n, 'state.json')):
            continue
        rows.append(summarize(n, root, now, registry, cost_hist, jobs, ports, args, full=False))
    running = [r for r in rows if r['state'] == 'running']
    recent = [r for r in rows if r['state'] != 'running'
              and now - (r['ended'] or r['active'] or r['started'] or 0) <= FINISHED_WINDOW]
    for r in running + recent:                     # only the shown ones: see summarize
        r['goals'], r['phases'] = goals_for(r['name'], registry), phases_for(r['name'], jobs, ports, registry, agents=root)
    key = lambda r: -(r['ended'] or r['active'] or r['started'] or 0)
    return {'updated': int(now), 'running': sorted(running, key=lambda r: -(r['started'] or 0)),
            'recent': sorted(recent, key=key), 'hidden': len(rows) - len(running) - len(recent), 'queue': queue}


def record_costs(hist, root, now):
    """hist[name] = [[t, cost]] (a point when the cost changes), 48 h; drops agents that left."""
    names = set()
    for n in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        us = load(os.path.join(root, n, 'usage.json'))
        if not isinstance(us, dict) or us.get('estimated_cost_usd') is None:
            continue
        names.add(n)
        h = hist.setdefault(n, [])
        if not h or h[-1][1] != us['estimated_cost_usd']:
            h.append([int(now), us['estimated_cost_usd']])
        h[:] = [x for x in h if x[0] >= now - KEEP] or h[-1:]    # an idle agent keeps its last cost
    for n in list(hist):
        if n not in names or not hist[n]:
            del hist[n]


# ---- subscription quota ----------------------------------------------------------------------

FIRST_READ = 256 * 1024


def quota_event(text):
    """The last rate_limit_event's unified windows in text (complete JSON lines):
    {'five_hour': (util %, resetsAt), 'seven_day': (...)}, only the windows the event reports, or None.
    Utilization is a 0..1 fraction. Since 2026-10-31 the events carry the seven-day window alone."""
    found = None
    for line in text.splitlines():
        if '"rate_limit_event"' not in line:
            continue
        try:
            w = json.loads(line)['rate_limit_info']['unifiedWindows']
        except (ValueError, KeyError, TypeError):
            continue
        cur = {}
        for k in ('five_hour', 'seven_day'):
            try:
                cur[k] = (round(float(w[k]['utilization']) * 100, 2), int(w[k]['resetsAt']))
            except (KeyError, TypeError, ValueError):
                pass
        if cur:
            found = cur
    return found


USAGE_URL = 'https://api.anthropic.com/api/oauth/usage'
CREDENTIALS = os.path.expanduser('~/.claude/.credentials.json')
API_FRESH = 900          # an endpoint reading older than this gives way to the transcripts' records


def parse_usage(obj):
    """The usage endpoint's reply -> {'five_hour': (util %, resets epoch), 'seven_day': (...)}, only the
    windows it reports (null ones left out). Utilization is already a percent there, unlike the
    transcripts' 0..1 fraction; resets_at is ISO 8601."""
    out = {}
    for k in ('five_hour', 'seven_day'):
        w = obj.get(k) if isinstance(obj, dict) else None
        if not isinstance(w, dict):
            continue
        try:
            t = datetime.datetime.fromisoformat(w['resets_at'].replace('Z', '+00:00')).timestamp()
            out[k] = (round(float(w['utilization']), 2), int(round(t / 60) * 60))   # 15:59:59.5 -> 16:00, as the transcripts say
        except (KeyError, TypeError, ValueError, AttributeError):
            pass
    return out


def fetch_usage(cred=CREDENTIALS, now=None, timeout=20):
    """GET the subscription usage endpoint (unofficial, may change) with Claude Code's OAuth token.
    Only reads the token: refreshing it would rotate the refresh token under Claude Code, so an
    expired token raises and the caller falls back. Raises on any failure; returns parse_usage(...)."""
    now = time.time() if now is None else now
    with open(cred) as f:
        o = json.load(f)['claudeAiOauth']
    if o.get('expiresAt') and o['expiresAt'] / 1000 <= now:
        raise RuntimeError('OAuth token expired (no Claude Code session has refreshed it)')
    req = urllib.request.Request(USAGE_URL, headers={
        'Authorization': 'Bearer ' + o['accessToken'], 'anthropic-beta': 'oauth-2025-04-20',
        'User-Agent': 'monitor'})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        w = parse_usage(json.loads(r.read()))
    if not w:
        raise RuntimeError('usage reply had no five_hour or seven_day window')
    return w


def update_quota(q, root, now, api=None):
    """q = {'offsets': {path: pos}, 'series': [[t, five %, five reset, seven %, seven reset]]}, a window
    the event did not report as None.
    api = the poller's {'t', 'windows'}: while under API_FRESH old it is the reading (q['source'] =
    'api'). Otherwise the transcripts: reads only the new bytes of each transcript that grew; the event
    from the most recently written file wins. Appends a sample when the windows changed or 10 minutes
    passed. Returns q."""
    offs = q.setdefault('offsets', {})
    best = None
    for p in glob.glob(os.path.join(root, '*', 'transcript.jsonl')):
        try:
            size, mtime = os.path.getsize(p), os.path.getmtime(p)
        except OSError:
            continue
        pos = offs.get(p)
        if pos is not None and size <= pos:
            offs[p] = min(pos, size)
            continue
        start = pos if pos is not None else max(0, size - FIRST_READ)
        try:
            with open(p, 'rb') as f:
                f.seek(start)
                data = f.read(size - start)
        except OSError:
            continue
        j = data.rfind(b'\n')
        offs[p] = start + j + 1 if j >= 0 else start
        ev = quota_event(data[:j + 1].decode(errors='replace')) if j >= 0 else None
        if ev and (best is None or mtime > best[0]):
            best = (mtime, ev)
    for p in list(offs):
        if not os.path.exists(p):
            del offs[p]
    series = q.setdefault('series', [])
    if api and api.get('windows') and now - api.get('t', 0) <= API_FRESH:
        best = (api['t'], {k: tuple(v) for k, v in api['windows'].items()})
        q['source'] = 'api'
    elif best:
        q['source'] = 'transcripts'
    if best:
        ev = best[1]
        five, seven = ev.get('five_hour', (None, None)), ev.get('seven_day', (None, None))
        row = [int(now), five[0], five[1], seven[0], seven[1]]
        if not series or series[-1][1:] != row[1:] or now - series[-1][0] >= 600:
            series.append(row)
    series[:] = [r for r in series if r[0] >= now - QUOTA_KEEP]
    return q
