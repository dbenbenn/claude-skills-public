"""Carver limits learned from what the verifier actually did, instead of fixed constants.

dbenbenn 2026-11-09: "I always wonder if we could make the strategy a bit more responsive ... where it
dynamically adjusts thresholds based on feedback." The fixed limits kept going stale: the piece memory cap was
tuned on one bad day (q153, 2026-11-07/08) and passed 7,177 MiB the next; the closure ceilings were tuned on
q257 (2026-11-11), and on 2026-11-28 the GRHLean (star) carve published 380 bundles whose closures reached
9,356 s and 1.82 GB, first try for the deepest.

**The outcome log.** Every informative verifier answer is appended to one JSON-lines file shared by every carve
on the machine (the verifier is shared): `P2M_VERIFIER_LOG`, default ~/.local/state/p2m/verifier-outcomes.jsonl.
A row is {at, carve, item, outcome, m}: `outcome` is one of OUTCOMES (outcome_of: other results, such as a
database drop or a compile error, say nothing about size and are not logged), and `m` the item's local
measurements from carve_measure's times.json (`rss_mib`, `secs`, `closure_bytes`) and its import closure's
summed local seconds (`closure_secs`, carvepipeline.closure_sums). splitrun records each result as it comes in;
`scripts/verifier_limits.py backfill DIR` reads a finished carve's PROGRESS.log.

**A learned limit** (learned): the tries of the last WINDOW_DAYS on the limit's metric are put in bands (linear for
memory and time, geometric for closures), and each band keeps its PER_BAND most recent tries. A band with at
least MIN_TRIES is good when its failure share is at most the limit's `max_fail`, else bad. The limit is the
default, raised to the top of the highest good band that lies below every bad band, and lowered to the bottom
of the lowest bad band. Bad bands with OVERRULE good bands above every one of them are ignored: when
everything larger passes, size was not the cause. A band's failure share weights each try by its age (HALF_LIFE_DAYS) and keeps at most
PER_ITEM tries of one item. So passes above the default raise it, a run of failures below it (a bad server day)
lowers it by itself, and with no data it is the default. A person's setting (pipeline.json) always wins.

**Probes** (probe_pick): an item over a learned limit, but within `reach` bands of it, may be sent anyway as a
probe, at most PROBES_PER_HOUR per limit across all carves (`P2M_VERIFIER_PROBES`, beside the log). Its outcome
lands in the log like any other and moves the limit. Only resubmittable items (pieces) are probed
automatically, for memory and, since 2026-11-29, time (carvepipeline time_probes); a solution submitted by hand logs
its verdict with `scripts/verifier_limits.py record` (prune_solution.py --check prints the line): a published bundle or statement freezes the carve's shape, so for the closure limits a person
decides (publish the heaviest few early: openai-ports.md, "Closure chains").
"""
import json
import math
import os
import re
import time

from . import verdicts as V

WINDOW_DAYS = 21        # outcomes older than this are ignored
PER_BAND = 40           # most recent tries kept per band
PER_ITEM = 3            # most recent tries of one item kept per band: q250's `tr` (2026-11-11) retried the same two
                        # items 57 times, which alone made a band look bad for every carve after it
HALF_LIFE_DAYS = 7      # a try's weight halves every this many days, so a new regime outweighs an old one (GRHLean
                        # 2026-11-28 against q250 2026-11-11) while a bad day today counts in full
MIN_TRIES = 8           # tries a band needs before it says anything
OVERRULE = 2            # good bands (MIN_TRIES each) above every bad band that make the bad ones outages, not the limit
PROBES_PER_HOUR = 3     # probes per limit per hour, all carves together (P2M_PROBES_PER_HOUR overrides; tests: 0)

OUTCOMES = ('ok', 'cold', 'dep_oom', 'memory', 'own_timeout')

_COLD = re.compile(r"Internal error while publishing: Module compilation timed out|"
                   r"Failed to materialize the target's dependencies")


class Spec(object):
    def __init__(self, name, metric, kinds, fails, step=None, factor=None, max_fail=0.10, reach=2, unit=''):
        self.name, self.metric, self.kinds, self.fails = name, metric, tuple(kinds), frozenset(fails)
        self.step, self.factor, self.max_fail, self.reach, self.unit = step, factor, max_fail, reach, unit

    def band(self, v):
        """(lo, hi) of the band holding value v."""
        if self.factor:
            i = math.floor(math.log(max(v, 1e-9)) / math.log(self.factor))
            return self.factor ** i, self.factor ** (i + 1)
        i = math.floor(v / self.step)
        return i * self.step, (i + 1) * self.step

    def above(self, limit):
        """The top of the probe reach: `reach` bands over the band holding the limit."""
        hi = self.band(limit)[1]
        return hi * self.factor ** self.reach if self.factor else hi + self.reach * self.step


# max_fail: a memory kill or own timeout costs a split, so 10%; a cold-worker timeout is retried unchanged and has
# always passed in the end, so closures are bad only when a quarter of tries fail (q153 at 300-600 MB: ~45%;
# GRHLean 2026-11-28: ~10% everywhere)
SPECS = {
    'piece_rss': Spec('piece_rss', 'rss_mib', ['piece'], ['memory', 'dep_oom'], step=100, unit='MiB'),
    'piece_secs': Spec('piece_secs', 'secs', ['piece'], ['own_timeout'], step=10, unit='s'),
    'closure_secs': Spec('closure_secs', 'closure_secs', ['bundle', 'statement', 'piece'], ['cold', 'dep_oom'],
                         factor=1.25, max_fail=0.25, unit='s'),
    'closure_bytes': Spec('closure_bytes', 'closure_bytes', ['bundle', 'statement', 'piece'], ['cold', 'dep_oom'],
                          factor=1.25, max_fail=0.25, unit='B'),
}


def log_path():
    return os.path.expanduser(os.environ.get('P2M_VERIFIER_LOG') or '~/.local/state/p2m/verifier-outcomes.jsonl')


def probe_path():
    return os.environ.get('P2M_VERIFIER_PROBES') or os.path.join(os.path.dirname(log_path()), 'verifier-probes.jsonl')


def outcome_of(status, msg, item_kind):
    """What a verifier result says about size, or None: 'ok', 'cold' (a cold worker timed out building or loading the
    imports), 'dep_oom' (killed for memory building the imports), 'memory' (a piece's hidden failure: a memory kill
    whenever the tail showed, q153), 'own_timeout'."""
    k = V.classify(status, msg)
    if k == 'accepted':
        return 'ok'
    if k == 'transient':
        return 'cold' if _COLD.search(msg or '') else None
    if k == 'own_timeout':
        return 'own_timeout'
    if k == 'dependency_oom':
        return 'dep_oom'
    if k == 'hidden' and item_kind == 'piece':
        return 'memory'
    return None


def _append(path, row):
    os.makedirs(os.path.dirname(path) or '.', exist_ok=True)
    with open(path, 'a', encoding='utf-8') as f:
        f.write(json.dumps(row, sort_keys=True) + '\n')


def record(carve, item, outcome, metrics, at=None):
    """Append one outcome (OUTCOMES) of `item` ('kind:name') with its measurements to the shared log. Never raises:
    the log is advice, and a publisher must not stop over it."""
    if outcome not in OUTCOMES:
        return
    m = {k: v for k, v in (metrics or {}).items() if isinstance(v, (int, float)) and v > 0}
    try:
        _append(log_path(), {'at': round(at or time.time(), 1), 'carve': carve, 'item': item, 'outcome': outcome, 'm': m})
        _CACHE.clear()
    except OSError:
        pass


_CACHE = {}


def load(path=None):
    """The log's rows (cached until the file changes)."""
    p = path or log_path()
    try:
        st = os.stat(p)
    except OSError:
        return []
    key = (p, st.st_mtime, st.st_size)
    if key not in _CACHE:
        rows = []
        for line in open(p, encoding='utf-8'):
            try:
                rows.append(json.loads(line))
            except ValueError:
                continue
        _CACHE.clear()
        _CACHE[key] = rows
    return _CACHE[key]


class Limit(object):
    def __init__(self, name, value, default, why, bands):
        self.name, self.value, self.default, self.why, self.bands = name, value, default, why, bands

    def __float__(self):
        return float(self.value)

    def describe(self):
        return '%s %s (default %s; %s)' % (self.name, fmt(self.name, self.value), fmt(self.name, self.default), self.why)


def fmt(name, v):
    s = SPECS[name]
    if s.unit == 'B':
        return '%.2f GB' % (v / 1e9) if v >= 1e9 else '%.0f MB' % (v / 1e6)
    return '%.0f %s' % (v, s.unit)


def bands(name, rows=None, now=None):
    """[(lo, hi, tries, fails, fail share)] of the limit's metric over the window, lowest first: the PER_BAND most
    recent tries per band, PER_ITEM per item; the share weighs each try by age (HALF_LIFE_DAYS)."""
    s = SPECS[name]
    now = now or time.time()
    by = {}
    for r in rows if rows is not None else load():
        v = (r.get('m') or {}).get(s.metric)
        kind = (r.get('item') or '').split(':', 1)[0]
        if not v or kind not in s.kinds or r.get('outcome') not in OUTCOMES or now - r.get('at', 0) > WINDOW_DAYS * 86400:
            continue
        if s.name == 'piece_rss' and r['outcome'] == 'own_timeout':
            continue                                 # a timeout says nothing of memory
        if s.name == 'piece_secs' and r['outcome'] in ('memory', 'dep_oom'):
            continue
        by.setdefault(s.band(v), []).append(r)
    out = []
    for b in sorted(by):
        per, got = {}, []
        for r in sorted(by[b], key=lambda r: -r.get('at', 0)):
            k = (r.get('carve'), r.get('item'))
            if per.get(k, 0) < PER_ITEM and len(got) < PER_BAND:
                per[k] = per.get(k, 0) + 1
                got.append(r)
        w = [0.5 ** ((now - r.get('at', now)) / (HALF_LIFE_DAYS * 86400.0)) for r in got]
        wf = sum(x for x, r in zip(w, got) if r['outcome'] in s.fails)
        out.append((b[0], b[1], len(got), sum(1 for r in got if r['outcome'] in s.fails), wf / sum(w) if sum(w) else 0.0))
    return out


def learned(name, default, rows=None, now=None):
    """The Limit for SPECS[name] from the log (module docstring); `default` when the log says nothing."""
    s = SPECS[name]
    bs = bands(name, rows, now)
    judged = [(lo, hi, n, f, share <= s.max_fail) for lo, hi, n, f, share in bs if n >= MIN_TRIES]
    bad = [b for b in judged if not b[4]]
    # q895, q897, q888 (2026-12): failures in low bands while everything larger passes are outages, not the limit (one
    # cold morning cut closure_bytes from 659 MB to 71 MB for every carve). OVERRULE good bands above every bad one say so
    over = ''
    if bad and len([g for g in judged if g[0] >= bad[-1][1]]) >= OVERRULE:
        over = '; overruled: %d/%d tries failed in %s-%s, larger ones pass' % (
            sum(x[3] for x in bad), sum(x[2] for x in bad), fmt(name, bad[0][0]), fmt(name, bad[-1][1]))
        bad = []
    low_bad = bad[0][0] if bad else None
    good = [b for b in judged if b[4] and (low_bad is None or b[1] <= low_bad)]
    value, why = default, 'no band with %d+ tries in %d days' % (MIN_TRIES, WINDOW_DAYS) if not judged else 'the log agrees'
    if good and good[-1][1] > default:
        value = good[-1][1]
        why = 'raised: %d/%d tries failed in %s-%s' % (good[-1][3], good[-1][2], fmt(name, good[-1][0]), fmt(name, good[-1][1]))
    if low_bad is not None and low_bad < value:
        b = bad[0]
        value = low_bad
        why = 'lowered: %d/%d tries failed in %s-%s' % (b[3], b[2], fmt(name, b[0]), fmt(name, b[1]))
    return Limit(name, value, default, why + over, bs)


def value(name, default, override=None):
    """A person's setting (`override`, when set), else the learned limit's value."""
    if override:
        return override
    try:
        return learned(name, default).value
    except Exception:                                # a damaged log never stops a carve
        return default


def probes_used(name, now=None, path=None):
    now = now or time.time()
    p = path or probe_path()
    if not os.path.exists(p):
        return 0
    n = 0
    for line in open(p, encoding='utf-8'):
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if r.get('limit') == name and now - r.get('at', 0) < 3600:
            n += 1
    return n


def probe_pick(name, limit, candidates, carve, already=(), now=None, quota=None):
    """Probes among `candidates` [(item, value)] over `limit` but within the limit's reach, the smallest first, at most
    `quota` an hour for this limit across all carves; each picked one is noted in the probe log. `already`: items
    picked before (never counted again)."""
    s = SPECS[name]
    top = s.above(limit)
    if quota is None:
        quota = int(os.environ.get('P2M_PROBES_PER_HOUR', PROBES_PER_HOUR))
    room = quota - probes_used(name, now)
    if room <= 0:
        return []
    got = [i for i, v in sorted(candidates, key=lambda x: x[1]) if limit < v <= top and i not in set(already)][:room]
    for i in got:
        v = dict(candidates)[i]
        try:
            _append(probe_path(), {'at': round(now or time.time(), 1), 'limit': name, 'carve': carve, 'item': i, 'value': v})
        except OSError:
            pass
    return got


# ---------------------------------------------------------------------------- measurements

def metrics(plan, times):
    """{item: {rss_mib, secs, closure_bytes, closure_secs}} from a plan and its times.json (closure_secs: the local
    seconds of the item's whole import closure, carvepipeline.closure_sums, unmeasured modules counting 0)."""
    from .carvepipeline import closure_sums
    out = {}
    for secs, item, _, missing in closure_sums(plan, times):
        out[item] = {'closure_secs': secs} if not missing else {}
    for item, t in times.items():
        if not isinstance(t, dict) or not t.get('ok', True):
            continue
        if ':' not in item:
            item = 'bundle:' + item
        m = out.setdefault(item, {})
        for k in ('rss_mib', 'secs', 'secs_core', 'closure_bytes'):
            if t.get(k):
                m[k] = t[k]
    return out


def find_times(plan_path):
    """The times.json of the carve a publish/plan.json belongs to: config.json `work` beside publish/, else
    work/ or carve_work/ there; None."""
    d = os.path.dirname(os.path.dirname(os.path.abspath(plan_path)))
    cands = []
    try:
        w = json.load(open(os.path.join(d, 'config.json'))).get('work')
        if w:
            cands.append(os.path.join(os.path.expanduser(w), 'times.json'))
    except (OSError, ValueError):
        pass
    cands += [os.path.join(d, 'work', 'times.json'), os.path.join(d, 'carve_work', 'times.json')]
    return next((c for c in cands if os.path.exists(c)), None)


_LINE = re.compile(r'^(\d{4}-\d\d-\d\d \d\d:\d\d)\s+(\S+)\s+(publish|verdict)\s+(\S+)\s?(.*)$')


def backfill(carve_dir, carve=None, dry=False):
    """Outcome rows from a carve's publish/PROGRESS.log (publish and verdict lines; local times) and its times.json,
    appended to the log unless `dry`; rows already logged for this carve are skipped. Returns the rows."""
    pub = os.path.join(carve_dir, 'publish')
    plan_path = os.path.join(pub, 'plan.json')
    tp = find_times(plan_path)
    if not (os.path.exists(plan_path) and tp):
        raise SystemExit('%s: needs publish/plan.json and a times.json' % carve_dir)
    carve = carve or os.path.basename(os.path.abspath(carve_dir).rstrip('/'))
    M = metrics(json.load(open(plan_path)), json.load(open(tp)))
    seen = {(r.get('item'), r.get('at')) for r in load() if r.get('carve') == carve}
    rows = []
    for line in open(os.path.join(pub, 'PROGRESS.log'), encoding='utf-8'):
        g = _LINE.match(line.rstrip('\n'))
        if not g:
            continue
        when, name, action, status, msg = g.groups()
        # a statement and its piece share a name: `publish` is a bundle's or a statement's, `verdict` a piece's
        if ':' in name:
            item = name
        elif action == 'verdict':
            item = 'piece:' + name
        else:
            item = 'bundle:' + name if 'bundle:' + name in M else 'statement:' + name
        o = outcome_of(status, msg if status not in ('ACCEPTED', 'SKETCH_ACCEPTED', 'PUBLISHED') else '',
                       item.split(':', 1)[0])
        if not o:
            continue
        at = time.mktime(time.strptime(when, '%Y-%m-%d %H:%M'))
        if (item, round(at, 1)) in seen:
            continue
        rows.append({'at': round(at, 1), 'carve': carve, 'item': item, 'outcome': o, 'm': M.get(item, {})})
    if not dry:
        for r in rows:
            _append(log_path(), r)
        _CACHE.clear()
    return rows
