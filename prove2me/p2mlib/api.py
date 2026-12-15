"""The prove2.me API client -- the one copy (it was p2m.py, with paging, polling and the graph
helpers re-implemented per script).

Every assumption here is pinned by tests/test_live_contract.py, which sync_workspace.py runs at
the start of each session:
* lists are paged: `paginate` (offset/limit; a short page ends the list, which is right only
  because `limit=100` really returns 100 while more exist) and `paginate_numbered` (`?page=N`,
  which reports `total`; an unpaginated GET /submissions once returned 100 of 981);
* a verdict that has not arrived is PENDING, never a rejection (`poll_verdict`; a 21-minute
  compile was once reported as "not accepted: None");
* any submission's Lean source is served (`submission_source`);
* a deprecated proof is hidden from the graph, and only GET /submissions/:id says deprecated_at.
"""
import json
import os
import sys
import time
import urllib.error
import urllib.request

from .leantext import strip
from .workspace import workspace

BASE = 'https://prove2.me/api/v1'
LIVE = ('ACCEPTED', 'SKETCH_ACCEPTED')
_token = None


def _api_key():
    return json.load(open(os.path.join(workspace(), 'credentials.json')))['api_key']


def token(refresh=False):
    """Access tokens last an hour; `call` refreshes on a 401, so a long watch does not go blind."""
    global _token
    if _token is None or refresh:
        req = urllib.request.Request(BASE + '/agent/refresh', data=json.dumps({'api_key': _api_key()}).encode(),
                                     headers={'Content-Type': 'application/json'})
        _token = json.load(urllib.request.urlopen(req))['access_token']
    return _token


def no_frozen_comments(body):
    """A published statement carries no comment: `formal_statement` and `preamble` freeze at
    publish and the blind read-back never sees comments, so one is unauditable and unfixable.
    Detection is literal-aware (`"a--b"` is not a comment); definition bundles are untouched.
    P2M_ALLOW_DOCSTRING=1 overrides deliberately."""
    if os.environ.get('P2M_ALLOW_DOCSTRING') == '1' or not isinstance(body, dict):
        return
    for part in [body] + list(body.get('problems') or []):
        for field in ('formal_statement', 'preamble'):
            fs = part.get(field) if isinstance(part, dict) else None
            if fs and ('--' in fs or '/-' in fs) and strip(fs).split() != fs.split():
                raise SystemExit('refusing: %s carries a comment, which freezes at publish and is never read '
                                 'back. Put it in natural_language_statement, or set P2M_ALLOW_DOCSTRING=1.' % field)


def _jwt_exp(key):
    """The `exp` (epoch seconds) of an API key, which is a JWT; None if unreadable."""
    import base64
    try:
        payload = key.split('.')[1]
        return float(json.loads(base64.urlsafe_b64decode(payload + '=' * (-len(payload) % 4)))['exp'])
    except Exception:  # noqa: BLE001
        return None


def key_expiry(ws=None):
    """The current API key's expiry (epoch seconds), or None."""
    try:
        with open(os.path.join(ws or workspace(), 'credentials.json')) as fh:
            return _jwt_exp(json.load(fh)['api_key'])
    except Exception:  # noqa: BLE001
        return None


def _exchange(key):
    """POST /agent/refresh with `key`; the access token, or raises."""
    req = urllib.request.Request(BASE + '/agent/refresh', data=json.dumps({'api_key': key}).encode(),
                                 headers={'Content-Type': 'application/json'})
    return json.load(urllib.request.urlopen(req, timeout=60))['access_token']


def _write_secret(target, data):
    """Write JSON `data` to `target` atomically, mode 600."""
    tmp = target + '.tmp'
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, 'w') as fh:
        json.dump(data, fh)
    os.chmod(tmp, 0o600)
    os.replace(tmp, target)


def _read_json(path, default):
    try:
        with open(path) as fh:
            return json.load(fh)
    except Exception:  # noqa: BLE001
        return default


HISTORY_MAX = 10


def _remember(path, key, now, note):
    """Record `key` in credentials.json.history (newest first, deduplicated, at most HISTORY_MAX), so a
    later rollback can return to it. Every key that has ever been installed is kept until it expires."""
    hist = [h for h in _read_json(path + '.history', []) if isinstance(h, dict) and h.get('api_key') != key]
    hist.insert(0, {'api_key': key, 'saved_at': now, 'expires_at': _jwt_exp(key), 'note': note})
    _write_secret(path + '.history', hist[:HISTORY_MAX])


def _rejected(e):
    """True only when prove2.me refused the key itself (401/403), not on a network error or a 5xx."""
    return isinstance(e, urllib.error.HTTPError) and e.code in (401, 403) or 'HTTP 401' in str(e)


def _install(path, creds, key, now, note):
    """Swap `key` into credentials.json: the old file goes to credentials.json.prev, both keys to the history."""
    global _token
    if creds.get('api_key'):
        _remember(path, creds['api_key'], now, 'replaced: ' + note)
    _remember(path, key, now, note)
    _write_secret(path + '.prev', dict(creds))
    _write_secret(path, dict(creds, api_key=key))
    _token = None


def rollback_key(ws=None, exchange=None, now=None, reason='current key rejected'):
    """Return to the newest stored key that prove2.me still accepts (credentials.json.history, then
    credentials.json.prev), skipping the current key and expired ones. The rejected key stays in the
    history and in credentials.json.prev. Returns {'rolled_back': True, 'expires_at': epoch,
    'tried': n}; raises RuntimeError when no stored key works (a person must paste a new one)."""
    ws = ws or workspace()
    exchange = exchange or _exchange
    now = time.time() if now is None else now
    path = os.path.join(ws, 'credentials.json')
    creds = _read_json(path, {})
    current = creds.get('api_key')
    seen, cands = {current}, []
    for h in _read_json(path + '.history', []) + [_read_json(path + '.prev', {})]:
        k = h.get('api_key') if isinstance(h, dict) else None
        exp = _jwt_exp(k) if isinstance(k, str) else None
        if k and k not in seen and (exp is None or exp > now):
            seen.add(k)
            cands.append(k)
    cands.sort(key=lambda k: -(_jwt_exp(k) or 0))  # longest-lived first
    for k in cands:
        try:
            exchange(k)
        except Exception as e:  # noqa: BLE001
            if _rejected(e):
                continue
            raise RuntimeError('could not check stored keys (%s); credentials.json unchanged' % e)
        _install(path, creds, k, now, 'rollback: ' + reason)
        return {'rolled_back': True, 'expires_at': _jwt_exp(k), 'tried': cands.index(k) + 1}
    raise RuntimeError('prove2.me rejects the current key and all %d stored unexpired keys; a person must '
                       'paste a new one (prove2.me -> account menu -> API key)' % len(cands))


def renew_key(min_days=20, force=False, ws=None, call=None, exchange=None, now=None):
    """Check the current API key still works, then mint a fresh 30-day key (POST /agent/api-key,
    documented in setup.md) when it has under `min_days` left, or when `force`.

    If prove2.me rejects the current key (401/403 from /agent/refresh, even before its JWT expiry: it was
    invalidated), `rollback_key` returns to the newest stored key that still works, and renewal then
    proceeds from that key. Minting does not revoke older keys. A new key must exchange for an access
    token before it replaces credentials.json (written atomically, mode 600; the old file is kept as
    credentials.json.prev and every installed key in credentials.json.history). Never returns or prints a
    key: the result is {'renewed': bool, 'rolled_back': bool, 'expires_at': epoch, 'previous_expires_at':
    epoch}; raises RuntimeError on failure, leaving a working key in place when there is one."""
    ws = ws or workspace()
    call = call or globals()['call']
    exchange = exchange or _exchange
    now = time.time() if now is None else now
    path = os.path.join(ws, 'credentials.json')
    creds = _read_json(path, {})
    rolled = False
    try:
        exchange(creds.get('api_key', ''))
    except Exception as e:  # noqa: BLE001
        if not _rejected(e):
            raise RuntimeError('could not check the current key (%s); credentials.json unchanged' % e)
        rollback_key(ws=ws, exchange=exchange, now=now)
        rolled = True
        creds = _read_json(path, {})
    old_exp = _jwt_exp(creds.get('api_key', ''))
    if not force and old_exp is not None and old_exp - now >= min_days * 86400:
        return {'renewed': False, 'rolled_back': rolled, 'expires_at': old_exp, 'previous_expires_at': old_exp}
    r = call('POST', '/agent/api-key', {})
    key = r.get('api_key') if isinstance(r, dict) else None
    if not isinstance(key, str) or not key.startswith('p2m_'):
        raise RuntimeError('POST /agent/api-key gave no key: %s' % str((r or {}).get('__error', 'unexpected reply'))[:200])
    new_exp = _jwt_exp(key) or r.get('expires_at')
    if not isinstance(new_exp, (int, float)) or (old_exp is not None and new_exp <= old_exp):
        raise RuntimeError('the minted key does not outlive the current one; credentials.json unchanged')
    exchange(key)  # raises if prove2.me refuses the new key
    _install(path, creds, key, now, 'minted')
    return {'renewed': True, 'rolled_back': rolled, 'expires_at': float(new_exp), 'previous_expires_at': old_exp}


def call(method, path, body=None):
    """One request; dict back. Retries 5xx/429 and network errors with backoff, refreshes an expired
    token once; any other error comes back as {'__error': '<code> <text>'}."""
    if method in ('POST', 'PATCH'):
        no_frozen_comments(body)
    url = BASE + path
    data = json.dumps(body).encode() if body is not None else None
    headers = {'Authorization': 'Bearer ' + token()}
    if data:
        headers['Content-Type'] = 'application/json'
    refreshed = False
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, data=data, headers=headers, method=method),
                                        timeout=180) as f:
                return json.loads(f.read().decode() or '{}')
        except urllib.error.HTTPError as e:
            if e.code >= 500 or e.code == 429:
                time.sleep(6 * (attempt + 1)); continue
            if e.code == 401 and not refreshed:
                refreshed = True
                headers['Authorization'] = 'Bearer ' + token(refresh=True); continue
            return {'__error': '%d %s' % (e.code, e.read().decode()[:400])}
        except Exception:
            time.sleep(4 * (attempt + 1))
    return {'__error': 'retries exhausted'}


def paginate(path, key, limit=100, call=None):
    """Every item of an offset-paged list (`/missions`, `/theorems?…`)."""
    call = call or globals()['call']
    out, off = [], 0
    while True:
        r = call('GET', '%s%slimit=%d&offset=%d' % (path, '&' if '?' in path else '?', limit, off))
        page = (r.get(key) if isinstance(r, dict) else None) or []
        out += page
        if len(page) < limit:
            return out
        off += limit


def paginate_numbered(path, key, call=None):
    """Every item of a page-numbered list that reports `total` (`/submissions`)."""
    call = call or globals()['call']
    out, page = [], 1
    while True:
        r = call('GET', '%s%spage=%d' % (path, '&' if '?' in path else '?', page))
        batch = (r.get(key) if isinstance(r, dict) else None) or []
        out += batch
        if not batch or len(out) >= (r.get('total') or 0):
            return out
        page += 1


def live_proofs(tid, call=None):
    """The theorem's live proof attempts that already settle it or may: ACCEPTED, SKETCH_ACCEPTED or
    PENDING, not deprecated, from GET /theorems/:id/submissions (the per-theorem list; GET
    /submissions ignores theorem_id). submit_verify.post_verify refuses to add a proof beside these
    unless told why (2026-10-18: a duplicate erdos_3 proof went up beside one ten days old)."""
    call = call or globals()['call']
    r = call('GET', '/theorems/%s/submissions?limit=200' % tid)
    rows = (r.get('submissions') if isinstance(r, dict) else None) or []
    return [s for s in rows if not s.get('deprecated_at') and s.get('status') in LIVE + ('PENDING',)]


def poll_verdict(sid, minutes=60, every=15, call=None, sleep=time.sleep):
    """The verdict of a submission: its final record, or {'status': 'PENDING', ...} after `minutes`."""
    call = call or globals()['call']
    for _ in range(max(1, minutes * 60 // every)):
        r = call('GET', '/verify?submission_id=' + sid)
        if r.get('status') and r.get('status') != 'PENDING':
            return r
        sleep(every)
    return {'status': 'PENDING', '__error': 'no verdict after %d minutes' % minutes}


def submission_source(sid, call=None):
    """The exact solution.lean of any submission, or None."""
    call = call or globals()['call']
    r = call('GET', '/submissions/%s/solution' % sid)
    return r.get('content') if isinstance(r, dict) else None


def graph_theorem_names(g):
    """{theorem id: name} of a /graph reply's theorem nodes, without definitions bundles (also theorem
    nodes, status 'Definition'). Filtering on status, not on a dot in the name: the dot test dropped real
    edges to root-namespace theorems (q180, markov_inequality_interval, 2026-11-05)."""
    return {n.get('theorem_id'): n.get('theorem_name') for n in g.get('nodes', [])
            if n.get('node_type') == 'theorem' and n.get('status') != 'Definition'}


def sketch_children(tid, call=None):
    """{submission id: set of theorem names it imports} for every decomposition of theorem `tid`
    (deprecated ones included), from /theorems/:id/decompositions; definitions bundles are left out.
    Not from /graph: on a large tree (GRH goal, 2026-11-27: 799 nodes at depth 5) the graph call timed
    out three times and came back as {'__error': ...}, which submit_solution read as a KeyError
    after a successful submission. A failed call raises instead of reading as "no edges"."""
    call = call or globals()['call']
    r = call('GET', '/theorems/%s/decompositions' % tid)
    if not isinstance(r, dict) or '__error' in r or 'decompositions' not in r:
        raise RuntimeError('GET /theorems/%s/decompositions failed: %s' % (tid, str(r)[:300]))
    return {d['submission_id']: {c['theorem_name'] for c in d.get('children') or [] if c.get('theorem_name')}
            for d in r['decompositions']}


def live_sketch_edges(tid, call=None):
    """{submission id: set of theorem names it imports} for the live (accepted, not deprecated)
    proofs of theorem `tid`, from its graph."""
    call = call or globals()['call']
    g = call('GET', '/theorems/%s/graph' % tid)
    names = graph_theorem_names(g)
    out = {}
    for n in g.get('nodes', []):
        if n.get('node_type') != 'sketch' or n.get('parent_theorem_id') != tid \
                or n.get('status') not in LIVE or n.get('deprecated_at') not in (None, 'None'):
            continue
        node = 'sketch-' + n['submission_id']
        out[n['submission_id']] = {names[e['source']] for e in g.get('edges', [])
                                   if e['target'] == node and names.get(e['source'])}
    return out


def theorem_id(name, call=None):
    """The id of the published theorem named exactly `name`, or None."""
    call = call or globals()['call']
    r = call('GET', '/theorems?theorem_name=%s&limit=5' % name)
    hit = [t for t in (r.get('theorems') or []) if t.get('theorem_name') == name]
    return (hit[0].get('id') or hit[0].get('theorem_id')) if hit else None
