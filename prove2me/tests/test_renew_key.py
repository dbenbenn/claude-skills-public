"""p2mlib.api.renew_key: mint, check, swap atomically; never touch the key on any failure."""
import base64
import json
import os
import stat

import pytest

from p2mlib import api


def jwt(exp):
    body = base64.urlsafe_b64encode(json.dumps({'exp': exp}).encode()).decode().rstrip('=')
    return 'p2m_hdr.%s.sig' % body


DAY = 86400.0
NOW = 1_800_000_000.0


@pytest.fixture
def ws(tmp_path):
    p = tmp_path / 'credentials.json'
    p.write_text(json.dumps({'api_key': jwt(NOW + 5 * DAY)}))
    os.chmod(p, 0o600)
    return tmp_path


def creds(ws, name='credentials.json'):
    return json.loads((ws / name).read_text())


CUR = jwt(NOW + 5 * DAY)


def test_not_due_does_nothing(ws):
    def boom(*a):
        raise AssertionError('must not mint')
    checked = []
    r = api.renew_key(min_days=3, ws=str(ws), call=boom, exchange=checked.append, now=NOW)
    assert checked == [CUR]  # the current key is checked every run
    assert r['renewed'] is False and r['rolled_back'] is False
    assert not (ws / 'credentials.json.prev').exists()


def test_renews_and_keeps_previous(ws):
    new, seen = jwt(NOW + 30 * DAY), []
    r = api.renew_key(min_days=20, ws=str(ws), now=NOW,
                      call=lambda m, p, b: seen.append((m, p)) or {'api_key': new},
                      exchange=lambda k: seen.append(('X', k)) or 'tok')
    assert seen == [('X', CUR), ('POST', '/agent/api-key'), ('X', new)]
    assert r == {'renewed': True, 'rolled_back': False, 'expires_at': NOW + 30 * DAY,
                 'previous_expires_at': NOW + 5 * DAY}
    assert [h['api_key'] for h in creds(ws, 'credentials.json.history')] == [new, CUR]
    assert creds(ws)['api_key'] == new
    assert creds(ws, 'credentials.json.prev')['api_key'] == jwt(NOW + 5 * DAY)
    for n in ('credentials.json', 'credentials.json.prev', 'credentials.json.history'):
        assert stat.S_IMODE(os.stat(ws / n).st_mode) == 0o600
    assert 'api_key' not in json.dumps(r)


@pytest.mark.parametrize('reply,exchange_ok', [
    ({'__error': '401 Unauthorized'}, True),          # mint refused
    ({'api_key': 'not-a-key'}, True),                 # odd reply
    ({'api_key': jwt(NOW + 1 * DAY)}, True),          # shorter-lived than the current key
    ({'api_key': jwt(NOW + 30 * DAY)}, False),        # new key does not exchange
])
def test_failure_leaves_key(ws, reply, exchange_ok):
    before = (ws / 'credentials.json').read_text()

    def exchange(k):
        if not exchange_ok and k != CUR:
            raise RuntimeError('HTTP 401')
    with pytest.raises(RuntimeError):
        api.renew_key(min_days=20, ws=str(ws), now=NOW, call=lambda *a: reply, exchange=exchange)
    assert (ws / 'credentials.json').read_text() == before
    assert not (ws / 'credentials.json.prev').exists()


def test_network_error_on_check_changes_nothing(ws):
    before = (ws / 'credentials.json').read_text()

    def exchange(k):
        raise OSError('network unreachable')
    with pytest.raises(RuntimeError, match='could not check'):
        api.renew_key(ws=str(ws), now=NOW, call=lambda *a: {}, exchange=exchange)
    assert (ws / 'credentials.json').read_text() == before


def setup_history(ws, keys):
    (ws / 'credentials.json.history').write_text(json.dumps([{'api_key': k} for k in keys]))


def test_rejected_key_rolls_back_to_newest_working(ws):
    good, dead, expired = jwt(NOW + 3 * DAY), jwt(NOW + 9 * DAY), jwt(NOW - DAY)
    setup_history(ws, [dead, CUR, good, expired])
    tried = []

    def exchange(k):
        tried.append(k)
        if k != good:
            raise RuntimeError('HTTP 401')
    r = api.renew_key(min_days=1, ws=str(ws), now=NOW, call=lambda *a: 1 / 0, exchange=exchange)
    assert tried == [CUR, dead, good]  # current, then longest-lived first; expired never tried
    assert r['rolled_back'] and not r['renewed'] and r['expires_at'] == NOW + 3 * DAY
    assert creds(ws)['api_key'] == good
    assert creds(ws, 'credentials.json.prev')['api_key'] == CUR  # the rejected key is kept, not lost


def test_rollback_then_renews_when_due(ws):
    good, new = jwt(NOW + 3 * DAY), jwt(NOW + 30 * DAY)
    setup_history(ws, [good])

    def exchange(k):
        if k == CUR:
            raise RuntimeError('HTTP 401')
    r = api.renew_key(min_days=20, ws=str(ws), now=NOW, call=lambda *a: {'api_key': new}, exchange=exchange)
    assert r['rolled_back'] and r['renewed'] and creds(ws)['api_key'] == new


def test_no_working_key_raises_and_keeps_current(ws):
    setup_history(ws, [jwt(NOW + 3 * DAY)])
    before = (ws / 'credentials.json').read_text()

    def exchange(k):
        raise RuntimeError('HTTP 401')
    with pytest.raises(RuntimeError, match='paste a new one'):
        api.renew_key(ws=str(ws), now=NOW, call=lambda *a: 1 / 0, exchange=exchange)
    assert (ws / 'credentials.json').read_text() == before


def test_manual_rollback_undoes_a_renewal(ws):
    new = jwt(NOW + 30 * DAY)
    api.renew_key(min_days=20, ws=str(ws), now=NOW, call=lambda *a: {'api_key': new}, exchange=lambda k: 't')
    r = api.rollback_key(ws=str(ws), now=NOW, exchange=lambda k: 't', reason='by hand')
    assert r['rolled_back'] and creds(ws)['api_key'] == CUR
