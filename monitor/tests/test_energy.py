import datetime
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import energy as EN  # noqa: E402

TZ = EN.TZ


def at(y, m, d, h, mi=0):
    return datetime.datetime(y, m, d, h, mi, tzinfo=TZ).timestamp()


def fake(published):
    calls = []

    def f(day):
        calls.append(day)
        if day not in published:
            return []
        t0 = int(datetime.datetime.fromisoformat(day).replace(tzinfo=TZ).timestamp())
        return [[t0 + 900 * i, 0.1, 0.021, 0.018, 0.11] for i in range(96)]
    return f, calls


def test_tomorrow_only_after_publication():
    assert EN.wanted_days(at(2026, 12, 8, 12, 0))[-1] == '2026-12-08'
    assert EN.wanted_days(at(2026, 12, 8, 13, 0))[-1] == '2026-12-09'
    assert len(EN.wanted_days(at(2026, 12, 8, 10))) == EN.KEEP_DAYS


def test_fetches_newest_first_and_keeps_days(tmp_path):
    p = str(tmp_path / 'state' / 'prices.json')
    f, calls = fake({'2026-12-08', '2026-12-07', '2026-12-06', '2026-12-05', '2026-12-04', '2026-12-03'})
    EN.update_prices(p, now=at(2026, 12, 8, 13), fetch=f)
    assert calls[:2] == ['2026-12-09', '2026-12-08'] and len(calls) == 2 + EN.BACKFILL_PER_LOOP
    cur = json.load(open(p))
    assert '2026-12-09' not in cur['days'] and len(cur['days']['2026-12-08']) == 96
    calls.clear()
    EN.update_prices(p, now=at(2026, 12, 8, 13, 10), fetch=f)
    assert calls[0] == '2026-12-09' and '2026-12-08' not in calls      # a day once in is never fetched again


def test_error_keeps_data_and_old_days_drop(tmp_path):
    p = str(tmp_path / 'prices.json')
    json.dump({'days': {'2026-10-01': [[1, 0.1, 0, 0, 0]], '2026-12-08': [[2, 0.1, 0, 0, 0]]}}, open(p, 'w'))

    def boom(day):
        raise OSError('network down')
    cur = EN.update_prices(p, now=at(2026, 12, 8, 10), fetch=boom)
    assert cur['error'] == 'network down' and list(cur['days']) == ['2026-12-08']


def test_energy_json_flattens_days(tmp_path):
    p = str(tmp_path / 'state' / 'prices.json')
    f, _ = fake({'2026-12-07', '2026-12-08'})
    EN.update_prices(p, now=at(2026, 12, 8, 10), fetch=f)
    body = json.loads(EN.energy_json(str(tmp_path)))
    rows = body['prices']['rows']
    assert len(rows) == 192 and rows == sorted(rows) and body['usage'] is None and body['prices']['error'] is None
