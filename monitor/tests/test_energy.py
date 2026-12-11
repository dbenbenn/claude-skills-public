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


def test_usage_keeps_solar_power_and_errors(tmp_path):
    p = str(tmp_path / 'state' / 'usage.json')
    t0 = at(2026, 12, 8, 12)
    EN.update_usage(p, now=t0, fetch=lambda: {'sensor.solar_envoy_current_power_production': (1500.0, 'Production', 'W')})

    def down():
        raise OSError('unreachable')
    cur = EN.update_usage(p, now=t0 + 60, fetch=down)
    assert cur['error'] == 'unreachable' and len(cur['rows']) == 1
    cur = EN.update_usage(p, now=t0 + 8 * 86400, fetch=lambda: {})
    assert len(cur['rows']) == 1 and cur['entities']['sensor.solar_envoy_current_power_production']['unit'] == 'W'


def test_fetch_states_filters_and_converts(tmp_path, monkeypatch):
    tok = tmp_path / 'token'
    tok.write_text('abc\n')
    states = [{'entity_id': 'sensor.solar_envoy_current_power_production', 'state': '1.5', 'attributes': {'unit_of_measurement': 'kW', 'friendly_name': 'P'}},
              {'entity_id': 'sensor.solar_encharge_1_battery', 'state': '64', 'attributes': {'unit_of_measurement': '%'}},
              {'entity_id': 'sensor.solar_envoy_available_battery_energy', 'state': '1000', 'attributes': {'unit_of_measurement': 'Wh'}},
              {'entity_id': 'sensor.solar_envoy_lifetime', 'state': '9', 'attributes': {'unit_of_measurement': 'MWh'}},
              {'entity_id': 'sensor.solar_x', 'state': 'unavailable', 'attributes': {'unit_of_measurement': 'W'}},
              {'entity_id': 'light.kitchen', 'state': 'on', 'attributes': {}}]
    seen = {}

    class R:
        def __enter__(self): return self
        def __exit__(self, *a): pass
        def read(self, *a): return json.dumps(states).encode()

    def fake_open(req, timeout):
        seen['auth'] = req.get_header('Authorization')
        return R()
    monkeypatch.setattr(EN.urllib.request, 'urlopen', fake_open)
    got = EN.fetch_states('http://ha', str(tok))
    assert seen['auth'] == 'Bearer abc'
    assert got == {'sensor.solar_envoy_current_power_production': (1500.0, 'P', 'W'),
                   'sensor.solar_encharge_1_battery': (64.0, 'sensor.solar_encharge_1_battery', '%'),
                   'sensor.solar_envoy_available_battery_energy': (1.0, 'sensor.solar_envoy_available_battery_energy', 'kWh')}
    tok.write_text('')
    import pytest
    with pytest.raises(RuntimeError):
        EN.fetch_states('http://ha', str(tok))


def test_battery_json(tmp_path):
    import json
    assert json.loads(EN.battery_json(str(tmp_path / 'missing')))['error']
    (tmp_path / 'plan.json').write_text('{"created": "2026-12-11T15:05:00+01:00", "actions": []}')
    (tmp_path / 'tick.json').write_text('{"live": false, "ok": true, "checked": 1, "why": "no action now"}')
    (tmp_path / 'log.txt').write_text('2026-12-11 15:05:12 new plan (battery 50% from --soc):\n'
                                      '  Sat 05:30-06:00  charge from grid to 45%\n'
                                      '2026-12-11 15:15:30 DRY RUN: would set reserve 10% -> 45% (charge 05:30-06:00)\n')
    d = json.loads(EN.battery_json(str(tmp_path)))
    assert d['error'] is None and d['plan']['actions'] == [] and d['tick']['live'] is False
    assert [e['text'][:7] for e in d['log']] == ['new pla', 'DRY RUN'] and d['log'][0]['more'] == ['  Sat 05:30-06:00  charge from grid to 45%']
    assert d['log'][1]['t'] - d['log'][0]['t'] == 618
