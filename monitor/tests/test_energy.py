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


def test_backfill_fills_a_gap_once(tmp_path):
    p = str(tmp_path / 'state' / 'usage.json')
    E = 'sensor.solar_envoy_1_battery'
    live = lambda: {E: (50.0, 'Battery', '%')}
    t0 = 1_800_000_000
    EN.update_usage(p, now=t0, fetch=live, fetch_hist=lambda *a: {})
    calls = []
    def hist(a, b, ids):
        calls.append((a, b))
        # in force at the start, then a change every 4 min (HA alive and recording)
        return {E: [(a - 30, 50.0)] + [(a + 600 + 240 * i, 40.0) for i in range(14)]}
    cur = EN.update_usage(p, now=t0 + 3600, fetch=live, fetch_hist=hist)   # an hour without readings
    assert calls == [(t0, t0 + 3600)]
    ts = [r[0] for r in cur['rows']]
    vals = {r[0]: r[1][E] for r in cur['rows']}
    assert ts == sorted(ts) and t0 + 540 not in vals        # nothing recorded in the 5 min before: left empty
    assert vals[t0 + 600] == 40.0 and vals[t0 + 3540] == 40.0 and len(ts) == 2 + 50
    cur = EN.update_usage(p, now=t0 + 3660, fetch=live, fetch_hist=hist)   # filled gaps are not asked again
    assert len(calls) == 1 and cur['backfilled'][-1] == [t0, t0 + 3600, 50]


def test_backfill_failure_waits_and_refusal_is_final(tmp_path):
    p = str(tmp_path / 'state' / 'usage.json')
    E = 'sensor.solar_envoy_1_battery'
    live = lambda: {E: (50.0, 'Battery', '%')}
    t0 = 1_800_000_000
    EN.update_usage(p, now=t0, fetch=live)
    def down(*a):
        raise OSError('Connection refused')
    cur = EN.update_usage(p, now=t0 + 3600, fetch=live, fetch_hist=down)
    assert 'Connection refused' in cur['backfill_error'] and cur['backfill_retry'] == t0 + 3600 + EN.GAP_RETRY
    calls = []
    cur = EN.update_usage(p, now=t0 + 3660, fetch=live, fetch_hist=lambda *a: calls.append(1) or {})
    assert calls == []                                       # still waiting out the retry delay
    def refused(*a):
        raise OSError('HTTP Error 401: Unauthorized')
    cur = EN.update_usage(p, now=t0 + 3600 + EN.GAP_RETRY + 60, fetch=live, fetch_hist=refused)
    assert [t0, t0 + 3600] in cur['gaps_done']


def test_backfill_leaves_an_ha_outage_empty(tmp_path):
    # HA down too: its history only repeats the state from before the gap, which must not be copied forward
    p = str(tmp_path / 'state' / 'usage.json')
    E = 'sensor.solar_envoy_1_battery'
    live = lambda: {E: (50.0, 'Battery', '%')}
    t0 = 1_800_000_000
    EN.update_usage(p, now=t0, fetch=live)
    cur = EN.update_usage(p, now=t0 + 3600, fetch=live, fetch_hist=lambda a, b, ids: {E: [(a - 30, 5.0)]})
    assert len(cur['rows']) == 2 and cur['backfilled'][-1] == [t0, t0 + 3600, 0] and [t0, t0 + 3600] in cur['gaps_done']


def test_fetch_states_keeps_ha_box_health(tmp_path, monkeypatch):
    import io
    states = [
        {'entity_id': 'sensor.system_monitor_io_pressure_full_10s_average', 'state': '0.07', 'attributes': {'unit_of_measurement': '%'}},
        {'entity_id': 'sensor.system_monitor_load_1_min', 'state': '0.31', 'attributes': {}},
        {'entity_id': 'sensor.system_monitor_uptime', 'state': '2026-12-12T08:43:05+00:00', 'attributes': {'device_class': 'uptime'}},
        {'entity_id': 'sensor.system_monitor_disk_free_config', 'state': '844', 'attributes': {'unit_of_measurement': 'GiB'}},
        {'entity_id': 'sensor.system_monitor_swap_usage', 'state': 'unavailable', 'attributes': {'unit_of_measurement': '%'}},
    ]
    tok = tmp_path / 'token'; tok.write_text('x')
    monkeypatch.setattr(EN.urllib.request, 'urlopen', lambda req, timeout: io.BytesIO(json.dumps(states).encode()))
    out = EN.fetch_states(url='http://ha', token_file=str(tok))
    assert out['sensor.system_monitor_io_pressure_full_10s_average'][0] == 0.07
    assert out['sensor.system_monitor_load_1_min'][0] == 0.31
    assert out['sensor.system_monitor_uptime'][0] == 1797064985.0 and out['sensor.system_monitor_uptime'][2] == 'epoch'
    assert 'sensor.system_monitor_disk_free_config' not in out and 'sensor.system_monitor_swap_usage' not in out


def test_fetch_states_keeps_p1_meter(tmp_path, monkeypatch):
    import io
    P = 'sensor.entryway_slimmelezer_mini_'
    states = [{'entity_id': P + 'power_consumed', 'state': '519.0', 'attributes': {'unit_of_measurement': 'W'}},
              {'entity_id': P + 'power_produced', 'state': '0.0', 'attributes': {'unit_of_measurement': 'W'}},
              {'entity_id': P + 'energy_consumed_tariff_2', 'state': '34367.99609375', 'attributes': {'unit_of_measurement': 'kWh'}},
              {'entity_id': P + 'energy_produced_luxembourg', 'state': 'unknown', 'attributes': {'unit_of_measurement': 'kWh'}},
              {'entity_id': P + 'power_consumed_phase_1', 'state': '519.0', 'attributes': {'unit_of_measurement': 'W'}},
              {'entity_id': P + 'voltage_phase_1', 'state': '236', 'attributes': {'unit_of_measurement': 'V'}}]
    tok = tmp_path / 'token'; tok.write_text('x')
    monkeypatch.setattr(EN.urllib.request, 'urlopen', lambda req, timeout: io.BytesIO(json.dumps(states).encode()))
    out = EN.fetch_states(url='http://ha', token_file=str(tok))
    assert sorted(out) == [P + 'energy_consumed_tariff_2', P + 'power_consumed', P + 'power_produced']
    p = tmp_path / 'usage.json'
    cur = EN.update_usage(str(p), now=1797064985, fetch=lambda: out, fetch_hist=lambda *a: {})
    assert cur['rows'][-1][1][P + 'energy_consumed_tariff_2'] == 34367.996     # registers keep Wh


def test_ha_health_seeds_from_file_and_flags_down(tmp_path):
    import energy as EN
    (tmp_path / 'state').mkdir()
    (tmp_path / 'state' / 'usage.json').write_text(json.dumps({'rows': [[1000, {}], [2000, {}]]}))
    EN.HA_HEALTH.update(ok_t=None, error=None, seeded=False)
    h = EN.ha_health(str(tmp_path), now=2300)
    assert h['ok_t'] == 2000 and h['down_since'] is None
    h = EN.ha_health(str(tmp_path), now=2000 + EN.HA_DOWN_AFTER + 1)
    assert h['down_since'] == 2000


def test_update_usage_records_health(tmp_path):
    import energy as EN
    EN.HA_HEALTH.update(ok_t=None, error=None, seeded=True)
    p = str(tmp_path / 'usage.json')
    EN.update_usage(p, now=5000, fetch=lambda: {}, fetch_hist=lambda *a: {})
    assert EN.HA_HEALTH['ok_t'] == 5000 and EN.HA_HEALTH['error'] is None
    def boom():
        raise OSError('timed out')
    EN.update_usage(p, now=5060, fetch=boom, fetch_hist=lambda *a: {})
    assert EN.HA_HEALTH['ok_t'] == 5000 and 'timed out' in EN.HA_HEALTH['error']
    assert EN.ha_health(str(tmp_path), now=5000 + 700)['down_since'] == 5000


def test_mass_unavailable_lights_flagged_after_delay(tmp_path, monkeypatch):
    import energy as EN
    EN.HA_HEALTH.update(ok_t=None, error=None, seeded=True, lights_since=None)
    states = [{'entity_id': 'light.l%d' % i, 'state': 'unavailable' if i < 12 else 'on',
               'attributes': {'friendly_name': 'L%d' % i}} for i in range(20)]

    class R:
        def __enter__(self): return self
        def __exit__(self, *a): return False
        def read(self, *a): return json.dumps(states).encode()
    monkeypatch.setattr(EN.urllib.request, 'urlopen', lambda *a, **k: R())
    tok = tmp_path / 'tok'; tok.write_text('x')
    p = str(tmp_path / 'usage.json')
    fetch = lambda: EN.fetch_states('http://ha', str(tok))
    EN.update_usage(p, now=1000, fetch=fetch, fetch_hist=lambda *a: {})
    assert EN.ha_health(str(tmp_path), now=1100)['lights_down_since'] is None      # not yet 5 min
    EN.update_usage(p, now=1300, fetch=fetch, fetch_hist=lambda *a: {})
    h = EN.ha_health(str(tmp_path), now=1300)
    assert h['lights_down_since'] == 1000 and h['lights']['unavailable'] == 12 and h['lights']['total'] == 20
    for s in states[:10]:
        s['state'] = 'off'                                                          # back: 2 left, under threshold
    EN.update_usage(p, now=1360, fetch=fetch, fetch_hist=lambda *a: {})
    assert EN.ha_health(str(tmp_path), now=1360)['lights_down_since'] is None


def test_ha_push_start_clear_and_no_repeat(tmp_path):
    import energy as EN
    (tmp_path / 'state').mkdir()
    got = []
    send = lambda *a: got.append(a)
    h = str(tmp_path)
    lights = {'unavailable': 49, 'total': 54, 'names': ['Kitchen']}
    assert EN.ha_push(h, {'ok_t': 1, 'down_since': None, 'lights_down_since': None}, send) == []
    assert EN.ha_push(h, {'ok_t': 1, 'down_since': None, 'lights_down_since': 1797106680, 'lights': lights}, send) == ['Lights unavailable']
    assert '49 of 54' in got[-1][1] and got[-1][2] == 'high'
    assert EN.ha_push(h, {'ok_t': 1, 'down_since': None, 'lights_down_since': 1797106680, 'lights': lights}, send) == []
    # HA goes silent: one "not answering", and the lights alert neither clears nor repeats
    assert EN.ha_push(h, {'ok_t': 1, 'down_since': 1797110000, 'lights_down_since': None}, send) == ['Home Assistant not answering']
    assert EN.ha_push(h, {'ok_t': 2, 'down_since': None, 'lights_down_since': None}, send) == ['Home Assistant answering again', 'Lights back']
    assert EN.ha_push(h, {'ok_t': 2, 'down_since': None, 'lights_down_since': None}, send) == []


def test_ntfy_send_without_topic_is_silent(tmp_path):
    import energy as EN
    assert EN.ntfy_send('t', 'b', topic_file=str(tmp_path / 'none')) is False


def test_alert_push_opt_in_once_retry_and_reraise(tmp_path):
    import energy as EN
    (tmp_path / 'state').mkdir()
    h, got = str(tmp_path), []
    send = lambda *a, **k: got.append((a, k))
    sec = lambda *al, push=True: [{'id': 'q1', 'title': 'Secret', 'push': push, 'alerts': list(al)}]
    def boom(*a, **k):
        raise OSError('no net')
    assert EN.alert_push(h, sec('round 9 over', push=False), send) == []
    assert EN.alert_push(h, sec('round 9 over'), boom) == []                 # failed: not recorded
    assert EN.alert_push(h, sec('round 9 over'), lambda *a, **k: False) == []  # no topic: not recorded either
    assert EN.alert_push(h, sec('round 9 over', 'round 9 over'), send) == ['q1']
    assert len(got) == 1 and 'round 9' not in str(got) and 'Secret' not in str(got)
    assert got[0][1] == {'click': '/#sec-q1'}
    assert EN.alert_push(h, sec('round 9 over'), send) == []                 # no repeat
    assert EN.alert_push(h, sec(), send) == []
    assert EN.alert_push(h, sec('round 9 over'), send) == ['q1']             # cleared, raised again
