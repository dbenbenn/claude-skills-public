"""Electricity for the monitoring page (2026-12-08, dbenbenn: "the quarter-hour electricity price" and "our
electricity usage", after the household got Enphase solar and batteries).

Prices: the Dutch day-ahead market (EPEX NL), 15-minute resolution since the market moved to quarter hours
(2025-10-01). Source: Frank Energie's public GraphQL endpoint (no key; one supplier's view of the market, but
`marketPrice` is the bare EPEX price, checked 2026-12-08 against EnergyZero's API to the cent). Each quarter also
carries the government parts of a consumer price: 21% VAT on the market price (`marketPriceTax`) and the energy
tax incl. VAT (`energyTaxPrice`); Frank's own markup (`sourcingMarkupPrice`) is stored but not charted, since it
is one supplier's. A day's prices never change once published (about 12:45 CET the day before), so each day is
fetched until it is there and then kept: state/prices.json {'days': {'YYYY-MM-DD': [[t, market, vat, markup,
tax], ...]}, 't', 'error', 'error_t'}, 40 days.

Usage: read from Home Assistant's REST API (the household's HA polls the Enphase gateway every minute), as a
non-admin read-only user whose long-lived token is in ~/.config/home-assistant/token (0600, never in a repo).
`usage_loop` GETs /api/states once a minute (only ever GET: a non-admin token can still call services) and keeps
every `sensor.solar_*` and `sensor.house_*` in W, kW (as W), %, kWh or Wh (as kWh), except the per-panel inverters, and
the smart meter's P1 power and registers (HA_P1_RE), as
state/usage.json {'t', 'error', 'entities': {id: {name, unit}}, 'rows': [[t, {id: value}]]}, 7 days. Which entity
is solar, battery or house load is decided on the page (energy.js), once the entity list is known.
"""
import bisect
import datetime
import json
import os
import re
import time
import urllib.request
import zoneinfo

TZ = zoneinfo.ZoneInfo('Europe/Amsterdam')
FRANK = 'https://graphql.frankenergie.nl'
KEEP_DAYS = 40
EVERY = 600                     # a loop every 10 min; it fetches only days it does not have
PUBLISHED_AFTER = (12, 45)      # local time from which tomorrow's prices are worth asking for
BACKFILL_PER_LOOP = 4           # history is filled a few days a loop, so a fresh start is gentle on the API

QUERY = ('query($d: String!) { marketPrices(date: $d, resolution: PT15M) { electricityPrices '
         '{ from marketPrice marketPriceTax sourcingMarkupPrice energyTaxPrice } } }')


def fetch_day(day):
    """[[t, market, vat, markup, tax], ...] for the local date `day` (EUR/kWh), [] while not yet published."""
    req = urllib.request.Request(FRANK, data=json.dumps({'query': QUERY, 'variables': {'d': day}}).encode(),
                                 headers={'Content-Type': 'application/json', 'User-Agent': 'home-monitor/1.0'})
    with urllib.request.urlopen(req, timeout=30) as r:
        d = json.load(r)
    if d.get('errors'):
        msg = d['errors'][0].get('message', '')
        if 'No marketprices found' in msg:
            return []
        raise RuntimeError(msg[:200])
    rows = []
    for e in d['data']['marketPrices']['electricityPrices']:
        t = int(datetime.datetime.fromisoformat(e['from'].replace('Z', '+00:00')).timestamp())
        rows.append([t, e['marketPrice'], e['marketPriceTax'], e['sourcingMarkupPrice'], e['energyTaxPrice']])
    rows.sort()
    return rows


def wanted_days(now):
    """The local dates to have: the last KEEP_DAYS days, today, and tomorrow once it may be published."""
    loc = datetime.datetime.fromtimestamp(now, TZ)
    today = loc.date()
    days = [today - datetime.timedelta(days=i) for i in range(KEEP_DAYS - 1, -1, -1)]
    if (loc.hour, loc.minute) >= PUBLISHED_AFTER:
        days.append(today + datetime.timedelta(days=1))
    return [d.isoformat() for d in days]


def update_prices(path, now=None, fetch=fetch_day):
    """One pass: fetch today and tomorrow when missing, then up to BACKFILL_PER_LOOP missing older days."""
    now = now or time.time()
    cur = _load(path)
    days = cur.setdefault('days', {})
    want = wanted_days(now)
    missing = [d for d in reversed(want) if not days.get(d)]     # newest first: tomorrow, today, then history
    todo = missing[:2 + BACKFILL_PER_LOOP]
    try:
        for d in todo:
            rows = fetch(d)
            if rows:
                days[d] = rows
        cur.update(error=None, error_t=None)
    except Exception as e:                     # network, a changed reply: keep what we have
        cur.update(error=str(e)[:300], error_t=int(now))
    for d in list(days):
        if d < want[0]:
            del days[d]
    cur['t'] = int(now)
    _save(path, cur)
    return cur


def price_loop(home):
    p = os.path.join(home, 'state', 'prices.json')
    while True:
        try:
            update_prices(p)
        except Exception as e:                 # noqa: BLE001 (a bad state file must not end the thread)
            print('price update failed: %r' % e, flush=True)
        time.sleep(EVERY)


# the LAN address on port 80, by its local name (homeassistant.home.arpa, on the house's AdGuard DNS since
# 2026-12-08): the bosgame-monitor user is 'local access only' by Carey's design, so HA refuses its token over
# Tailscale (401); carey-claude 2026-12-08
HA_URL = os.environ.get('HA_URL', 'http://homeassistant.home.arpa')
HA_TOKEN = os.path.expanduser('~/.config/home-assistant/token')
HA_PREFIXES = ('sensor.solar_', 'sensor.house_')
HA_SKIP = ('sensor.solar_inverter_',)     # 11 per-panel sensors: not charted yet
# the Envoy's own daily and weekly counters are broken (today = lifetime; carey-claude hid them 2026-12-08)
HA_SKIP_RE = re.compile(r'_energy_(production|consumption)_(today|last_seven_days)$')
HA_UNITS = {'W': (1.0, 'W'), 'kW': (1000.0, 'W'), '%': (1.0, '%'), 'kWh': (1.0, 'kWh'), 'Wh': (0.001, 'kWh')}
# The HA box's own health, from HA's System Monitor integration (2026-12-12, carey-claude's ask after the 01:50 freeze:
# HA's history lives on the suspect NVMe, so keep a copy off-box). Rising I/O pressure before a gap points to the disk,
# memory pressure to memory. Uptime is stored as the boot time (epoch, unit 'epoch').
HA_SYS = ('io_pressure_full_10s_average', 'io_pressure_some_10s_average', 'io_pressure_some_60s_average',
          'memory_pressure_full_10s_average', 'memory_pressure_some_10s_average', 'swap_usage', 'memory_usage',
          'load_1_min', 'processor_temperature', 'uptime')
HA_SYS_IDS = {'sensor.system_monitor_' + k for k in HA_SYS}
# The smart meter's P1 port, read by a Zuidwijk SlimmeLezer Mini (ESPHome; working in HA since 2026-12-17). Unlike the
# Envoy's net CT, which misses the batteries' grid charging and selling, this is the grid connection itself: power
# consumed/produced (W, the meter's own +P/-P) and the four import/export registers (kWh, tariff 1 = low, 2 = normal).
# Matched by pattern since HA builds the id from the device's area and name. Registers keep 3 decimals (1 Wh): a
# minute's change is only a few Wh.
HA_P1_RE = re.compile(r'^sensor\.\w*slimmelezer\w*_(power_(consumed|produced)|energy_(consumed|produced)_tariff_[12])$')
USAGE_EVERY = 60
USAGE_KEEP = 7 * 86400


def fetch_states(url=HA_URL, token_file=HA_TOKEN):
    """{entity_id: (value in W or %, friendly name, unit)} for the solar sensors HA has now."""
    with open(token_file) as f:
        tok = f.read().strip()
    if not tok:
        raise RuntimeError('no Home Assistant token yet (~/.config/home-assistant/token is empty)')
    req = urllib.request.Request(url.rstrip('/') + '/api/states',
                                 headers={'Authorization': 'Bearer ' + tok, 'User-Agent': 'home-monitor/1.0'})
    with urllib.request.urlopen(req, timeout=20) as r:
        states = json.load(r)
    out = {}
    lights = [e for e in states if e.get('entity_id', '').startswith('light.')]
    LIGHTS.update(total=len(lights), unavailable=sorted(
        (e.get('attributes') or {}).get('friendly_name') or e['entity_id'] for e in lights if e.get('state') == 'unavailable'))
    for e in states:
        eid, a = e.get('entity_id', ''), e.get('attributes') or {}
        unit = a.get('unit_of_measurement')
        if eid in HA_SYS_IDS:
            try:
                if eid.endswith('_uptime'):
                    v, u = datetime.datetime.fromisoformat(e['state']).timestamp(), 'epoch'
                else:
                    v, u = float(e['state']), unit or ''
            except (TypeError, ValueError):
                continue
            out[eid] = (v, a.get('friendly_name') or eid, u)
            continue
        if not (HA_P1_RE.match(eid) or eid.startswith(HA_PREFIXES)) or eid.startswith(HA_SKIP) or HA_SKIP_RE.search(eid) or unit not in HA_UNITS:
            continue
        k, u = HA_UNITS[unit]
        try:
            v = float(e['state']) * k
        except (TypeError, ValueError):            # 'unavailable', 'unknown'
            continue
        out[eid] = (v, a.get('friendly_name') or eid, u)
    return out


GAP_MIN = 300                   # a stretch this long without a reading is a gap to backfill
RECORDED_WITHIN = 300         # see backfill
GAP_RETRY = 600                 # after a failed backfill request, wait this long before the next


def fetch_history(t0, t1, ids, url=HA_URL, token_file=HA_TOKEN):
    """{entity_id: [(epoch, value in W, % or kWh)]} from HA's recorder for [t0, t1], the state in force at t0
    first. Units come from each entity's first state (minimal_response keeps attributes on it) and are converted
    as fetch_states does; an entity without a known unit is left out."""
    import urllib.parse
    with open(token_file) as f:
        tok = f.read().strip()
    iso = lambda t: datetime.datetime.fromtimestamp(t, datetime.timezone.utc).isoformat()
    q = urllib.parse.urlencode({'end_time': iso(t1), 'filter_entity_id': ','.join(ids), 'minimal_response': ''})
    req = urllib.request.Request(url.rstrip('/') + '/api/history/period/' + urllib.parse.quote(iso(t0)) + '?' + q,
                                 headers={'Authorization': 'Bearer ' + tok, 'User-Agent': 'home-monitor/1.0'})
    with urllib.request.urlopen(req, timeout=60) as r:
        hist = json.load(r)
    out = {}
    for lst in hist:
        if not lst:
            continue
        eid, unit = lst[0].get('entity_id'), (lst[0].get('attributes') or {}).get('unit_of_measurement')
        if eid not in ids or unit not in HA_UNITS:
            continue
        k = HA_UNITS[unit][0]
        pts = []
        for st in lst:
            try:
                v = float(st['state']) * k
            except (KeyError, TypeError, ValueError):
                continue
            pts.append((datetime.datetime.fromisoformat(st.get('last_changed') or st['last_updated']).timestamp(), v))
        out[eid] = pts
    return out


def digits(eid):
    """Decimals kept for a reading: 3 for the meter's kWh registers, 2 for the HA box's health, else 1."""
    return 3 if HA_P1_RE.match(eid) and '_energy_' in eid else 2 if eid in HA_SYS_IDS else 1


def find_gaps(rows, now):
    """[(t0, t1)]: stretches over GAP_MIN between consecutive readings, within the kept window."""
    return [(a[0], b[0]) for a, b in zip(rows, rows[1:]) if b[0] - a[0] > GAP_MIN and a[0] >= now - USAGE_KEEP]


def backfill(cur, now, fetch_hist=fetch_history):
    """Fill the oldest gap not yet tried with minute rows rebuilt from HA's history (the value in force at each
    minute), one gap per call. A gap HA has no data for either is remembered in 'gaps_done' and not asked again.
    2026-12-12, dbenbenn: after HA was down 01:54-09:44 the gap should fill itself (the 12-09 one was filled by hand)."""
    done = cur.get('gaps_done', [])
    # a gap inside one already tried (what a partial fill leaves) is not asked again
    gaps = [g for g in find_gaps(cur['rows'], now) if not any(d0 <= g[0] and g[1] <= d1 for d0, d1 in done)]
    if not gaps or now < cur.get('backfill_retry', 0):
        return 0
    t0, t1 = gaps[0]
    try:
        hist = fetch_hist(t0, t1, list(cur.get('entities', {})))
    except Exception as e:                     # noqa: BLE001
        cur['backfill_error'] = f'{datetime.datetime.fromtimestamp(t0, TZ):%d %H:%M}: {str(e)[:200]}'
        cur['backfill_retry'] = now + GAP_RETRY
        if re.search(r'HTTP Error 40[0-4]', str(e)):
            cur.setdefault('gaps_done', []).append([t0, t1])     # refused or bad request: do not retry it
        return 0
    # HA records a state only when it changes, and when HA itself was down its history just repeats the last value
    # from before (2026-12-12: 340 W and 5% flat through 01:54-09:44 while the battery really charged to 40%). So a
    # minute is filled only if HA recorded something, for any entity, in the RECORDED_WITHIN seconds before it.
    seen = sorted(ts for pts in hist.values() for ts, _ in pts if t0 < ts < t1)
    new = []
    for t in range(t0 + 60, t1 - 30, 60):
        k = bisect.bisect_right(seen, t)
        if not k or t - seen[k - 1] > RECORDED_WITHIN:
            continue
        r = {}
        for eid, pts in hist.items():
            v = None
            for ts, x in pts:                  # points are in time order; the last one at or before t
                if ts > t:
                    break
                v = x
            if v is not None:
                r[eid] = round(v, digits(eid))
        if r:
            new.append([t, r])
    cur['rows'] = sorted(cur['rows'] + new, key=lambda r: r[0])
    cur.setdefault('gaps_done', []).append([t0, t1])
    cur['gaps_done'] = [g for g in cur['gaps_done'] if g[1] >= now - USAGE_KEEP]
    cur['backfill_error'] = None
    cur.setdefault('backfilled', []).append([t0, t1, len(new)])
    cur['backfilled'] = cur['backfilled'][-20:]
    return len(new)


def update_usage(path, now=None, fetch=fetch_states, fetch_hist=fetch_history):
    now = int(now or time.time())
    cur = _load(path)
    rows, ents = cur.setdefault('rows', []), cur.setdefault('entities', {})
    try:
        got = fetch()
        for eid, (v, name, unit) in got.items():
            ents[eid] = {'name': name, 'unit': unit}
        rows.append([now, {eid: round(v, digits(eid)) for eid, (v, _, _) in got.items()}])
        cur.update(error=None)
        HA_HEALTH.update(ok_t=now, error=None)
        note_lights(now)
        ok = True
    except Exception as e:                     # no token, HA unreachable, a changed reply: keep what we have
        cur['error'] = str(e)[:300]
        HA_HEALTH['error'] = cur['error']
        ok = False
    cur['rows'] = [r for r in rows if r[0] >= now - USAGE_KEEP]
    if ok:                                     # HA answers again: fill the gap its absence left, from its own history
        try:
            backfill(cur, now, fetch_hist)
        except Exception as e:                 # noqa: BLE001
            cur['backfill_error'] = str(e)[:300]
    cur['t'] = now
    _save(path, cur)
    return cur


# when HA last answered a poll, for the monitor's "Home Assistant not answering" Needs-you row (2026-12-12, dbenbenn).
# Kept in memory by update_usage; ha_health seeds it once from usage.json's newest row after a restart.
HA_HEALTH = {'ok_t': None, 'error': None, 'seeded': False}
HA_DOWN_AFTER = 600


# Lights unavailable in bulk = an integration lost its devices (2026-12-12: the HA box's USB controller died at
# 20:18 and took the Zigbee dongle with it; 49 of 54 lights were unavailable for two hours with HA itself answering,
# so the not-answering row never fired). fetch_states fills LIGHTS on every successful poll; note_lights keeps
# since when at least LIGHTS_MASS lights have been unavailable, and ha_health reports it after LIGHTS_AFTER seconds.
# A few lights unavailable for days (powered off at the wall) stay under the threshold.
LIGHTS = {'total': None, 'unavailable': None}
LIGHTS_MASS = 10
LIGHTS_AFTER = 300


def note_lights(now):
    n = LIGHTS['unavailable']
    if n is None:                              # this poll didn't look at lights (tests' fetch stand-ins)
        return
    if len(n) >= LIGHTS_MASS:
        HA_HEALTH['lights_since'] = HA_HEALTH.get('lights_since') or now
    else:
        HA_HEALTH['lights_since'] = None


def ha_health(home, now=None):
    """{'ok_t', 'error', 'down_since'}: down_since = the last answer's time once HA has been silent over
    HA_DOWN_AFTER seconds (None while it answers, or before anything was ever recorded)."""
    now = now or time.time()
    if not HA_HEALTH['seeded']:
        HA_HEALTH['seeded'] = True
        if HA_HEALTH['ok_t'] is None:
            rows = _load(os.path.join(home, 'state', 'usage.json')).get('rows') or []
            HA_HEALTH['ok_t'] = rows[-1][0] if rows else None
    t = HA_HEALTH['ok_t']
    ls = HA_HEALTH.get('lights_since')
    out = {'ok_t': t, 'error': HA_HEALTH['error'],
           'down_since': t if t is not None and now - t > HA_DOWN_AFTER else None,
           'lights_down_since': ls if ls is not None and now - ls >= LIGHTS_AFTER else None}
    if out['lights_down_since']:
        out['lights'] = {'total': LIGHTS['total'], 'unavailable': len(LIGHTS['unavailable']),
                         'names': LIGHTS['unavailable'][:8]}
    return out


def token_stamp(token_file=HA_TOKEN):
    try:
        st = os.stat(token_file)
        return (st.st_mtime_ns, st.st_size)
    except OSError:
        return None


def usage_loop(home):
    """Polls once a minute. After a 401 or 403 it stops until the token file changes: HA counts each rejected
    request as a failed login (a notification to its admin, and an IP ban once ip_ban is on), so a bad token must
    not be retried every minute (2026-12-08)."""
    p = os.path.join(home, 'state', 'usage.json')
    rejected = None                            # the token file's stamp when HA last refused it
    while True:
        stamp = token_stamp()
        if rejected is None or stamp != rejected:
            rejected = None
            try:
                cur = update_usage(p)
                if re.search(r'HTTP Error 40[13]', cur.get('error') or ''):
                    rejected = stamp
                    cur['error'] += ' (polling paused until the token file changes)'
                    _save(p, cur)
            except Exception as e:             # noqa: BLE001
                print('usage update failed: %r' % e, flush=True)
        time.sleep(USAGE_EVERY)


def energy_json(home):
    """The body of /energy.json: {'prices': {'rows': [[t, market, vat, markup, tax]], 't', 'error'},
    'usage': {'rows', 'entities', 't', 'error'} or None before the first poll}."""
    cur = _load(os.path.join(home, 'state', 'prices.json'))
    rows = [r for d in sorted(cur.get('days', {})) for r in cur['days'][d]]
    return json.dumps({'prices': {'rows': rows, 't': cur.get('t'), 'error': cur.get('error'),
                                  'source': 'EPEX day-ahead NL via Frank Energie'},
                       'usage': _load(os.path.join(home, 'state', 'usage.json')) or None}).encode()


def _load(p):
    try:
        with open(p) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def _save(p, obj):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    tmp = p + '.tmp'
    with open(tmp, 'w') as f:
        json.dump(obj, f, separators=(',', ':'))
    os.replace(tmp, p)


# ---- Battery planner (2026-12-11, dbenbenn: a page for Carey on what the battery plan does and why).
# The planner (~/claude/battery-planner, private repo dbenbenn/battery-planner; claude's user timer
# battery-planner.timer) keeps plan.json, tick.json and log.txt in BATTERY_DIR. The monitor only reads them; it never
# talks to Enphase. The battery level on the page comes from Home Assistant (usage above), not from the planner.
BATTERY_DIR = os.environ.get('MONITOR_BATTERY_DIR', os.path.expanduser('~/.local/state/battery-planner'))
LOG_TAIL = 96 * 1024            # bytes of log.txt read from its end
LOG_ENTRIES = 60
LOG_LINE = re.compile(r'^(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d) (.*)$')


def log_entries(text):
    """log.txt as [{'t': epoch, 'text': first line, 'more': [continuation lines]}], oldest first. An entry starts
    with a 'YYYY-MM-DD HH:MM:SS ' stamp in local time; the plan's description and tracebacks continue it."""
    out = []
    for line in text.splitlines():
        m = LOG_LINE.match(line)
        if m:
            t = datetime.datetime.strptime(m.group(1), '%Y-%m-%d %H:%M:%S').replace(tzinfo=TZ).timestamp()
            out.append({'t': t, 'text': m.group(2), 'more': []})
        elif out:
            out[-1]['more'].append(line)
    return out


def battery_json(d=None):
    """The body of /battery.json: {'dir', 'plan', 'tick', 'log': [entries], 'error'}; plan and tick as the planner
    wrote them (None when missing)."""
    d = d or BATTERY_DIR
    res = {'dir': d, 'plan': None, 'tick': None, 'enphase': None, 'log': [], 'error': None}
    if not os.path.isdir(d):
        res['error'] = f'the planner has not written anything to {d} yet'
        return json.dumps(res).encode()
    # enphase.json: the planner's 15-minute readings from Enphase's cloud for quarters Home Assistant missed
    for k in ('plan', 'tick', 'enphase'):
        p = os.path.join(d, k + '.json')
        try:
            with open(p) as f:
                res[k] = json.load(f)
        except FileNotFoundError:
            pass
        except (OSError, ValueError) as e:
            res['error'] = f'{k}.json: {e.__class__.__name__}'
    try:
        with open(os.path.join(d, 'log.txt'), 'rb') as f:
            f.seek(0, 2)
            n = f.tell()
            f.seek(max(0, n - LOG_TAIL))
            text = f.read().decode('utf-8', 'replace')
        if n > LOG_TAIL:
            text = text.split('\n', 1)[-1]          # drop the partial first line
        res['log'] = log_entries(text)[-LOG_ENTRIES:]
    except FileNotFoundError:
        pass
    except OSError as e:
        res['error'] = f'log.txt: {e.__class__.__name__}'
    return json.dumps(res).encode()


# Phone pushes for the Home Assistant rows (2026-12-12, David; Carey suggested ntfy, which the household already uses):
# when "HA not answering" or "lights unavailable" starts or clears, one message to the ntfy.sh topic named in
# NTFY_TOPIC_FILE (a random name: ntfy.sh topics are readable by anyone who knows it). No file = no pushes.
# state/ha_push.json remembers what was last pushed, so a monitor restart doesn't repeat an alert.
NTFY_TOPIC_FILE = os.path.expanduser('~/.config/monitor/ntfy-topic')


def ntfy_send(title, body, priority='default', tags='', topic_file=None, click='/page/system.html#t-ha'):
    try:
        topic = open(topic_file or NTFY_TOPIC_FILE).read().strip()     # read at call time: tests repoint it
    except OSError:
        return False
    if not topic:
        return False
    req = urllib.request.Request('https://ntfy.sh/' + topic, data=body.encode(),
                                 headers={'Title': title, 'Priority': priority, 'Tags': tags,
                                          'Click': 'https://bosgame.taila1b358.ts.net' + click})
    urllib.request.urlopen(req, timeout=15).read()
    return True


def _hm(t):
    return datetime.datetime.fromtimestamp(t, TZ).strftime('%H:%M')


def alert_push(home, sections, send=ntfy_send, now=None):
    """One push per new alert of a section that opted in (`"push": true`, section.py set --push; 2026-12-21, David:
    told when a q685 round ends). ntfy.sh is a third party, so the message names only the section id; the alert text
    stays on the page the push links to. state/alert_push.json holds the alerts already pushed: an alert is recorded
    only once its push went out (a failed one is retried next round), and forgotten when it leaves the section, so
    raising it again pushes again. Returns the section ids pushed."""
    path = os.path.join(home, 'state', 'alert_push.json')
    seen = _load(path)
    keep, sent = {}, []
    for s in sections:
        new = []
        for a in (s.get('alerts') or []) if s.get('push') else []:
            k = s['id'] + '\n' + a
            if k in seen:
                keep[k] = seen[k]
            elif k not in new:
                new.append(k)
        if not new:
            continue
        try:
            ok = send('%s needs you' % s['id'], 'New alert on the monitoring page. Tap to open it.', 'high', 'bell',
                      click='/#sec-' + s['id'])
        except Exception as e:                         # noqa: BLE001
            print('alert_push %s: %r' % (s['id'], e), flush=True)
            continue
        if ok is not False:
            keep.update((k, int(now or time.time())) for k in new)
            sent.append(s['id'])
    if keep != seen:
        _save(path, keep)
    return sent


def ha_push(home, ha, send=ntfy_send):
    """Push start/clear of ha['down_since'] and ha['lights_down_since']. Returns the messages sent."""
    path = os.path.join(home, 'state', 'ha_push.json')
    seen = _load(path)
    sent = []
    down = ha.get('down_since')
    lights = ha.get('lights_down_since') if not down else seen.get('lights')    # while HA is silent, lights can't be read
    if down and not seen.get('down'):
        sent.append(('Home Assistant not answering', 'No answer since %s (%s). Box frozen or off?' % (_hm(down), (ha.get('error') or '')[:120]), 'high', 'rotating_light'))
    elif seen.get('down') and not down:
        sent.append(('Home Assistant answering again', 'Was silent from %s.' % _hm(seen['down']), 'default', 'white_check_mark'))
    if lights and not seen.get('lights'):
        l = ha.get('lights') or {}
        sent.append(('Lights unavailable', '%s of %s lights unavailable since %s (Zigbee dongle?): %s' % (
            l.get('unavailable'), l.get('total'), _hm(lights), ', '.join(l.get('names') or [])), 'high', 'bulb,warning'))
    elif seen.get('lights') and not lights:
        sent.append(('Lights back', 'Lights available again (outage from %s).' % _hm(seen['lights']), 'default', 'white_check_mark'))
    for title, body, prio, tags in sent:
        send(title, body, prio, tags)
    if sent or seen.get('down') != down or seen.get('lights') != lights:
        _save(path, {'down': down, 'lights': lights})
    return [m[0] for m in sent]

