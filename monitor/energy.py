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

Usage: not wired yet; it waits for the Enphase IQ Gateway's address and a local token (see SKILL.md).
"""
import datetime
import json
import os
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


def energy_json(home):
    """The body of /energy.json: {'prices': {'rows': [[t, market, vat, markup, tax]], 't', 'error'}, 'usage': None}."""
    cur = _load(os.path.join(home, 'state', 'prices.json'))
    rows = [r for d in sorted(cur.get('days', {})) for r in cur['days'][d]]
    return json.dumps({'prices': {'rows': rows, 't': cur.get('t'), 'error': cur.get('error'),
                                  'source': 'EPEX day-ahead NL via Frank Energie'},
                       'usage': None}).encode()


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
