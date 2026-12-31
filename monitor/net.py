"""Network health for the monitoring page (2026-12-31, dbenbenn, after bosgame's Wi-Fi fell to 8.6 Mbit/s and no
record said since when). A thread pings the router and an internet host every 5 s; each 30 s sample takes the
median, the worst and the loss since the last one, plus the default interface's traffic and, on Wi-Fi, its signal
and link rates. Router slow = our Wi-Fi or LAN; router fine but internet slow = the ISP. No speed test: it would
use the link it measures."""
import re
import socket
import statistics
import struct
import subprocess
import threading
import time

INTERNET = '1.1.1.1'
EVERY = 5.0
lock = threading.Lock()
acc = {'router': [], 'inet': []}      # ms, or None for a lost ping, since the last take
prev = {}                             # the last take's {t, dev, rx, tx} byte counters


def default_route(text):
    """(interface, gateway) of the lowest-metric default route in /proc/net/route's text, or (None, None)."""
    best = None
    for l in text.splitlines()[1:]:
        f = l.split()
        if len(f) > 7 and f[1] == '00000000' and f[7] == '00000000' and int(f[3], 16) & 2:
            r = (int(f[6]), f[0], socket.inet_ntoa(struct.pack('=L', int(f[2], 16))))
            best = min(best, r) if best else r
    return (best[1], best[2]) if best else (None, None)


def route():
    try:
        with open('/proc/net/route') as f:
            return default_route(f.read())
    except (OSError, ValueError):
        return None, None


def _run(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=5).stdout
    except (OSError, subprocess.SubprocessError):
        return ''


def parse_ping(out):
    m = re.search(r'time[=<]([\d.]+) ms', out)
    return float(m.group(1)) if m else None


def ping_into(key, host):
    ms = parse_ping(_run(['ping', '-n', '-c', '1', '-W', '2', host])) if host else None
    with lock:
        acc[key].append(ms)


def ping_loop(every=EVERY):
    while True:
        t0 = time.time()
        ts = [threading.Thread(target=ping_into, args=a, daemon=True) for a in (('router', route()[1]), ('inet', INTERNET))]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        time.sleep(max(0.5, every - (time.time() - t0)))


def summary(vals):
    """{ms (median), max, loss (%)} of pings, None = lost; no ms or max when all were lost; None without pings."""
    if not vals:
        return None
    ok = [v for v in vals if v is not None]
    r = {'loss': round(100 * (len(vals) - len(ok)) / len(vals))}
    if ok:
        r.update(ms=round(statistics.median(ok), 1), max=round(max(ok), 1))
    return r


def counters(text, dev):
    """(received, sent) bytes of dev in /proc/net/dev's text, or None."""
    for l in text.splitlines():
        name, sep, rest = l.partition(':')
        if sep and name.strip() == dev:
            f = rest.split()
            return int(f[0]), int(f[8])
    return None


def parse_link(out):
    """{signal (dBm), freq (MHz), rx_link, tx_link (Mbit/s)} from `iw dev X link`; {} when not on Wi-Fi."""
    r = {}
    for k, pat in (('signal', r'signal: (-?\d+)'), ('freq', r'freq: (\d+)'),
                   ('rx_link', r'rx bitrate: ([\d.]+)'), ('tx_link', r'tx bitrate: ([\d.]+)')):
        m = re.search(pat, out)
        if m:
            r[k] = float(m.group(1)) if k.endswith('link') else int(m.group(1))
    return r


def traffic(now, dev, cur, old):
    """{rx, tx} in Mbit/s between two readings of one interface; {} without a usable earlier one."""
    if not cur or not old or old.get('dev') != dev or now <= old['t'] or cur[0] < old['rx'] or cur[1] < old['tx']:
        return {}
    dt = now - old['t']
    return {'rx': round((cur[0] - old['rx']) * 8 / 1e6 / dt, 2), 'tx': round((cur[1] - old['tx']) * 8 / 1e6 / dt, 2)}


def take(now=None):
    """The sample's `net` field: {dev, router, inet, rx, tx, signal, freq, rx_link, tx_link}, what is known of it."""
    global prev
    now = now or time.time()
    with lock:
        got = {k: list(v) for k, v in acc.items()}
        for v in acc.values():
            v.clear()
    r = {k: s for k, s in ((k, summary(v)) for k, v in got.items()) if s}
    dev = route()[0]
    if dev:
        r['dev'] = dev
        try:
            with open('/proc/net/dev') as f:
                cur = counters(f.read(), dev)
        except OSError:
            cur = None
        r.update(traffic(now, dev, cur, prev))
        prev = {'t': now, 'dev': dev, 'rx': cur[0], 'tx': cur[1]} if cur else {}
        r.update(parse_link(_run(['iw', 'dev', dev, 'link'])))
    return r or None
