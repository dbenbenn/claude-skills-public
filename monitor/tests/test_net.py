import net as N

ROUTE = ('Iface\tDestination\tGateway\tFlags\tRefCnt\tUse\tMetric\tMask\tMTU\tWindow\tIRTT\n'
         'wlp2s0\t00000000\t0156A8C0\t0003\t0\t0\t600\t00000000\t0\t0\t0\n'
         'enp1s0\t00000000\t0156A8C0\t0003\t0\t0\t100\t00000000\t0\t0\t0\n'
         'enp1s0\t0056A8C0\t00000000\t0001\t0\t0\t50\t00FFFFFF\t0\t0\t0\n')


def test_default_route_takes_the_lowest_metric():
    assert N.default_route(ROUTE) == ('enp1s0', '192.168.86.1')
    assert N.default_route(ROUTE.splitlines()[0]) == (None, None)


def test_ping_summary_counts_losses():
    assert N.parse_ping('64 bytes from 192.168.86.1: icmp_seq=1 ttl=64 time=10.5 ms') == 10.5
    assert N.parse_ping('1 packets transmitted, 0 received') is None
    assert N.summary([10.0, None, 30.0, 500.0]) == {'ms': 30.0, 'max': 500.0, 'loss': 25}
    assert N.summary([None, None]) == {'loss': 100}
    assert N.summary([]) is None


def test_wifi_link_and_wired():
    out = 'Connected to aa (on w)\n\tfreq: 2462.0\n\tsignal: -59 dBm\n\trx bitrate: 103.2 MBit/s EHT\n\ttx bitrate: 172.0 MBit/s\n'
    assert N.parse_link(out) == {'signal': -59, 'freq': 2462, 'rx_link': 103.2, 'tx_link': 172.0}
    assert N.parse_link('') == {}


def test_traffic_needs_two_readings_of_one_interface():
    text = 'Inter-| Receive | Transmit\n face |bytes\n  w0: 3000000 1 0 0 0 0 0 0 1500000 1 0 0 0 0 0 0\n'
    cur = N.counters(text, 'w0')
    assert cur == (3000000, 1500000) and N.counters(text, 'x') is None
    old = {'t': 0, 'dev': 'w0', 'rx': 0, 'tx': 0}
    assert N.traffic(8, 'w0', cur, old) == {'rx': 3.0, 'tx': 1.5}
    assert N.traffic(8, 'e0', cur, old) == {} and N.traffic(8, 'w0', cur, {}) == {}
    assert N.traffic(8, 'w0', (1, 1), dict(old, rx=5)) == {}        # counters reset


def test_take_empties_the_pings(monkeypatch):
    monkeypatch.setattr(N, 'acc', {'router': [5.0, 7.0], 'inet': [None]})
    monkeypatch.setattr(N, 'route', lambda: (None, None))
    assert N.take(1) == {'router': {'ms': 6.0, 'max': 7.0, 'loss': 0}, 'inet': {'loss': 100}}
    assert N.take(2) is None
