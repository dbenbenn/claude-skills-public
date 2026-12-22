"""The monitor's HTTP routes: pages and static files, /agents.json, /agent/<name>/<file>, quota in status."""
import json
import threading
import urllib.error
import urllib.request
from http.server import ThreadingHTTPServer

import pytest

import agents as A
import monitor as M
from test_agents import make_agent, rl


@pytest.fixture
def server(tmp_path, monkeypatch):
    www = tmp_path / 'site' / 'www'
    (www / 'vendor').mkdir(parents=True)
    (www / 'index.html').write_text('<h1>main</h1>')
    (www / 'agent.html').write_text('<h1>log</h1>')
    (www / 'app.js').write_text('1')
    (www / 'vendor' / 'lib.js').write_text('2')
    (www / 'secret.py').write_text('print(1)')
    (tmp_path / 'site' / 'outside.js').write_text('x')
    root = tmp_path / 'agents'
    root.mkdir()
    monkeypatch.setattr(M, 'HERE', str(tmp_path / 'site'))
    monkeypatch.setattr(A, 'AGENTS_DIR', str(root))
    monkeypatch.setattr(A, 'JOBS_DIR', str(tmp_path / 'jobs'))
    monkeypatch.setattr(A, 'PORTS_DIR', str(tmp_path / 'ports'))
    (tmp_path / 'proc').mkdir()
    monkeypatch.setattr(A, 'PROC_DIR', str(tmp_path / 'proc'))
    monkeypatch.setattr(M.State, 'agents', (0, b'{}'))
    monkeypatch.setattr(M.State, 'status', b'{"ok": true}')
    srv = ThreadingHTTPServer(('127.0.0.1', 0), M.Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    yield 'http://127.0.0.1:%d' % srv.server_port, root
    srv.shutdown()


def get(base, path):
    try:
        r = urllib.request.urlopen(base + path)
        return r.status, r.read(), r.headers
    except urllib.error.HTTPError as e:
        return e.code, e.read(), e.headers


def test_pages_and_static_assets(server):
    base, _ = server
    assert get(base, '/')[1] == b'<h1>main</h1>'
    assert get(base, '/page/agent.html')[1] == b'<h1>log</h1>'
    s, b, h = get(base, '/app.js')
    assert s == 200 and h['Content-Type'] == 'text/javascript'
    assert get(base, '/vendor/lib.js')[0] == 200
    assert get(base, '/status.json')[1] == b'{"ok": true}'
    for bad in ('/secret.py', '/page/secret.py', '/../outside.js', '/%2e%2e/outside.js', '/vendor/../../outside.js',
                '/vendor/', '/page/missing.html', '/.hidden.js', '//etc/passwd.js'):
        assert get(base, bad)[0] == 404, bad


def test_agents_json_route(server):
    base, root = server
    make_agent(root, 'oaiq-001', proc=root.parent / 'proc')
    s, b, _ = get(base, '/agents.json')
    d = json.loads(b)
    assert s == 200 and [r['name'] for r in d['running']] == ['oaiq-001'] and d['recent'] == []


def test_agent_file_route_allowlist_and_ranges(server):
    base, root = server
    make_agent(root, 'a1', transcript='l1\nl2\nl3\n', proc=root.parent / 'proc')
    make_agent(root, 'gone')
    (root / 'a1' / 'unit.log').write_text('secret')
    s, b, h = get(base, '/agent/a1/transcript.jsonl')
    assert s == 200 and b == b'l1\nl2\nl3\n' and h['X-End'] == '9' and h['X-Size'] == '9'
    s, b, h = get(base, '/agent/a1/transcript.jsonl?from=3')
    assert b == b'l2\nl3\n' and h['X-Start'] == '3'
    assert get(base, '/agent/a1/transcript.jsonl?from=-4')[1] == b'l3\n'
    assert get(base, '/agent/a1/transcript.jsonl?from=x')[0] == 400
    assert json.loads(get(base, '/agent/a1/state.json')[1])['state'] == 'running'
    assert json.loads(get(base, '/agent/gone/state.json')[1])['state'] == 'died'
    assert get(base, '/agent/a1/brief.md')[1] == b'# brief'
    for bad in ('/agent/a1/unit.log', '/agent/a1/last_text.txt', '/agent/../state.json', '/agent/a1/../a1/state.json',
                '/agent/a1/%2e%2e/a1/state.json', '/agent/nope/state.json', '/agent/a1', '/agent/a1/state.json/x',
                '/agent/%2e%2e/queue/registry.json'):
        assert get(base, bad)[0] == 404, bad


def test_agent_file_route_caps_response_size(server):
    base, root = server
    make_agent(root, 'big', transcript='x' * 99 + '\n' * 1)
    (root / 'big' / 'transcript.jsonl').write_text(('y' * 99 + '\n') * 20000)      # 2 MB
    s, b, h = get(base, '/agent/big/transcript.jsonl?max=99999999')
    assert s == 200 and len(b) <= A.MAX_BYTES and b.endswith(b'\n') and int(h['X-Size']) == 2000000
    s, b, h = get(base, '/agent/big/transcript.jsonl?from=-1000000&max=1000')
    assert len(b) <= 1000
    (root / 'big' / 'brief.md').write_text('z' * (A.MAX_BYTES + 5000))
    assert len(get(base, '/agent/big/brief.md')[1]) == A.MAX_BYTES


def test_symlink_out_of_agent_dir_is_not_served(server, tmp_path):
    base, root = server
    d = make_agent(root, 'a1')
    (tmp_path / 'private.txt').write_text('private')
    (d / 'brief.md').unlink()
    (d / 'brief.md').symlink_to(tmp_path / 'private.txt')
    assert get(base, '/agent/a1/brief.md')[0] == 404


def test_step_adds_quota_and_costs(tmp_path, monkeypatch):
    root = tmp_path / 'agents'
    root.mkdir()
    make_agent(root, 'a', transcript=rl(0.2, 0.5))
    monkeypatch.setattr(A, 'AGENTS_DIR', str(root))
    home = tmp_path / 'home'
    M.step(str(home), now=1793010000)
    st = json.loads((home / 'state' / 'status.json').read_text())
    assert st['quota']['series'][-1][:2] == [1793010000, 20.0]
    assert json.loads((home / 'state' / 'agent_costs.json').read_text())['a'][-1][1] == 1.5


def test_inbox_files_are_served_read_only(server, tmp_path, monkeypatch):
    # 2026-10-27 (dbenbenn): the page's inbox box links to each waiting file
    base, _ = server
    d = tmp_path / 'inbox'
    d.mkdir()
    (d / 'oaiq-031-lesson.md').write_text('# a lesson\n')
    (d / '.hidden.md').write_text('no')
    (tmp_path / 'private.txt').write_text('private')
    (d / 'link.md').symlink_to(tmp_path / 'private.txt')
    conf = tmp_path / 'inboxes.json'
    conf.write_text(json.dumps([{'label': 'L', 'dir': str(d)}]))
    monkeypatch.setattr(M.State, 'inboxes_conf', str(conf))
    code, body, h = get(base, '/inbox/0/oaiq-031-lesson.md')
    assert code == 200 and body == b'# a lesson\n' and h['Content-Type'].startswith('text/plain')
    for bad in ('/inbox/0/link.md', '/inbox/0/.hidden.md', '/inbox/0/..%2Fprivate.txt', '/inbox/0/../private.txt',
                '/inbox/1/oaiq-031-lesson.md', '/inbox/x/oaiq-031-lesson.md', '/inbox/0/absent.md'):
        assert get(base, bad)[0] == 404, bad


def post(base, path, body, headers=None):
    h = {'Content-Type': 'application/json', 'X-Monitor-Request': '1'}
    h.update(headers or {})
    h = {k: v for k, v in h.items() if v is not None}
    req = urllib.request.Request(base + path, data=body if isinstance(body, bytes) else json.dumps(body).encode(),
                                 headers=h, method='POST')
    try:
        r = urllib.request.urlopen(req)
        return r.status, json.loads(r.read())
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read() or b'{}')


def test_publish_jobs_route(server, tmp_path, monkeypatch):
    base, _ = server
    home = tmp_path / 'home'
    home.mkdir()
    monkeypatch.setattr(M.State, 'home', str(home))
    assert json.loads(get(base, '/publish-jobs.json')[1]) == {'missing': True}
    (home / 'publish-jobs.json').write_text('{"stored": 3, "failed": []}')
    assert json.loads(get(base, '/publish-jobs.json')[1])['stored'] == 3
    assert json.loads(get(base, '/publish-slots.json')[1]) == {'missing': True}
    (home / 'publish-slots.json').write_text('{"rows": []}')
    assert json.loads(get(base, '/publish-slots.json')[1]) == {'rows': []}


def test_missions_route_and_requests(server, tmp_path, monkeypatch):
    base, _ = server
    home = tmp_path / 'home'
    home.mkdir()
    monkeypatch.setattr(M.State, 'home', str(home))
    assert json.loads(get(base, '/missions.json')[1]) == {'missions': []}
    (home / 'missions.json').write_text('{"missions": [{"key": "gm"}], "updated": 5}')
    assert json.loads(get(base, '/missions.json')[1])['missions'][0]['key'] == 'gm'

    assert get(base, '/decisions/gm.json')[0] == 404
    assert get(base, '/decisions/..%2Fmissions.json')[0] == 404
    (home / 'decisions').mkdir()
    (home / 'decisions' / 'gm.json').write_text('{"open": 2, "rows": []}')
    assert json.loads(get(base, '/decisions/gm.json')[1])['open'] == 2

    s, r = post(base, '/request', {'action': 'start', 'key': 'gm'})
    assert s == 202 and r['queued'].endswith('-gm')
    files = list((home / 'requests').iterdir())
    assert len(files) == 1 and json.loads(files[0].read_text())['action'] == 'start'

    port = base.rsplit(':', 1)[1]
    assert post(base, '/request', {'action': 'check', 'key': 'gm'}, {'Origin': 'http://127.0.0.1:' + port})[0] == 202
    # refused: no custom header, a form body, another origin, a bad action or key, too large, another path
    assert post(base, '/request', {'action': 'check', 'key': 'gm'}, {'X-Monitor-Request': None})[0] == 403
    assert post(base, '/request', b'action=check&key=gm', {'Content-Type': 'application/x-www-form-urlencoded'})[0] == 403
    assert post(base, '/request', {'action': 'check', 'key': 'gm'}, {'Origin': 'http://evil.example'})[0] == 403
    assert post(base, '/request', {'action': 'rm', 'key': 'gm'})[0] == 400
    assert post(base, '/request', {'action': 'check', 'key': '../x'})[0] == 400
    assert post(base, '/request', b'{' + b' ' * 2000 + b'}')[0] == 413
    assert post(base, '/status.json', {'action': 'check', 'key': 'gm'})[0] == 404
    assert len(list((home / 'requests').iterdir())) == 2


def test_handoffs_route_and_requests(server, tmp_path, monkeypatch):
    base, _ = server
    home = tmp_path / 'home'
    home.mkdir()
    monkeypatch.setattr(M.State, 'home', str(home))
    assert json.loads(get(base, '/handoffs.json')[1]) == {'handoffs': []}
    (home / 'handoffs.json').write_text('{"handoffs": [{"key": "q172-mutually-unbiased-retry"}], "updated": 5}')
    assert json.loads(get(base, '/handoffs.json')[1])['handoffs'][0]['key'] == 'q172-mutually-unbiased-retry'
    # a hand-off click goes to its own directory, never the mission tracker's (which drops unknown keys)
    s, r = post(base, '/request', {'action': 'start', 'key': 'q172-mutually-unbiased-retry', 'kind': 'handoff'})
    assert s == 202
    assert len(list((home / 'handoff-requests').iterdir())) == 1 and not (home / 'requests').exists()
    assert post(base, '/request', {'action': 'start', 'key': 'gm', 'kind': 'shell'})[0] == 400
    # Retry submit is the mission tracker's only
    assert post(base, '/request', {'action': 'submit', 'key': 'gm', 'kind': 'handoff'})[0] == 400
    assert post(base, '/request', {'action': 'submit', 'key': 'gm'})[0] == 202


def test_large_bodies_are_gzipped_when_the_client_accepts_it(server, monkeypatch):
    import gzip
    base, _ = server
    big = json.dumps({'rows': list(range(5000))}).encode()
    monkeypatch.setattr(M.State, 'status', big)
    code, body, h = get(base, '/status.json')                 # no Accept-Encoding: plain
    assert code == 200 and body == big and h.get('Content-Encoding') is None
    for _ in range(2):                                          # second time from the kept copy
        r = urllib.request.urlopen(urllib.request.Request(base + '/status.json', headers={'Accept-Encoding': 'gzip, br'}))
        z = r.read()
        assert r.headers['Content-Encoding'] == 'gzip' and int(r.headers['Content-Length']) == len(z) < len(big)
        assert gzip.decompress(z) == big
    monkeypatch.setattr(M.State, 'status', b'{"ok": true}')   # small: not worth it
    r = urllib.request.urlopen(urllib.request.Request(base + '/status.json', headers={'Accept-Encoding': 'gzip'}))
    assert r.headers.get('Content-Encoding') is None and r.read() == b'{"ok": true}'


def test_the_page_title_starts_with_the_hostname():
    t = lambda title: M.host_title(b'<title>' + title + b'</title><h1>monitor</h1>', 'box').decode()
    assert t(b'monitor') == '<title>box</title><h1>monitor</h1>'
    assert t(b'monitor: finished').startswith('<title>box · finished</title>')
    assert t(b'Home battery').startswith('<title>box · Home battery</title>')
