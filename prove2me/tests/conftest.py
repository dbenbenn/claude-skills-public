"""Shared test setup for the prove2me scripts (see scripts/README.md, "Tests").

Markers:
  live  -- talks to prove2.me (read-only); skipped unless P2M_LIVE=1
  lean  -- runs the Lean toolchain in the prove2me workspace; skipped unless P2M_LEAN=1
"""
import os
import sys

import pytest

SCRIPTS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts')
sys.path.insert(0, SCRIPTS)
sys.path.insert(0, os.path.dirname(SCRIPTS))          # p2mlib

# Tests never see the real prove2.me workspace (2026-12-17, hermetic test runs): scripts resolve it at import
# (stage_auditor.WS), so an empty skeleton is set here, before any test module imports them. The `lean` tests
# (P2M_LEAN=1) and the live contract tests (P2M_LIVE=1, which read the API key from the real workspace's
# credentials.json; sync_workspace.py runs them) keep whatever P2M_WORKSPACE says.
if not (os.environ.get('P2M_LEAN') or os.environ.get('P2M_LIVE')):
    import tempfile
    _ws = tempfile.mkdtemp(prefix='p2m-test-ws-')
    for _d in ('Theorems', 'Solutions'):
        os.makedirs(os.path.join(_ws, _d))
    os.environ['P2M_WORKSPACE'] = _ws


os.environ['P2M_REMOTE_LEAN'] = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'no-remote-lean.json')   # no second machine
os.environ['P2M_TIMING_CORE'] = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'no-timing-core.json')   # no reserved core


def fake_olean(path, payload=64):
    """Write `path` as a minimal .olean that p2mlib.leaninfo.olean_ok accepts: the `olean` header, a base
    address, and a root pointer to an object 56 bytes before the end (as Lean writes one); `payload` bytes
    (a multiple of 8, at least 56) after the 96-byte header. Returns the path."""
    import struct
    base = 0x59cabc30000
    head = b'olean\x02\x01' + b'4.33.1'.ljust(33, b'\0') + b'0' * 40
    body = struct.pack('<QQ', base, base + 96 + payload - 56) + b'\0' * payload
    os.makedirs(os.path.dirname(str(path)) or '.', exist_ok=True)
    with open(str(path), 'wb') as f:
        f.write(head + body)
    return path


@pytest.fixture(autouse=True)
def _private_verifier_log(tmp_path, monkeypatch):
    """Every test gets its own verifier outcome log (p2mlib/verifierlimits.py), empty: learned limits are the
    defaults unless the test writes outcomes, no probes unless the test allows them, and no test touches the machine's
    shared log."""
    monkeypatch.setenv('P2M_VERIFIER_LOG', str(tmp_path / 'verifier-outcomes.jsonl'))
    monkeypatch.setenv('P2M_VERIFIER_PROBES', str(tmp_path / 'verifier-probes.jsonl'))
    monkeypatch.setenv('P2M_PROBES_PER_HOUR', '0')       # tests of probes set it


def pytest_configure(config):
    config.addinivalue_line('markers', 'live: read-only calls to prove2.me (P2M_LIVE=1 to run)')
    config.addinivalue_line('markers', 'lean: runs Lean in the workspace (P2M_LEAN=1 to run)')


def pytest_collection_modifyitems(config, items):
    for item in items:
        if 'live' in item.keywords and os.environ.get('P2M_LIVE') != '1':
            item.add_marker(pytest.mark.skip(reason='live platform test; set P2M_LIVE=1'))
        if 'lean' in item.keywords and os.environ.get('P2M_LEAN') != '1':
            item.add_marker(pytest.mark.skip(reason='Lean test; set P2M_LEAN=1'))



@pytest.fixture(autouse=True)
def no_live_submissions(monkeypatch):
    """No test reaches POST /verify: a submit test whose refusal regresses would otherwise submit for
    real (no live-write tests). A test that needs a verdict monkeypatches post_verify itself."""
    import submit_verify

    def refuse(*a, **k):
        raise AssertionError('a test reached POST /verify')
    monkeypatch.setattr(submit_verify, 'post_verify', refuse)


@pytest.fixture(autouse=True)
def private_monitor_home(monkeypatch, tmp_path):
    """Monitoring-page sections (p2mlib.carvemonitor, the monitor skill's section.py) go to a tmp dir,
    never the machine's page."""
    monkeypatch.setenv('MONITOR_HOME', str(tmp_path / 'monitor-home'))
