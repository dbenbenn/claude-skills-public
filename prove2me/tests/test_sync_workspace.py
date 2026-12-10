"""sync_workspace.py's lessons-inbox line: untriaged lessons from the headless workers are counted
at every session start, so the main agent notices them without being asked."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
import sync_workspace  # noqa: E402


def test_inbox_missing_dir_says_nothing(tmp_path):
    assert sync_workspace.inbox_line(str(tmp_path / 'absent')) is None


def test_inbox_empty_says_nothing(tmp_path):
    (tmp_path / 'README.md').write_text('how the inbox works')
    assert sync_workspace.inbox_line(str(tmp_path)) is None


def test_inbox_counts_lessons_not_readme(tmp_path):
    (tmp_path / 'README.md').write_text('how the inbox works')
    (tmp_path / 'oaiq-010-tensor-drift.md').write_text('x')
    (tmp_path / 'oaiq-011-heartbeats.md').write_text('y')
    (tmp_path / 'notes.txt').write_text('not a lesson')
    line = sync_workspace.inbox_line(str(tmp_path))
    assert line.startswith('lessons inbox: 2 untriaged')
    assert str(tmp_path) in line


def test_audit_cached_within_max_age(tmp_path):
    cache = str(tmp_path / 'audit.txt')
    calls = []

    def run():
        calls.append(1)
        return 'workspace audit: %d' % len(calls)

    assert sync_workspace.audit_text(run, cache, max_age_h=6, now=1000.0) == 'workspace audit: 1'
    cached = sync_workspace.audit_text(run, cache, max_age_h=6, now=1000.0 + 3600)
    assert cached.startswith('workspace audit: 1') and '(cached 1.0 h ago' in cached
    assert len(calls) == 1
    assert sync_workspace.audit_text(run, cache, max_age_h=6, now=1000.0 + 7 * 3600) == 'workspace audit: 2'
    assert sync_workspace.audit_text(run, cache, max_age_h=0, now=1000.0 + 7 * 3600) == 'workspace audit: 3'


def test_audit_unreadable_cache_reruns(tmp_path):
    cache = tmp_path / 'audit.txt'
    cache.write_text('garbage without a stamp')
    assert sync_workspace.audit_text(lambda: 'fresh', str(cache), max_age_h=6, now=5.0) == 'fresh'


def test_audit_failure_not_cached(tmp_path):
    cache = str(tmp_path / 'audit.txt')
    assert sync_workspace.audit_text(lambda: '!! workspace audit failed: x', cache, now=1.0).startswith('!!')
    assert sync_workspace.audit_text(lambda: 'ok', cache, now=2.0) == 'ok'
