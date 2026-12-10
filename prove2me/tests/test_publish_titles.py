"""publish_standalone.long_titles: the platform refuses a title over 200 characters (2026-10-10:
'theorem_title must be at most 200 characters', after the bundle in the same run had published)."""
import pytest

import publish_standalone as ps


def test_long_titles_flags_only_overlong():
    payloads = [{'theorem_name': 'NS.ok', 'theorem_title': 'x' * 200},
                {'theorem_name': 'NS.long', 'theorem_title': 'y' * 201}]
    defs = [{'definition_name': 'D', 'definition_title': 'z' * 250}]
    assert ps.long_titles(payloads, defs) == ['Def_D', 'NS.long']
    assert ps.long_titles(payloads[:1], []) == []


def test_a_failed_job_does_not_lose_the_ids_of_the_others(tmp_path, monkeypatch, capsys):
    # q494 (2026-11-28): one transient FAILED job ("Import parser timed out after 5s") stopped the run at an
    # assert, and the id of a later job that had PUBLISHED never reached published_ids.json. q751: the job
    # ids are printed as soon as they are posted, so a killed wait leaves them in the log.
    import json, sys, types
    (tmp_path / 'mission.py').write_text(
        "NAMESPACE = 'Q'\nTAGS = []\nTHEOREMS = [dict(name='a', page=1, result='A'), dict(name='b', page=2, result='B')]\n"
        "def src(page, result, extra=None, ref=None):\n    return 'p. %s, %s' % (page, result)\n")
    (tmp_path / 'lib').mkdir(); (tmp_path / 'prose').mkdir()
    for n in 'ab':
        (tmp_path / 'lib' / ('Thm_%s.lean' % n)).write_text(
            'import Mathlib.Logic.Basic\n\nnamespace Q\n\ntheorem %s : True := by\n  sorry\n\nend Q\n' % n)
        (tmp_path / 'prose' / ('%s.md' % n)).write_text('---\ntitle: Item %s\n---\nThe statement %s.\n' % (n, n))
    posted = {}

    def call(method, path, body=None):
        if method == 'POST':
            posted['problems'] = body['problems']
            return {'jobs': [{'job_id': 'job-a'}, {'job_id': 'job-b'}]}
        if path.startswith('/publish-jobs/'):
            return ({'status': 'FAILED', 'error_message': 'Import parser timed out after 5s'} if path.endswith('job-a')
                    else {'status': 'PUBLISHED', 'theorem_id': 'tid-b'})
        if path.startswith('/theorems/'):
            p = posted['problems'][1]
            return dict(p, status='Open')
        return {}
    monkeypatch.setitem(sys.modules, 'p2m', types.SimpleNamespace(call=call))
    monkeypatch.setattr(sys, 'argv', ['publish_standalone.py', str(tmp_path), '--go'])
    with pytest.raises(SystemExit) as e:
        ps.main()
    assert 'Q.a: FAILED Import parser timed out' in str(e.value)
    assert json.load(open(tmp_path / 'published_ids.json')) == {'Q.b': 'tid-b'}
    out = capsys.readouterr().out
    assert 'job job-a for Q.a' in out and 'PUBLISHED Q.b tid-b Open  all fields match' in out
