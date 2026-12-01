"""fetch_theorems.py and publish_standalone.py against a fake platform."""
import json
import os

import pytest

import fetch_theorems as F
import publish_standalone as PS


def test_fetch_writes_server_shape_and_skips_unchanged(tmp_path, monkeypatch, capsys):
    def call(m, p, b=None):
        if p.startswith('/mission-proposals/'):
            return {'items': [{'theorem_name': 'N.t'}, {'definition_name': 'N_defs'}, {'theorem_name': 'N.later'}]}
        if p.startswith('/theorems?theorem_name=N.t'):
            return {'theorems': [{'theorem_name': 'N.t', 'id': 'T'}]}
        if p.startswith('/theorems?theorem_name=N_defs'):
            return {'theorems': [{'theorem_name': 'N_defs', 'id': 'D'}]}
        if p.startswith('/theorems?theorem_name='):
            return {'theorems': []}                                   # not published yet
        if p.startswith('/definitions?definition_name='):
            return {'definitions': []}                                # no such bundle either
        if p.startswith('/definitions?q='):
            return {'definitions': []}
        if p == '/theorems/T':
            return {'theorem_name': 'N.t', 'status': 'Open', 'preamble': 'import Mathlib',
                    'formal_statement': 'namespace N\n\ntheorem t : True := by\n  sorry\n\nend N'}
        if p == '/theorems/D':
            return {'theorem_name': 'N_defs', 'status': 'Definition', 'definition': 'import Mathlib\n\ndef N.k := 1'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--proposal', 'P', '--out', str(tmp_path)])
    F.main()
    thm = (tmp_path / 'Theorems' / 'Thm_N_t.lean').read_text()
    assert thm == 'import Mathlib\n\nnamespace N\n\ntheorem t : True := by\n  sorry\n\nend N\n'
    assert (tmp_path / 'Definitions' / 'Def_N_defs.lean').read_text().endswith('def N.k := 1\n')
    assert 'not published (yet?): N.later' in capsys.readouterr().out
    before = os.path.getmtime(tmp_path / 'Theorems' / 'Thm_N_t.lean')
    F.main()                                   # second run: the file already matches, left alone
    assert os.path.getmtime(tmp_path / 'Theorems' / 'Thm_N_t.lean') == before


def test_names_also_fetches_the_bundles_its_statements_import(tmp_path, monkeypatch):
    # 2026-10-18: `--names OAI.Saxl.saxl_conjecture` wrote the statement but not Def_Saxl, so the
    # build failed with "bad import"; bundles came only with mission mode. Now every
    # `import Definitions.Def_X` of a written file is fetched too, transitively.
    def call(m, p, b=None):
        if p.startswith('/theorems?theorem_name=N.t&'):
            return {'theorems': [{'theorem_name': 'N.t', 'id': 'T'}]}
        if p.startswith('/theorems?theorem_name=Outer&'):
            return {'theorems': [{'theorem_name': 'Outer', 'id': 'O'}]}
        if p.startswith('/theorems?theorem_name=Inner&'):
            return {'theorems': [{'theorem_name': 'Inner', 'id': 'I'}]}
        if p == '/theorems/T':
            return {'theorem_name': 'N.t', 'status': 'Open', 'preamble': 'import Mathlib\nimport Definitions.Def_Outer',
                    'formal_statement': 'theorem N.t : N.k = 1 := by\n  sorry'}
        if p == '/theorems/O':
            return {'theorem_name': 'Outer', 'status': 'Definition',
                    'definition': 'import Mathlib\nimport Definitions.Def_Inner\n\ndef N.k := N.j'}
        if p == '/theorems/I':
            return {'theorem_name': 'Inner', 'status': 'Definition', 'definition': 'import Mathlib\n\ndef N.j := 1'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--names', 'N.t', '--out', str(tmp_path)])
    F.main()
    assert (tmp_path / 'Theorems' / 'Thm_N_t.lean').exists()
    assert (tmp_path / 'Definitions' / 'Def_Outer.lean').read_text().endswith('def N.k := N.j\n')
    assert (tmp_path / 'Definitions' / 'Def_Inner.lean').read_text().endswith('def N.j := 1\n')


def test_names_also_fetches_the_theorems_a_bundle_imports(tmp_path, monkeypatch):
    # q210 (2026-11-06): RSSeam.rs_Z_C0_seam's bundles import published theorems (Theorems.Thm_*), about 70
    # modules in all; --names followed only `import Definitions.*`, so it took one run per import layer.
    # A module's platform name is found by searching its stem (`q=RSSeam_rs_Z_C0_seam` finds exactly it)
    def call(m, p, b=None):
        if p.startswith('/theorems?theorem_name=N.t&'):
            return {'theorems': [{'theorem_name': 'N.t', 'id': 'T'}]}
        if p.startswith('/theorems?theorem_name=Outer&'):
            return {'theorems': [{'theorem_name': 'Outer', 'id': 'O'}]}
        if p.startswith('/theorems?q=M_used_lemma&'):
            return {'theorems': [{'theorem_name': 'M.used_lemma_two', 'id': 'X'},
                                 {'theorem_name': 'M.used_lemma', 'id': 'U'}]}
        if p == '/theorems/T':
            return {'theorem_name': 'N.t', 'status': 'Open', 'preamble': 'import Mathlib\nimport Definitions.Def_Outer',
                    'formal_statement': 'theorem N.t : N.k = 1 := by\n  sorry'}
        if p == '/theorems/O':
            return {'theorem_name': 'Outer', 'status': 'Definition',
                    'definition': 'import Mathlib\nimport Theorems.Thm_M_used_lemma\n\ndef N.k := 1'}
        if p == '/theorems/U':
            return {'theorem_name': 'M.used_lemma', 'status': 'Proved', 'preamble': 'import Mathlib',
                    'formal_statement': 'theorem M.used_lemma : True := by\n  sorry'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--names', 'N.t', '--out', str(tmp_path)])
    F.main()
    assert (tmp_path / 'Theorems' / 'Thm_M_used_lemma.lean').read_text().startswith('import Mathlib\n\ntheorem M.used_lemma')


def test_imported_bundle_found_by_definitions_search(tmp_path, monkeypatch):
    # 2026-10-18: `--names MilnorDynamics.locally_bounded_holomorphic_subseq_locally_uniform`
    # reported "imported bundle not found on the platform: Def_MilnorDynamics_NormalFamilies":
    # /theorems?theorem_name= does not find definition bundles; /definitions?... does.
    # 2026-11-11 (cc6a62b): the exact `definition_name=` filter comes first, since q= ranked near-namesakes
    # (`mme_mm_spectral`) above `mm_spectral` and pushed it off the page
    asked = []
    def call(m, p, b=None):
        asked.append(p)
        if p.startswith('/theorems?theorem_name=N.t&'):
            return {'theorems': [{'theorem_name': 'N.t', 'id': 'T'}]}
        if p.startswith('/theorems?theorem_name='):
            return {'theorems': [], 'total': 0}
        if p == '/definitions?definition_name=Bun_defs':
            return {'definitions': [{'definition_name': 'Bun_defs', 'definition_id': 'D'}]}
        if p.startswith('/definitions?q=Bun_defs&'):                # near-namesakes only: the bundle is off the page
            return {'definitions': [{'definition_name': 'Bun_defs_extra', 'definition_id': 'X'}]}
        if p == '/theorems/T':
            return {'theorem_name': 'N.t', 'status': 'Open', 'preamble': 'import Mathlib\nimport Definitions.Def_Bun_defs',
                    'formal_statement': 'theorem N.t : N.k = 1 := by\n  sorry'}
        if p == '/theorems/D':
            return {'theorem_name': 'Bun_defs', 'status': 'Definition', 'definition': 'import Mathlib\n\ndef N.k := 1'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--names', 'N.t', '--out', str(tmp_path)])
    F.main()
    assert (tmp_path / 'Definitions' / 'Def_Bun_defs.lean').read_text().endswith('def N.k := 1\n')
    assert not any(p.startswith('/definitions?q=') for p in asked)


def test_bundle_lookup_falls_back_to_q_search(monkeypatch):
    # the exact filter answering nothing (or ignoring the name) leaves the old q= search, which still
    # takes only the exact namesake among its hits
    def call(m, p, b=None):
        if p.startswith('/theorems?theorem_name='):
            return {'theorems': []}
        if p.startswith('/definitions?definition_name='):
            return {'definitions': [{'definition_name': 'Other', 'definition_id': 'O'}]}
        if p.startswith('/definitions?q=Bun_defs&'):
            return {'definitions': [{'definition_name': 'Bun_defs_extra', 'definition_id': 'X'},
                                    {'definition_name': 'Bun_defs', 'definition_id': 'D'}]}
        if p.startswith('/definitions?q='):
            return {'definitions': []}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    assert F.lookup_bundle('Bun_defs') == 'D'
    assert F.lookup_bundle('Nope') is None


@pytest.fixture
def folder(tmp_path):
    (tmp_path / 'lib').mkdir()
    (tmp_path / 'lib' / 'Def_Bun.lean').write_text('import Mathlib\n\ndef Bun.k : Nat := 1\n')
    (tmp_path / 'lib' / 'Thm_t.lean').write_text('import Definitions.Def_Bun\n\nnamespace Q\n\ntheorem t : Bun.k = 1 := by\n  sorry\n\nend Q\n')
    (tmp_path / 'mission.py').write_text('''NAMESPACE = 'Q'
TAGS = ['x']
DEFINITIONS = [dict(name='Bun', page='1', result='Def 1')]
THEOREMS = [dict(name='t', page='2', result='Lemma 1')]
def src(page, result, extra=None, ref=None):
    return 'Paper, p. %s, %s' % (page, result)
''')
    (tmp_path / 'prose').mkdir()
    (tmp_path / 'prose' / 'Bun.md').write_text('---\ntitle: A bundle\n---\n\nThe bundle.\n')
    (tmp_path / 'prose' / 't.md').write_text('---\ntitle: Lemma 1 — t\n---\n\nIt is $1$.\n')
    return tmp_path


class FakePublisher:
    def __init__(self, queued=None, bundles=()):
        self.posted, self.store, self.queued = [], {}, dict(queued or {})   # queued: {name: job id}
        self.bundles = list(bundles)                                         # other published bundles

    def call(self, m, p, b=None):
        if m == 'GET' and p.startswith('/theorems?theorem_name='):
            return {'theorems': []}                                          # nothing published yet
        if m == 'GET' and p.startswith('/definitions?definition_name='):
            n = p.split('=', 1)[1].split('&')[0]
            return {'definitions': [{'definition_name': n, 'definition_id': 'B_' + n}] if n in self.bundles else []}
        if m == 'GET' and p.startswith('/publish-jobs?status=PENDING'):
            return {'publish_jobs': [{'id': j, 'theorem_name': n} for n, j in self.queued.items()]}
        if m == 'GET' and p.startswith('/publish-jobs?status='):
            return {'publish_jobs': []}
        if m == 'POST' and p == '/submit-definition':
            self.posted.append(('def', b['definition_name']))
            return {'job_id': 'jd'}
        if m == 'POST' and p == '/submit-problem':
            assert 'D1' in self.store, 'statements published before their bundle'
            self.posted += [('thm', x['theorem_name']) for x in b['problems']]
            for x in b['problems']:
                self.store['T1'] = dict(x, status='Open')
            return {'jobs': [{'job_id': 'j1'}]}
        if p in ('/publish-jobs/jd', '/publish-jobs/queued-def'):
            self.store.setdefault('D1', {'status': 'Definition', 'theorem_title': 'A bundle',
                                         'natural_language_statement': 'The bundle.', 'source': 'Paper, p. 1, Def 1'})
            return {'status': 'PUBLISHED', 'theorem_id': 'D1'}
        if p == '/publish-jobs/j1':
            return {'status': 'PUBLISHED', 'theorem_id': 'T1'}
        if p.startswith('/theorems/'):
            return dict(self.store[p.split('/')[2]])
        raise AssertionError((m, p))


def test_publish_bundle_first_then_statement_and_verify(folder, monkeypatch, capsys):
    import p2m
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    PS.main()
    out = capsys.readouterr().out
    assert fake.posted == [('def', 'Bun'), ('thm', 'Q.t')]
    assert json.loads((folder / 'published_ids.json').read_text()) == {'Def_Bun': 'D1', 'Q.t': 'T1'}
    assert 'title/prose/source match' in out and 'all fields match' in out
    fake.posted.clear()
    PS.main()                                   # a rerun only verifies
    assert fake.posted == []


def test_default_is_a_dry_run(folder, monkeypatch, capsys):
    # 2026-11-30: a call meant as a dry run published mission D's ten Def_Arm64V2_* bundles, because
    # publishing was the default and `--dry` the opt-out; now nothing is sent without --go
    import p2m
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    for argv in (['publish_standalone.py', str(folder)], ['publish_standalone.py', str(folder), '--dry']):
        monkeypatch.setattr(PS.sys, 'argv', argv)
        PS.main()
        assert fake.posted == []
        assert 'pass --go to publish' in capsys.readouterr().out
    assert not (folder / 'published_ids.json').exists()


def test_only_publishes_the_named_statements(folder, monkeypatch, capsys):
    # Erschler-Zheng 2026-10-06: the mission's Thm 7.13 and goal proofs import one of the package's
    # 28 statements; publishing that one alone costs the mission's publish queue one slot, not 28
    import p2m
    mp = folder / 'mission.py'
    mp.write_text(mp.read_text().replace("THEOREMS = [dict(name='t', page='2', result='Lemma 1')]",
                                         "THEOREMS = [dict(name='t', page='2', result='Lemma 1'), "
                                         "dict(name='u', page='3', result='Lemma 2')]"))
    (folder / 'lib' / 'Thm_u.lean').write_text('import Mathlib.Logic.Basic\n\nnamespace Q\n\ntheorem u : True := by\n  sorry\n\nend Q\n')
    (folder / 'prose' / 'u.md').write_text('---\ntitle: Lemma 2 — u\n---\n\nIt is true.\n')
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--only=t', '--go'])
    PS.main()
    assert fake.posted == [('def', 'Bun'), ('thm', 'Q.t')]
    assert json.loads((folder / 'published_ids.json').read_text()) == {'Def_Bun': 'D1', 'Q.t': 'T1'}
    assert 'Q.u' not in capsys.readouterr().out
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--only=t,nope', '--go'])
    with pytest.raises(SystemExit) as e:
        PS.main()
    assert 'nope' in str(e.value)


def test_rerun_waits_on_a_queued_job_instead_of_publishing_twice(folder, monkeypatch, capsys):
    # Lodha-Moore 2026-10-02: the run was killed while the platform sat on the bundle's job for an
    # hour; published_ids.json had nothing, and a rerun would have submitted the bundle again
    import p2m
    import publish_standalone as P
    fake = FakePublisher(queued={'Bun': 'queued-def'})
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(P.time, 'sleep', lambda s: None)
    monkeypatch.setattr(P.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    P.main()
    assert ('def', 'Bun') not in fake.posted and ('thm', 'Q.t') in fake.posted


def test_publish_refuses_prose_with_an_escaped_quote(folder, monkeypatch):
    # Lusin-Novikov standalone (2026-10-03): a raw string kept `\"Borel\"` in five published
    # natural-language statements, which then needed a PATCH each
    import p2m
    (folder / 'prose' / 't.md').write_text('---\ntitle: Lemma 1 — t\n---\n\nIt is \\"one\\".\n')
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    with pytest.raises(SystemExit) as e:
        PS.main()
    assert 'escaped quote' in str(e.value) and fake.posted == []


def test_publish_refuses_a_new_item_whose_prose_is_in_python(folder, monkeypatch):
    # prose lives in prose/<name>.md; mission.py's PROSE dict is only read to verify old folders
    import p2m
    (folder / 'prose' / 't.md').unlink()
    m = (folder / 'mission.py').read_text() + "PROSE = {'t': dict(title='Lemma 1 — t', nls='It is $1$.')}\n"
    (folder / 'mission.py').write_text(m)
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    with pytest.raises(SystemExit) as e:
        PS.main()
    assert 'prose/<name>.md' in str(e.value) and ('thm', 'Q.t') not in fake.posted


def test_names_finds_a_bundle_by_name(tmp_path, monkeypatch):
    # 2026-10-25: `--names OAIQWKAP000` wrote nothing: /theorems?theorem_name= does not find bundles
    def call(m, p, b=None):
        if p.startswith('/theorems?theorem_name='):
            return {'theorems': []}
        if p == '/definitions?definition_name=B0':
            return {'definitions': [{'definition_name': 'B0', 'definition_id': 'D'}]}
        if p == '/theorems/D':
            return {'theorem_name': 'B0', 'status': 'Definition', 'definition': 'import Mathlib\n\ndef N.k := 1'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--names', 'B0', '--out', str(tmp_path)])
    F.main()
    assert (tmp_path / 'Definitions' / 'Def_B0.lean').read_text().endswith('def N.k := 1\n')


def test_names_accepts_the_module_form_of_a_bundle():
    # oaiq-065: `--names Definitions.Def_OAIQ65Sa000` said "not published"; the platform knows the
    # bundle as OAIQ65Sa000, which is what `import Definitions.Def_OAIQ65Sa000` names
    assert F.platform_name('Definitions.Def_OAIQ65Sa000') == 'OAIQ65Sa000'
    assert F.platform_name('Def_OAIQ65Sa000') == 'OAIQ65Sa000'
    assert F.platform_name('OAIQ65Sa000') == 'OAIQ65Sa000'
    assert F.platform_name('OAI.SimpleAmenable.main') == 'OAI.SimpleAmenable.main'


@pytest.mark.parametrize('where', ['nls', 'title', 'bundle'])
def test_publish_refuses_a_gendered_pronoun_in_new_prose(folder, monkeypatch, where):
    # q286/q338 (2026-11-11/12): "proves his (1.9)" and "his Theorem 2.8" went live through publish_standalone,
    # and minutes later submit_solution's explanation check refused the same phrase; the NLs needed a PATCH
    import p2m
    if where == 'nls':
        (folder / 'prose' / 't.md').write_text('---\ntitle: Lemma 1 — t\n---\n\nHuxley proves his (1.9), so it is $1$.\n')
    elif where == 'title':
        (folder / 'prose' / 't.md').write_text('---\ntitle: Huxley, his Lemma 1\n---\n\nIt is $1$.\n')
    else:
        (folder / 'prose' / 'Bun.md').write_text('---\ntitle: A bundle\n---\n\nThe bundle of her Definition 1.\n')
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    for argv in (['publish_standalone.py', str(folder), '--dry'], ['publish_standalone.py', str(folder), '--go']):
        monkeypatch.setattr(PS.sys, 'argv', argv)
        with pytest.raises(SystemExit) as e:
            PS.main()
        assert 'gendered pronoun' in str(e.value) and ('his' in str(e.value) or 'her' in str(e.value))
        assert ('Q.t' if where != 'bundle' else 'Def_Bun') in str(e.value)
    assert fake.posted == []


def test_pronoun_check_skips_code_math_and_published_items(folder, monkeypatch, capsys):
    # a Lean binder `he` or $h_{is}$ is not prose; an item already in published_ids.json is only verified
    import p2m
    (folder / 'prose' / 't.md').write_text('---\ntitle: Lemma 1 — t\n---\n\nWith `he : x = 1` and\n\n'
                                           '```lean\nexample (he : True) : True := he\n```\n\nit is $1$.\n')
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    PS.main()
    assert fake.posted == [('def', 'Bun'), ('thm', 'Q.t')]
    (folder / 'prose' / 'Bun.md').write_text('---\ntitle: A bundle\n---\n\nHer bundle.\n')
    fake.posted.clear()
    capsys.readouterr()
    PS.main()                                     # nothing new to check: the rerun verifies and reports
    assert fake.posted == [] and 'MISMATCH' in capsys.readouterr().out


def test_publish_refuses_an_import_of_a_bundle_nobody_publishes(folder, monkeypatch, tmp_path_factory):
    # q324 (2026-11-12): DEFINITIONS named the bundle 'Claim13Aux', which publishes as Def_Claim13Aux, but the
    # statements imported Definitions.Def_RepellingPairs_Claim13Aux; the statement publish then failed
    # "unknown import" after the bundle was live, and --dry had said nothing
    import p2m
    ws = tmp_path_factory.mktemp('ws')
    monkeypatch.setenv('P2M_WORKSPACE', str(ws))
    t = folder / 'lib' / 'Thm_t.lean'
    t.write_text(t.read_text().replace('import Definitions.Def_Bun', 'import Definitions.Def_Q_Bun'))
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    for argv in (['publish_standalone.py', str(folder), '--dry'], ['publish_standalone.py', str(folder), '--go']):
        monkeypatch.setattr(PS.sys, 'argv', argv)
        with pytest.raises(SystemExit) as e:
            PS.main()
        msg = str(e.value)
        assert 'Def_Q_Bun' in msg and 'Q.t' in msg and "'Bun'" in msg
    assert fake.posted == []


def test_publish_accepts_an_import_of_a_published_bundle(folder, monkeypatch, tmp_path_factory, capsys):
    # a bundle published earlier is in the workspace's Definitions/ (fetch_theorems), or at least on the platform
    import p2m
    ws = tmp_path_factory.mktemp('ws')
    (ws / 'Definitions').mkdir()
    (ws / 'Definitions' / 'Def_Old.lean').write_text('import Mathlib\n\ndef Old.k : Nat := 1\n')
    monkeypatch.setenv('P2M_WORKSPACE', str(ws))
    t = folder / 'lib' / 'Thm_t.lean'
    t.write_text('import Definitions.Def_Old\nimport Definitions.Def_Live\n' + t.read_text())
    fake = FakePublisher(bundles=['Live'])
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.time, 'sleep', lambda s: None)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--go'])
    PS.main()
    assert fake.posted == [('def', 'Bun'), ('thm', 'Q.t')]
    # a draft stub of another folder's unpublished bundle is not published
    (ws / 'Definitions' / 'Def_Drafted.lean').write_text('import Mathlib\n')
    (ws / 'Theorems').mkdir()
    (ws / 'Theorems' / '.drafts.json').write_text('{"Definitions.Def_Drafted": "/elsewhere"}\n')
    t.write_text('import Definitions.Def_Drafted\n' + t.read_text())
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--dry'])
    with pytest.raises(SystemExit) as e:
        PS.main()
    assert 'Def_Drafted' in str(e.value)


def test_publish_refuses_a_new_statement_importing_all_of_mathlib(folder, monkeypatch):
    # x25519-dalek 2026-11-23: helper statements published with `import Mathlib` cost every reduction
    # importing them ~6.4 GB of the verifier's 7150 MiB, though the contracts needed no Mathlib at all
    import p2m
    t = folder / 'lib' / 'Thm_t.lean'
    t.write_text(t.read_text().replace('import Definitions.Def_Bun\n', 'import Definitions.Def_Bun\nimport Mathlib\n'))
    fake = FakePublisher()
    monkeypatch.setattr(p2m, 'call', fake.call)
    monkeypatch.setattr(PS.sys, 'argv', ['publish_standalone.py', str(folder), '--dry'])
    with pytest.raises(SystemExit) as e:
        PS.main()
    assert 'Q.t' in str(e.value) and 'narrow_imports.py' in str(e.value) and fake.posted == []
    mp = folder / 'mission.py'
    mp.write_text(mp.read_text() + "WHOLE_MATHLIB = {'t': 'kept on purpose (test)'}\n")
    PS.main()                                   # kept on purpose: the dry run passes
