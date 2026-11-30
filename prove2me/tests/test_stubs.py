"""stubs.py: a mission's draft statements installed as the modules the platform will publish."""
import json
import os

import pytest

import stubs
from mini import make_mission
from p2mlib import workspace as W


@pytest.fixture
def env(tmp_path):
    ws = tmp_path / 'ws'
    (ws / 'Theorems').mkdir(parents=True)
    return str(make_mission(tmp_path / 'mission')), str(ws)


def test_install_writes_published_shape_and_records_drafts(env):
    mdir, ws = env
    problems, written = stubs.sync(mdir, ws)
    assert problems == [] and sorted(written) == ['Definitions.Def_Mini', 'Theorems.Thm_Mini_goal', 'Theorems.Thm_Mini_t1']
    text = open(os.path.join(ws, 'Theorems', 'Thm_Mini_t1.lean')).read()
    # exactly the text fetch_theorems writes for a published statement: preamble, blank line, statement
    assert text.startswith('import Mathlib\nimport Definitions.Def_Mini\n\nnamespace Mini\n\ntheorem t1')
    assert W.drafts(ws) == {'Definitions.Def_Mini': mdir, 'Theorems.Thm_Mini_goal': mdir, 'Theorems.Thm_Mini_t1': mdir}
    assert W.published_by_full(ws) == {}                      # drafts are not published
    # ... except to a pre-submission audit, for which they are the siblings about to be published
    assert sorted(W.published_by_full(ws, with_drafts=True)) == ['Mini.goal', 'Mini.t1']
    assert stubs.sync(mdir, ws, check=True) == ([], [])       # current


def test_check_reports_a_stale_stub_and_install_fixes_it(env):
    mdir, ws = env
    stubs.sync(mdir, ws)
    lib = os.path.join(mdir, 'lib', 'Thm_Mini.lean')
    text = open(lib).read()
    open(lib, 'w').write(text.replace('Mini.k = 1', 'Mini.k = 1 ∧ True'))
    assert stubs.sync(mdir, ws, check=True)[0] == ['STALE Theorems.Thm_Mini_t1']
    assert stubs.sync(mdir, ws)[1] == ['Theorems.Thm_Mini_t1']
    assert '∧ True' in open(os.path.join(ws, 'Theorems', 'Thm_Mini_t1.lean')).read()


def test_a_dropped_milestone_loses_its_stub(env):
    mdir, ws = env
    stubs.sync(mdir, ws)
    lib = os.path.join(mdir, 'lib', 'Thm_Mini.lean')
    text = open(lib).read()
    open(lib, 'w').write(text.replace('theorem t1 : Mini.k = 1 := by\n  sorry\n\n', ''))
    mp = os.path.join(mdir, 'mission.py')
    s = open(mp).read()
    i = s.index("    dict(name='t1'"); j = s.index("    dict(name='goal'")
    open(mp, 'w').write(s[:i] + s[j:])
    assert stubs.sync(mdir, ws, check=True)[0] == ['LEFTOVER Theorems.Thm_Mini_t1: no longer a statement of the mission']
    stubs.sync(mdir, ws)
    assert not os.path.exists(os.path.join(ws, 'Theorems', 'Thm_Mini_t1.lean'))
    assert list(W.drafts(ws)) == ['Definitions.Def_Mini', 'Theorems.Thm_Mini_goal']


def test_a_published_statement_is_never_overwritten(env):
    mdir, ws = env
    pub = os.path.join(ws, 'Theorems', 'Thm_Mini_t1.lean')
    open(pub, 'w').write('import Mathlib\n\ntheorem Mini.t1 : 2 = 2 := by sorry\n')
    problems, written = stubs.sync(mdir, ws)
    assert problems == ['PUBLISHED-DIFFERS Theorems.Thm_Mini_t1: the platform has another statement under this name']
    assert written == ['Definitions.Def_Mini', 'Theorems.Thm_Mini_goal'] and '2 = 2' in open(pub).read()


def test_submit_refuses_a_draft_import(env, monkeypatch, tmp_path):
    import submit_solution
    mdir, ws = env
    stubs.sync(mdir, ws)
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    # the platform has not published Mini.t1 (the refusal asks it first: oaiq-100)
    monkeypatch.setattr(submit_solution, 'call', lambda *a, **k: {'theorems': []})
    f = tmp_path / 'Sol.lean'
    f.write_text('import Theorems.Thm_Mini_t1\n\ntheorem solution : True := trivial\n')
    with pytest.raises(SystemExit, match='draft statements not yet published'):
        submit_solution.check_no_draft_imports(str(f))
    f.write_text('import Mathlib\n\ntheorem solution : True := trivial\n')
    submit_solution.check_no_draft_imports(str(f))           # fine


def statements_layout(mdir):
    """Convert the mini mission to one statements/ file per statement (the new layout)."""
    from p2mlib.mission import load
    from p2mlib.workspace import statement_text
    M = load(mdir)
    pay = M.payloads()
    os.makedirs(os.path.join(mdir, 'statements'))
    for T in M.THEOREMS:
        open(os.path.join(mdir, 'statements', 'Thm_Mini_%s.lean' % T['name']), 'w').write(statement_text(*pay[T['name']]))
    os.remove(os.path.join(mdir, 'lib', 'Thm_Mini.lean'))
    mp = os.path.join(mdir, 'mission.py')
    s = open(mp).read()
    open(mp, 'w').write(s[:s.index('def payloads():')])
    return pay


def test_statements_layout_gives_the_same_payloads_and_stubs(env):
    mdir, ws = env
    pay = statements_layout(mdir)
    from p2mlib.mission import load
    assert load(mdir).payloads() == pay                      # the restructure changes nothing on p2m
    assert stubs.sync(mdir, ws)[0] == []


def test_verify_resolves_statement_names_in_the_statements_layout(env):
    # draft.dead_lean_refs read only lib/*.lean: after Lodha-Moore moved to statements/, every
    # statement name in the prose looked dead (BAD 12, 2026-10-02)
    import draft
    mdir, ws = env
    statements_layout(mdir)
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    its['goal']['natural_language_statement'] += ' Compare `Mini.t1`.'
    bad = draft.dead_lean_refs(M, mdir, its, mls, 'This mission formalizes a paper.', lambda *a, **k: {})
    assert not [b for b in bad if 'Mini.t1' in b[1]], bad


def _probe_fails_everything(monkeypatch, draft):
    """`lake env lean` on the probe: an error on every #check line (no workspace Lean in tests)."""
    import types

    def run(cmd, cwd=None, **k):
        lines = open(cmd[-1], encoding='utf-8').read().split('\n')
        err = ''.join('%s:%d:1: error: unknown\n' % (cmd[-1], i + 1)
                      for i, l in enumerate(lines) if l.startswith('#check'))
        return types.SimpleNamespace(stdout=err, stderr='', returncode=1)
    monkeypatch.setattr(draft.subprocess, 'run', run)


def test_verify_resolves_definition_bundle_names(env, monkeypatch):
    # Erschler-Zheng 2026-10-04: the description names `Garrido_Grigorchuk` and `Chou_Growth`
    # (bundles, linked to their pages) and the notes `ErschlerZheng_Walks`; none is a Lean
    # declaration, so all were reported dead
    import draft
    from pathlib import Path
    mdir, ws = env
    ws = Path(ws)
    monkeypatch.setenv('P2M_WORKSPACE', str(ws))
    statements_layout(mdir)
    (ws / 'Definitions').mkdir(exist_ok=True)
    (ws / 'Definitions' / 'Def_Other_Bundle.lean').write_text('def foo : Nat := 1\n')
    _probe_fails_everything(monkeypatch, draft)
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    bad = draft.dead_lean_refs(M, mdir, its, mls, 'Uses `Mini` and `Other_Bundle`; not `Gone_Bundle`.',
                               lambda *a, **k: {})
    named = ' '.join(b[1] for b in bad)
    assert '`Mini`' not in named and '`Other_Bundle`' not in named and '`Gone_Bundle`' in named


def test_verify_finds_a_published_theorem_by_exact_name(env, monkeypatch):
    # the keyword search had not indexed two theorems published an hour earlier (markov-heat-kernels,
    # 2026-10-04); GET /theorems?theorem_name= is exact
    import draft
    mdir, ws = env
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    statements_layout(mdir)
    _probe_fails_everything(monkeypatch, draft)

    # a theorem in the root namespace is looked up too (strong convergence, 2026-11-04: the published
    # `markov_inequality_interval` was reported dead because only dotted names reached the platform)
    def call(m, p, b=None):
        for n in ('Other.lemma_x', 'markov_inequality_interval'):
            if p == '/theorems?theorem_name=' + n:
                return {'theorems': [{'theorem_name': n}]}
        return {'theorems': []}
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    bad = draft.dead_lean_refs(M, mdir, its, mls, 'Cites `Other.lemma_x` and `Other.lemma_gone`, '
                               '`markov_inequality_interval` and `root_lemma_gone`.', call)
    named = ' '.join(b[1] for b in bad)
    assert 'Other.lemma_x`' not in named and 'Other.lemma_gone' in named
    assert 'markov_inequality_interval' not in named and 'root_lemma_gone' in named


def test_verify_resolves_names_from_a_companion_package(env, monkeypatch, tmp_path):
    # Erschler-Zheng 2026-10-04: auxiliary results are never milestones (dbenbenn), so 28 items moved
    # to the standalone package erschler-zheng-readings; the notes still name them, and they are
    # published only after the mission, so neither the workspace nor the platform knows them yet
    import draft
    mdir, ws = env
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    statements_layout(mdir)
    comp = tmp_path / 'companion'
    (comp / 'lib').mkdir(parents=True)
    (comp / 'lib' / 'Thm_Other_aux_fact.lean').write_text(
        'import Mathlib\n\nnamespace Other\n\ntheorem aux_fact : True := by\n  sorry\n\nend Other\n')
    _probe_fails_everything(monkeypatch, draft)
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    desc = 'Cites `Other.aux_fact` and `Other.not_there`.'
    named = ' '.join(b[1] for b in draft.dead_lean_refs(M, mdir, its, mls, desc, lambda *a, **k: {}))
    assert 'Other.aux_fact' in named                       # not declared: no companion yet
    M.COMPANIONS = [str(comp)]
    named = ' '.join(b[1] for b in draft.dead_lean_refs(M, mdir, its, mls, desc, lambda *a, **k: {}))
    assert 'Other.aux_fact' not in named and 'Other.not_there' in named


def test_a_stub_copied_by_hand_is_listed_and_adopted_on_request(env):
    # Erschler-Zheng (2026-10-04): implementers copied each statement into Theorems/ by hand, so the
    # files matched but were never listed as drafts; scripts then took 38 draft stubs for published
    # statements. Such a file looks exactly like a published one, so it is not a problem: `unlisted`
    # names it, and --adopt lists it as this mission's draft.
    mdir, ws = env
    stubs.sync(mdir, ws)
    W.update_drafts(remove=['Theorems.Thm_Mini_t1'], ws=ws)            # the hand-copied state
    assert stubs.sync(mdir, ws) == ([], [])
    assert stubs.unlisted(mdir, ws) == ['Theorems.Thm_Mini_t1']
    assert stubs.sync(mdir, ws, adopt=True) == ([], [])
    assert W.drafts(ws)['Theorems.Thm_Mini_t1'] == mdir and stubs.unlisted(mdir, ws) == []


def test_a_new_bundle_is_installed_as_a_draft_and_retired_on_publish(tmp_path, monkeypatch):
    # q263 (2026-11-11): stubs.py wrote the statement stubs of p2m-standalone/strong-convergence-puder but not its
    # new Def_StrongConvPuderAlg, so the build failed "bad import"; the bundle was copied into Definitions/ by hand
    import fetch_theorems as F
    d = tmp_path / 'folder'
    (d / 'lib').mkdir(parents=True)
    (d / 'lib' / 'Def_Bun.lean').write_text('import Mathlib\n\ndef Bun.k : Nat := 1\n')
    (d / 'lib' / 'Thm_t.lean').write_text('import Definitions.Def_Bun\nimport Mathlib\n\nnamespace Q\n\n'
                                          'theorem t : Bun.k = 1 := by\n  sorry\n\nend Q\n')
    (d / 'mission.py').write_text("NAMESPACE = 'Q'\nDEFINITIONS = [dict(name='Bun', page='1', result='Def 1')]\n"
                                  "THEOREMS = [dict(name='t', page='2', result='Lemma 1')]\n")
    ws = tmp_path / 'ws'
    (ws / 'Theorems').mkdir(parents=True)
    mdir, ws = str(d), str(ws)
    problems, written = stubs.sync(mdir, ws)
    assert problems == [] and sorted(written) == ['Definitions.Def_Bun', 'Theorems.Thm_Q_t']
    assert open(os.path.join(ws, 'Definitions', 'Def_Bun.lean')).read() == 'import Mathlib\n\ndef Bun.k : Nat := 1\n'
    assert W.drafts(ws) == {'Definitions.Def_Bun': mdir, 'Theorems.Thm_Q_t': mdir}
    assert stubs.sync(mdir, ws, check=True) == ([], [])
    # the bundle publishes: fetch_theorems writes the same text and retires the draft, as for a statement
    def call(m, p, b=None):
        if p.startswith('/theorems?theorem_name='):
            return {'theorems': []}
        if p == '/definitions?definition_name=Bun':
            return {'definitions': [{'definition_name': 'Bun', 'definition_id': 'D'}]}
        if p == '/theorems/D':
            return {'theorem_name': 'Bun', 'status': 'Definition', 'definition': 'import Mathlib\n\ndef Bun.k : Nat := 1'}
        raise AssertionError(p)
    monkeypatch.setattr(F, 'call', call)
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    monkeypatch.setattr(F, '_workspace', lambda: ws)
    monkeypatch.setattr(F.sys, 'argv', ['fetch_theorems.py', '--names', 'Bun', '--no-build'])
    F.main()
    assert W.drafts(ws) == {'Theorems.Thm_Q_t': mdir}
    assert stubs.sync(mdir, ws) == ([], [])                  # published and identical: left alone
    # a published bundle is never overwritten; a difference is reported
    (d / 'lib' / 'Def_Bun.lean').write_text('import Mathlib\n\ndef Bun.k : Nat := 2\n')
    problems, written = stubs.sync(mdir, ws)
    assert problems == ['PUBLISHED-DIFFERS Definitions.Def_Bun: the platform has another bundle under this name']
    assert 'Nat := 1' in open(os.path.join(ws, 'Definitions', 'Def_Bun.lean')).read()


def test_verify_probe_keeps_narrowed_mathlib_imports(env, monkeypatch):
    # q517 (2026-11-30): a mission with narrowed preambles lost every `import Mathlib.X` from the
    # probe (no such file in the workspace root), so `AddCircle` and `fourierCoeff` looked dead
    import draft, types
    mdir, ws = env
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    statements_layout(mdir)
    f = next(iter(sorted(__import__('glob').glob(os.path.join(mdir, 'statements', '*.lean')))))
    body = open(f).read()
    open(f, 'w').write('import Mathlib.Analysis.Fourier.AddCircle\nimport Definitions.Def_Unbuilt\n' + body)
    seen = []

    def run(cmd, cwd=None, **k):
        seen.append(open(cmd[-1], encoding='utf-8').read())
        return types.SimpleNamespace(stdout='', stderr='', returncode=0)
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    monkeypatch.setattr(draft.subprocess, 'run', run)
    draft.dead_lean_refs(M, mdir, its, mls, 'Uses `AddCircle`.', lambda *a, **k: {})
    assert 'import Mathlib.Analysis.Fourier.AddCircle' in seen[0]
    assert 'Def_Unbuilt' not in seen[0]


def test_verify_probe_is_private_to_each_run(env, monkeypatch):
    # q518 (2026-11-30): two queue workers verifying at once shared .draft_refs_probe.lean in the
    # workspace; one removed the other's file (FileNotFoundError), or checked the other's names
    import draft, types
    mdir, ws = env
    monkeypatch.setenv('P2M_WORKSPACE', ws)
    statements_layout(mdir)
    other = os.path.join(ws, '.draft_refs_probe.lean')
    open(other, 'w').write('another run')
    seen = []

    def run(cmd, cwd=None, **k):
        seen.append(cmd[-1])
        return types.SimpleNamespace(stdout='', stderr='', returncode=0)
    M = draft.load(mdir)
    its, mls, _, _ = draft.desired(M, mdir)
    monkeypatch.setattr(draft.subprocess, 'run', run)
    draft.dead_lean_refs(M, mdir, its, mls, 'Uses `AddCircle`.', lambda *a, **k: {})
    draft.dead_lean_refs(M, mdir, its, mls, 'Uses `AddCircle`.', lambda *a, **k: {})
    assert open(other).read() == 'another run'
    assert len(set(seen)) == 2 and not any(os.path.exists(p) for p in seen)
