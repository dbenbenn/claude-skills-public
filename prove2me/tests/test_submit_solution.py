"""submit_solution.py: refusals before anything is sent, and honest verdict reporting."""
import types

import pytest

import submit_solution as S

TOP = 'import Theorems.Thm_N_dep\n\ntheorem solution : True := N.dep\n'


@pytest.fixture
def ws(tmp_path, monkeypatch):
    (tmp_path / 'Theorems').mkdir()
    (tmp_path / 'Theorems' / 'Thm_N_dep.lean').write_text('namespace N\n\ntheorem dep : True := by\n  sorry\n\nend N\n')
    monkeypatch.setattr(S, '_workspace', lambda: str(tmp_path))
    return tmp_path


def sol(tmp_path, text):
    p = tmp_path / 'Sol.lean'
    p.write_text(text)
    return str(p)


def test_solution_inside_namespace_refused(tmp_path):
    # measured 2026-09-26: the checker wants `solution` at top level (WA "Unknown identifier")
    with pytest.raises(SystemExit):
        S.check_solution_top_level(sol(tmp_path, 'namespace N\ntheorem solution : True := trivial\nend N\n'))
    S.check_solution_top_level(sol(tmp_path, 'open N in\ntheorem solution : True := trivial\n'))


def test_metaprogramming_refused(tmp_path):
    with pytest.raises(SystemExit):
        S.check_no_metaprogramming(sol(tmp_path, 'macro "x" : term => `(1)\ntheorem solution : True := trivial\n'))


def test_import_names_reads_the_declaration_not_a_docstring(ws, tmp_path):
    (ws / 'Theorems' / 'Thm_N_dep.lean').write_text(
        '/-! theorem for balls: a module docstring -/\nnamespace N\n\ntheorem dep : True := by\n  sorry\n\nend N\n')
    assert S.import_names(sol(tmp_path, TOP)) == {'N.dep'}


def proof(sid='old', status='ACCEPTED', edges=True, content='-- an earlier proof\n', deprecated_at=None):
    return dict(id=sid, status=status, edges=edges, content=content, deprecated_at=deprecated_at,
                username='someone', explanation='We prove it by induction.')


def fake_platform(live_edges=None, live=None, dep_status=None):
    """The theorem N.target (id T) with the live proofs `live` (default: one ACCEPTED proof, with the
    edge N.dep if live_edges). Like the platform, the graph has a sketch node only for a proof with
    theorem edges, and none for a deprecated one; /submissions lists them all."""
    if live is None:
        live = [proof(edges=bool(live_edges))] if live_edges is not None else []

    def call(method, path, body=None):
        if path.startswith('/theorems?theorem_name=N.dep') and dep_status:
            return {'theorems': [{'theorem_name': 'N.dep', 'theorem_id': 'D', 'status': dep_status}]}
        if path.startswith('/theorems?theorem_name='):
            return {'theorems': [{'theorem_name': 'N.target', 'id': 'T'}]}
        if path == '/theorems/T/graph':
            nodes = [{'node_type': 'theorem', 'theorem_id': 'D', 'theorem_name': 'N.dep'}]
            edges = []
            for p in live:
                if p['edges'] and not p['deprecated_at']:
                    nodes.append({'node_type': 'sketch', 'submission_id': p['id'], 'parent_theorem_id': 'T',
                                  'status': p['status'], 'deprecated_at': None})
                    edges.append({'source': 'D', 'target': 'sketch-' + p['id']})
            return {'nodes': nodes, 'edges': edges}
        if path == '/theorems/T/decompositions':
            return {'decompositions': [
                {'submission_id': p['id'], 'deprecated_at': None,
                 'children': [{'theorem_id': 'D', 'theorem_name': 'N.dep'}] if p['edges'] else []}
                for p in live if not p['deprecated_at']]}
        if path.startswith('/theorems/T/submissions?'):
            return {'submissions': [{k: v for k, v in p.items() if k not in ('edges', 'content')} for p in live],
                    'total': len(live)}
        for p in live:
            if path == '/submissions/%s/solution' % p['id']:
                return {'content': p['content']}
        raise AssertionError(path)
    return call


EXPL = 'We prove $$\\mathrm{True}.$$ It follows from the imported statement, applied once. ' + 'x' * 150


def expl(tmp_path, text=EXPL):
    p = tmp_path / 'expl.md'
    p.write_text(text)
    return str(p)


def run(monkeypatch, call, *args):
    monkeypatch.setattr(S, 'call', call)
    monkeypatch.setattr(S, 'check_no_inline_copies', lambda *a: None)
    monkeypatch.setattr(S.sys, 'argv', ['submit_solution.py'] + list(args))
    return S.main()


def test_duplicate_of_a_live_proof_refused(ws, tmp_path, monkeypatch):
    # 000c8f8: Chornyi Cor 3 was resubmitted verbatim and its graph edges doubled. A note cannot
    # excuse the same source
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live=[proof(content=TOP + '\n')]), 'N.target', sol(tmp_path, TOP),
            '--explanation', expl(tmp_path), '--differs', note(tmp_path, 'old'), '--go')
    assert 'DUPLICATE' in str(e.value)


def test_same_edges_as_a_live_proof_is_already_proved(ws, tmp_path, monkeypatch):
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=True), 'N.target', sol(tmp_path, TOP), '--explanation', expl(tmp_path), '--go')
    assert 'ALREADY-PROVED' in str(e.value) and 'old' in str(e.value)


def test_replaces_lets_the_same_edges_through(ws, tmp_path, monkeypatch, capsys):
    run(monkeypatch, fake_platform(live_edges=True), 'N.target', sol(tmp_path, TOP), '--replaces', 'old')
    assert 'dry run' in capsys.readouterr().out


FULL = 'theorem solution : True := trivial\n'


def note(tmp_path, *sids, verdict='Different from'):
    p = tmp_path / 'comparison.md'
    p.write_text('%s %s: this proof argues by monotonicity of the action rather than by computing '
                 'the fixed points of each generator; the two share no lemma beyond the definitions.'
                 % (verdict, ' and '.join(sids)))
    return str(p)


def test_two_full_proofs_are_compared(ws, tmp_path, monkeypatch):
    # 2026-10-04: the graph has no sketch node for a full proof, so the duplicate check never saw
    # one; Lodha-Moore has two full proofs of one theorem, a different user's 11 minutes after ours
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, FULL),
            '--explanation', expl(tmp_path), '--go')
    assert 'ALREADY-PROVED' in str(e.value)
    # dbenbenn: "you might have to go read the other proof to make a decision about whether it's
    # different" -- so the refusal saves it, Lean and explanation, beside ours
    assert (tmp_path / 'others' / 'Sol.old.lean').read_text() == '-- an earlier proof\n'
    assert 'induction' in (tmp_path / 'others' / 'Sol.old.md').read_text()
    assert 'others/Sol.old.lean' in str(e.value)


def test_a_proof_adding_edges_goes_through(ws, tmp_path, monkeypatch, capsys):
    # Lodha-Moore torsion-free: a 252-line direct proof was live; ours is the paper's route, with two
    # milestones as edges, which the graph had not recorded
    run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, TOP))
    out = capsys.readouterr().out
    assert 'dry run' in out and 'already proved' in out and 'N.dep' in out


def test_a_note_naming_the_proof_lets_it_through(ws, tmp_path, monkeypatch, capsys):
    run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, FULL), '--differs', note(tmp_path, 'old'))
    assert 'dry run' in capsys.readouterr().out


def test_a_same_as_note_is_no_excuse(ws, tmp_path, monkeypatch):
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, FULL),
            '--differs', note(tmp_path, 'old', verdict='Same as'))
    assert 'ALREADY-PROVED' in str(e.value) and 'Different from' in str(e.value)


def test_a_note_not_naming_the_proof_is_refused(ws, tmp_path, monkeypatch):
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, FULL),
            '--differs', note(tmp_path, 'another'))
    assert 'ALREADY-PROVED' in str(e.value) and 'does not name old' in str(e.value)


def test_an_unproved_theorem_takes_a_proof_with_fewer_edges(ws, tmp_path, monkeypatch, capsys):
    # a reduction whose child is still open does not prove the theorem; a full proof does
    run(monkeypatch, fake_platform(live=[proof(status='SKETCH_ACCEPTED')]), 'N.target', sol(tmp_path, FULL))
    assert 'dry run' in capsys.readouterr().out


def test_a_deprecated_proof_does_not_count(ws, tmp_path, monkeypatch, capsys):
    run(monkeypatch, fake_platform(live=[proof(edges=False, deprecated_at='2026-10-04T07:37:34Z')]),
        'N.target', sol(tmp_path, FULL))
    assert 'dry run' in capsys.readouterr().out


def test_blocking_unit():
    full, red = proof('f', edges=set()), proof('r', edges={'N.a', 'N.b'}, content='-- a reduction\n')
    assert S.blocking(set(), 'x', [full]) == ('ALREADY-PROVED', [full])
    assert S.blocking({'N.a'}, 'x', [full, red]) == ('ALREADY-PROVED', [red])    # inside red's edges
    assert S.blocking({'N.a', 'N.c'}, 'x', [full, red]) == (None, [])            # N.c is new
    assert S.blocking(set(), full['content'] + '\n\n', [full, red]) == ('DUPLICATE', [full])


def test_late_verdict_is_pending_not_rejected(ws, tmp_path, monkeypatch):
    # 7da9719: a 21-minute compile was reported as "not accepted: None"; it was ACCEPTED
    import submit_verify
    monkeypatch.setattr(submit_verify, 'post_verify', lambda *a, **k: {'submission_id': 'new'})
    monkeypatch.setattr(submit_verify, 'poll', lambda sid: {'status': 'PENDING', '__error': 'no verdict after 60 minutes'})
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, TOP), '--explanation', expl(tmp_path), '--go')
    assert 'PENDING' in str(e.value) and 'not accepted' not in str(e.value)


def test_submission_id_is_printed_before_the_wait(ws, tmp_path, monkeypatch, capsys):
    # q477, q621, q751 (2026-11/12): a `--go` run killed while polling (the Bash timeout) lost the
    # submission id, which was printed only with the verdict
    import submit_verify

    def killed(sid):
        raise KeyboardInterrupt
    monkeypatch.setattr(submit_verify, 'post_verify', lambda *a, **k: {'submission_id': 'sid-123'})
    monkeypatch.setattr(submit_verify, 'poll', killed)
    with pytest.raises(KeyboardInterrupt):
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, TOP), '--explanation', expl(tmp_path), '--go')
    assert 'submitted sid-123' in capsys.readouterr().out


def test_go_without_an_explanation_is_refused(ws, tmp_path, monkeypatch):
    # 2026-10-04: 480 of 1053 accepted submissions had no explanation (prove.md asks for one)
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, TOP), '--go')
    assert 'no --explanation' in str(e.value)


def test_an_explanation_without_the_statement_display_is_refused(ws, tmp_path, monkeypatch):
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(live_edges=False), 'N.target', sol(tmp_path, TOP),
            '--explanation', expl(tmp_path, 'It follows from the imported statement. ' * 10), '--go')
    assert 'display' in str(e.value)


def test_inline_copy_check_compares_full_names(tmp_path, monkeypatch):
    # 2026-10-18: OpenAI ports declare `Valid.transfer` and, in their own namespace, `cutoff_nonneg`;
    # published theorems `OAI.DeligneDrinfeld.ExactCountOrdering.transfer` and `QFS.cutoff_nonneg`
    # share the last part, and the check refused both. A copy keeps the original's full name.
    import rewire, prune_solution
    monkeypatch.setattr(prune_solution, '_workspace', lambda: str(tmp_path))
    monkeypatch.setattr(rewire, 'published', lambda ws: {
        'transfer': ('OAI.DeligneDrinfeld.ExactCountOrdering.transfer', 'Theorems.Thm_X', [])})
    monkeypatch.setattr(S, 'call', lambda m, p, b=None: {'theorems': []})
    tail = '\ntheorem solution : True := trivial\n'
    for ok in ('theorem Valid.transfer : True := trivial\n',
               'namespace OAI.C0Absorption\ntheorem transfer : True := trivial\nend OAI.C0Absorption\n',
               'theorem transfer : True := trivial\n'):
        S.check_no_inline_copies(sol(tmp_path, ok + tail), 'N.target', [])
    for bad in ('namespace OAI.DeligneDrinfeld.ExactCountOrdering\ntheorem transfer : True := trivial\nend OAI.DeligneDrinfeld.ExactCountOrdering\n',
                'namespace OAI\nnoncomputable section\ntheorem DeligneDrinfeld.ExactCountOrdering.transfer\' : True := trivial\nend\nend OAI\n'):
        with pytest.raises(SystemExit):
            S.check_no_inline_copies(sol(tmp_path, bad + tail), 'N.target', [])


def test_guard_token_prelude_refused(tmp_path):
    # WLTime (2026-10-23): the soundness guard refuses the token `prelude` even as an identifier
    with pytest.raises(SystemExit, match='prelude'):
        S.check_no_metaprogramming(sol(tmp_path, 'def prelude : Nat := 1\ntheorem solution : prelude = 1 := rfl\n'))
    # a longer identifier, a comment or a string is fine
    S.check_no_metaprogramming(sol(tmp_path, '-- the prelude\ndef prelude_size : String := "prelude"\n'
                                   'theorem solution : prelude_size = "prelude" := rfl\n'))


def test_importing_a_disproved_theorem_is_refused(ws, tmp_path, monkeypatch):
    # JM Prop 3.3 and Theorem C (oaiq-100, 2026-10-29) were SKETCH_ACCEPTED resting on a JdlS
    # statement already Disproved; the platform accepted them, /open-leaves showed nothing, and the
    # goal above them stayed Open with no visible reason
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(dep_status='Disproved'), 'N.target', sol(tmp_path, TOP))
    assert 'Disproved' in str(e.value) and 'N.dep' in str(e.value)


def test_importing_a_proved_theorem_goes_through(ws, tmp_path, monkeypatch, capsys):
    run(monkeypatch, fake_platform(dep_status='Proved'), 'N.target', sol(tmp_path, TOP))
    assert 'dry run' in capsys.readouterr().out


def test_a_draft_import_published_meanwhile_is_fetched_then_submitted(ws, tmp_path, monkeypatch, capsys):
    # oaiq-100 (2026-10-29): two siblings of an in-review mission had just been published and proved,
    # but Theorems/.drafts.json still listed their stubs; the refusal named no cure, and the cure was
    # `fetch_theorems.py --names ...`. Now the live API is asked and the fetch is run here.
    from p2mlib.workspace import set_drafts, drafts
    set_drafts({'Theorems.Thm_N_dep': '/m'}, str(ws))
    ran = []

    def fake_run(cmd, *a, **k):
        ran.append(cmd)
        set_drafts({}, str(ws))                      # what fetch_theorems.py does for a published stub
        return types.SimpleNamespace(returncode=0, stdout='1 draft stub(s) now published\n', stderr='')
    monkeypatch.setattr(S.subprocess, 'run', fake_run)
    run(monkeypatch, fake_platform(dep_status='Proved'), 'N.target', sol(tmp_path, TOP))
    assert ran and ran[0][-2:] == ['--names', 'N.dep'] and drafts(str(ws)) == {}
    assert 'dry run' in capsys.readouterr().out


def test_a_draft_import_still_unpublished_is_refused_naming_the_fetch(ws, tmp_path, monkeypatch):
    from p2mlib.workspace import set_drafts
    set_drafts({'Theorems.Thm_N_dep': '/m'}, str(ws))

    def fake_run(cmd, *a, **k):
        raise AssertionError('nothing is published: no fetch')
    monkeypatch.setattr(S.subprocess, 'run', fake_run)
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, fake_platform(), 'N.target', sol(tmp_path, TOP))
    msg = str(e.value)
    assert 'REFUSED' in msg and 'Theorems.Thm_N_dep' in msg and 'fetch_theorems.py --names N.dep' in msg


def test_import_names_falls_back_to_the_carve_published_lib(ws, tmp_path):
    """q172-mutually-unbiased-retry: hand-built row statements published from a carve never reached the
    workspace; their texts are in <carve>/published/lib (or publish/out/lib), which --carve DIR reads."""
    carve = tmp_path / 'carve'
    lib = carve / 'published' / 'lib'
    lib.mkdir(parents=True)
    (lib / 'Thm_OAI_M_row3_e.lean').write_text(
        'import Mathlib\n\nnamespace OAI\n\nnamespace M\n\ntheorem row3_e : True := by\n  sorry\n\nend M\n\nend OAI\n')
    text = 'import Theorems.Thm_N_dep\nimport Theorems.Thm_OAI_M_row3_e\n\ntheorem solution : True := trivial\n'
    with pytest.raises(SystemExit):
        S.import_names(sol(tmp_path, text))
    assert S.import_names(sol(tmp_path, text), carve=str(carve)) == {'N.dep', 'OAI.M.row3_e'}
    # publish/out/lib too, when published/lib does not hold it
    (lib / 'Thm_OAI_M_row3_e.lean').rename(tmp_path / 'x.lean')
    out = carve / 'publish' / 'out' / 'lib'
    out.mkdir(parents=True)
    (tmp_path / 'x.lean').rename(out / 'Thm_OAI_M_row3_e.lean')
    assert S.import_names(sol(tmp_path, text), carve=str(carve)) == {'N.dep', 'OAI.M.row3_e'}


def test_sketch_children_raises_on_an_error_reply():
    # 2026-11-27: the GRH goal's /graph timed out ({'__error': ...}) and submit_solution crashed with a
    # KeyError after the submission had been accepted; a failed read must say so, not read as no edges
    from p2mlib import api
    with pytest.raises(RuntimeError):
        api.sketch_children('T', call=lambda m, p, b=None: {'__error': 'retries exhausted'})
    assert api.sketch_children('T', call=lambda m, p, b=None: {'decompositions': [
        {'submission_id': 's', 'children': [{'definition_id': 'B', 'definition_name': 'Bundle'},
                                            {'theorem_id': 'D', 'theorem_name': 'dep'}]}]}) == {'s': {'dep'}}


def test_unpublished_bundle_import_refused_in_a_dry_run(ws, tmp_path, monkeypatch, capsys):
    # q681 (cad8dd22), q728, q490 (ce13f243): a solution importing a bundle that is only in the local
    # workspace failed "unknown import" on the server; refuse it before anything is sent, dry runs too
    base = fake_platform()

    def call(method, path, body=None):
        if path.startswith('/definitions?definition_name='):
            name = path.split('=', 1)[1].split('&')[0]
            return {'definitions': [{'definition_name': name}] if name == 'N_Spec' else []}
        return base(method, path, body)
    text = 'import Definitions.Def_N_Spec\nimport Definitions.Def_N_Witness\n' + FULL
    with pytest.raises(SystemExit) as e:
        run(monkeypatch, call, 'N.target', sol(tmp_path, text))
    assert 'Definitions.Def_N_Witness' in str(e.value) and 'Def_N_Spec' not in str(e.value)
    run(monkeypatch, call, 'N.target', sol(tmp_path, 'import Definitions.Def_N_Spec\n' + FULL))
    assert 'dry run' in capsys.readouterr().out
