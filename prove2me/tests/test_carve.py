"""The carver (p2mlib.carve, scripts/carve.py) on the CarveDev fixture development.

lean_fixtures/carve/CarveDev/*.lean is a four-module development in core Lean (it compiles in
seconds) with one instance of every bug class the five split variants hit (2026-10-07/08):
multi-line `variable` and `omit … in`, namespace blocks left empty, ranges running into the next
declaration, children of imported declarations kept again, a missing trailing newline, `local
notation` naming a declaration, a dead `open` (Erdős 3 B007), a definition a bundle needs only
through the source (B006), the `<name>_oai` rename, macros, private-name collisions.

Offline tests replay the recorded DeclGraph and LeanInfo output (tests/record_fixtures.py carve
re-records it). With P2M_LEAN=1 the tools must reproduce the recordings, and every generated file
must compile in publish order, with each `solution` stating exactly its published statement."""
import copy
import json
import os
import re
import shutil

import pytest

from p2mlib import carve as C

HERE = os.path.dirname(os.path.abspath(__file__))
FIX = os.path.join(HERE, 'lean_fixtures', 'carve')
TARGETS = ['CD.main', 'CD.top_aux', 'CD.top_pick']


@pytest.fixture(scope='module')
def g():
    return C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)


@pytest.fixture(scope='module')
def plan(g):
    # tiny budgets, so the fixture splits into several bundles and promotes intermediate nodes
    return C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                       bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                       bundle_prefix='CDB')


def node_text(g, key):
    n = g.nodes[key]
    info = g.infos[n.module]
    a, b = info.command_span(n.cmd)
    return info.slice(a, b)


# ---------------------------------------------------------------- the graph

def test_nodes_are_commands_and_own_their_children(g):
    sp = g.nodes['CD.Space']
    assert {'CD.Space.carrier', 'CD.Space.pt', 'CD.Space.mk', 'CD.Space.rec',
            'CD.Space.mk.injEq'} <= set(sp.names)
    assert g.owner['CD.Space.pt'] == 'CD.Space'
    # a notation's generated parser and macro constants are not declarations
    assert not any('termDE' in k or 'termAUX' in k for k in g.nodes)
    assert not any(k.startswith('CD.Mac.termTwice') for k in g.nodes)


def test_source_dependencies_catch_rfl_simp_lemmas(g):
    # `simp only [double_eq]` rewrites by dsimp and leaves no trace in the term
    ds = g.nodes['CD.double_succ']
    assert 'CD.double_eq' not in ds.term and 'CD.double_eq' in ds.deps


def test_dot_notation_on_a_local_is_a_dependency(g):
    # Erdős 3 B024 ("Unknown identifier `coord`"): `dsimp only [A.coord_eq]` with `A` a local names
    # Space.coord_eq through dot notation and leaves no trace in the term
    sv = g.nodes['CD.size_via_coord']
    assert 'CD.Space.coord_eq' not in sv.term and 'CD.Space.coord_eq' in sv.deps


def test_dot_notation_reads_no_unrelated_project_declaration_by_short_name(g):
    # UniversalFInfinity (2026-10-18): `w.support` (Mathlib's Finsupp.support on a local) was read
    # as the project's Higman.RecognizingStack.support, and `Subtype.val` as a project structure's
    # field `val`. Dot notation `x.f` means `T.f` for the head T of x's type, so a short-name
    # reading in a project-only namespace T needs T among the declaration's constants.
    # `k1.succ` (k1 : Nat) is Nat.succ, not the project's Wide.succ:
    assert 'CD.Wide.succ' not in g.nodes['CD.uses_hk1'].deps
    # while `A.coord_eq` with A : Space still reads Space.coord_eq (Space is in the term)
    assert 'CD.Space.coord_eq' in g.nodes['CD.size_via_coord'].deps


def test_local_notation_names_are_dependencies_of_what_uses_the_notation(g):
    # `local notation "DE" => double_eq` in Mid: double_zero (`DE 0`) depends on double_eq; size_zero,
    # after it in its scope, never uses DE and does not (it did, by scope: a false import of the
    # double_eq statement into the CD.main piece; the import-edge check found it, 2026-10-24)
    assert 'CD.double_eq' in g.nodes['CD.double_zero'].deps
    assert 'CD.double_eq' not in g.nodes['CD.size_zero'].deps
    p = C.make_plan(g, ['CD.double_succ', 'CD.double_zero', 'CD.main'], forced=['CD.double_eq'],
                    cost=C.size_costs(g), bundle_prefix='DE')
    assert 'CD.double_eq' not in p['pieces']['CD.main']['imports']
    assert 'import Theorems.Thm_CD_double_eq' not in C.gen_piece(g, p, 'CD.main')
    # without Lean's record, a notation still counts for everything after it in its scope


def test_listed_private_lemmas_may_be_promoted_like_public_ones(g, monkeypatch):
    # oaiq-091: the automatic split of a slow piece could promote public lemmas only; pieces of 60 and 394
    # private lemmas needed a hand `forced` entry per graph node name. `promote_private` lists the private
    # theorems the plan may promote (carve_pipeline: the slow piece's own); unlisted ones never are
    h = '_private.CarveDev.Top.0.CD.helper'
    monkeypatch.setattr(C, 'collision_renames', lambda g: {})     # the fixture's two helpers collide
    cost = dict(C.size_costs(g, bytes_per_second=10000), **{h: 1.0})
    kw = dict(budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6, cost=cost, bundle_prefix='PP')
    before = C.make_plan(g, ['CD.main'], **kw)
    assert h not in before['nodes'] and 'CD.main' in before['over']
    after = C.make_plan(g, ['CD.main'], promote_private=[h], **kw)
    assert h in after['nodes'] and 'CD.main' not in after['over'] and h not in after['pieces']['CD.main']['keep']


def test_promote_private_true_allows_every_private_theorem(g, monkeypatch):
    # q152 (2026-11-02): factoring PlanarPacking's 289,505 private certificate lemmas out of bundles needed
    # every one listed; `true` allows them all (still only ASCII names, a statement from bundle material)
    h = '_private.CarveDev.Top.0.CD.helper'
    monkeypatch.setattr(C, 'collision_renames', lambda g: {})
    cost = dict(C.size_costs(g, bytes_per_second=10000), **{h: 1.0})
    kw = dict(budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6, cost=cost, bundle_prefix='PP')
    after = C.make_plan(g, ['CD.main'], promote_private=True, **kw)
    assert h in after['nodes'] and 'CD.main' not in after['over']


def test_a_piece_over_the_size_cap_promotes_private_lemmas_when_nothing_public_is_left(g, monkeypatch):
    # q840 (2026-12-15, family 382 de-meta'd closure): two pieces of 4,148 and 2,431 hoisted private `ec…`
    # proof lemmas planned at 2.8 MB and 1.6 MB, over the verifier's 1 MiB file cap, because the greedy
    # pass could promote public theorems only. Size is a hard cap (unlike time, which calibrate
    # re-measures), so a piece still over `piece_size` with no public candidate promotes private ones
    h = '_private.CarveDev.Top.0.CD.helper'
    monkeypatch.setattr(C, 'collision_renames', lambda g: {})
    sizes = {k: n.size for k, n in g.nodes.items()}
    monkeypatch.setattr(g.nodes[h], 'size', 10**6)
    try:
        kw = dict(budget=10**6, piece_size=10**5, bundle_budget=10**6, bundle_size=10**7,
                  cost=C.size_costs(g, bytes_per_second=10**9), bundle_prefix='PS')
        after = C.make_plan(g, ['CD.main'], **kw)
        assert h in after['nodes'] and 'CD.main' not in after['over']
        assert h not in after['pieces']['CD.main']['keep']
        # over time only, private lemmas still need `promote_private` (calibrate splits slow pieces)
        monkeypatch.setattr(g.nodes[h], 'size', sizes[h])
        slow = dict(C.size_costs(g, bytes_per_second=10**9), **{h: 1.0})
        kw.update(budget=0.05, piece_size=10**6, cost=slow)
        assert h not in C.make_plan(g, ['CD.main'], **kw)['nodes']
    finally:
        monkeypatch.setattr(g.nodes[h], 'size', sizes[h])


def test_folded_statements_are_never_promoted(g):
    # q160 (Kadison similarity): config `folded` lists statements the verifier cannot check (CoeT WA);
    # the plan promoted them as split points all the same, and fold_statements merged them straight
    # back, so the automatic split of a slow piece returned it unchanged (271 s, three verifier
    # timeouts). `exclude` keeps them out of the greedy promotion, which then picks other lemmas
    kw = dict(budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6,
              cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='CDB')
    before = C.make_plan(g, TARGETS, **kw)
    assert 'CD.double_succ' in before['nodes']
    after = C.make_plan(g, TARGETS, exclude=['CD.double_succ'], **kw)
    assert 'CD.double_succ' not in after['nodes']


def test_carve_plan_plans_folded_forced_nodes_as_part_of_their_importers(tmp_path):
    # q160: the live folded statements were also `forced` (the pipeline forces every live statement), so
    # the plan sized each importer's piece with them as boundaries, promoting split points inside each
    # folded subtree, and the fold then summed seven in-budget pieces into one of 271 s. `carve.py plan`
    # plans without them (neither forced nor promotable), so the pieces are sized as they will be
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    cfg.write_text(json.dumps({
        'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'], 'targets': TARGETS,
        'work': str(work), 'out': str(tmp_path / 'out'), 'bundle_prefix': 'CDB',
        'budget': 0.05, 'bundle_budget': 0.005, 'bytes_per_second': 10000,
        'forced': ['CD.double_succ'], 'folded': ['CD.double_succ']}))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')
    r = subprocess.run([sys.executable, script, 'plan', str(cfg)], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    P = json.loads((work / 'plan.json').read_text())
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    want = C.make_plan(g, TARGETS, budget=0.05, bundle_budget=0.005, bundle_prefix='CDB',
                       cost=C.size_costs(g, bytes_per_second=10000), exclude=['CD.double_succ'])
    assert P['nodes'] == want['nodes'] and 'CD.double_succ' not in P['nodes']
    assert P['folded'] == ['CD.double_succ']
    # config `no_promote`: theorems the plan never promotes either (q160: the lemmas of accepted live
    # pieces, so a re-plan for one slow piece splits only that piece)
    cfg.write_text(json.dumps({
        'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'], 'targets': TARGETS,
        'work': str(work), 'out': str(tmp_path / 'out'), 'bundle_prefix': 'CDB',
        'budget': 0.05, 'bundle_budget': 0.005, 'bytes_per_second': 10000,
        'no_promote': ['CD.size_via_coord']}))
    r = subprocess.run([sys.executable, script, 'plan', str(cfg)], capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    P = json.loads((work / 'plan.json').read_text())
    assert 'CD.size_via_coord' not in P['nodes'] and 'CD.double_succ' in P['nodes']


def test_private_names_are_per_module(g):
    a, b = '_private.CarveDev.Mid.0.CD.helper', '_private.CarveDev.Top.0.CD.helper'
    assert a in g.nodes and b in g.nodes
    assert a in g.nodes['CD.double_succ'].deps and b not in g.nodes['CD.double_succ'].deps
    assert b in g.nodes['CD.main'].deps
    assert {k: v for k, v in C.collision_renames(g).items()
            if '.IC.' not in k and '_dup' not in k and '.PrivKeep.' not in k and '.WrapClash.' not in k} == {a: 'helper_p0', b: 'helper_p1'}


def test_attributed_theorem_is_an_extra_root(g):
    # `size_zero` is `by simp` with the rfl simp lemma Space.size_eq: no trace in the term, so the
    # simp lemma comes in as an attributed root whenever its dependencies are present; and since
    # q135 as a dependency of the simp call too (it mentions `Space.size`, which size_zero does)
    assert 'CD.Space.size_eq' not in g.nodes['CD.size_zero'].term
    assert 'CD.Space.size_eq' in g.nodes['CD.size_zero'].deps
    assert g.nodes['CD.Space.size_eq'].attributed
    assert 'CD.Space.size_eq' in g.extra_roots({'CD.Space', 'CD.Space.size', 'CD.size_zero'}, set())


def test_attribute_command_marks_its_target(g):
    assert g.nodes['CD.Aux.auxOnly'].attributed


# ---------------------------------------------------------------- the plan

def test_plan_is_valid(g, plan):
    assert C.check_plan(g, plan) == []
    allb = [n for b in plan['bundles'] for n in b['nodes']]
    assert len(allb) == len(set(allb))
    assert {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.List.headOr', 'CD.Aux.auxOnly'} <= set(allb)
    assert 'CD.Space.size_eq' in allb             # attributed, its dependencies in the bundles
    assert 'CD.unusedDef' not in allb and 'CD.Mac.useMac' not in allb
    assert set(TARGETS) <= set(plan['nodes'])
    for n in plan['nodes']:
        assert n in plan['pieces'][n]['keep']


def test_bundles_form_a_dag_with_independent_bundles(g, plan):
    names = [b['name'] for b in plan['bundles']]
    assert len(names) >= 3
    pos = {n: i for i, n in enumerate(names)}
    for b in plan['bundles']:
        assert all(pos[i] < pos[b['name']] for i in b['imports'])
    # Alt's bundle and Mid's do not import each other: they publish concurrently
    order = C.publish_order(plan)
    first = [w for w in order['waves'] if any(x.startswith('bundle:') for x in w)]
    assert any(sum(x.startswith('bundle:') for x in w) >= 2 for w in first)


def test_budget_promotes_intermediate_nodes(g, plan):
    assert len(plan['nodes']) > len(TARGETS)
    main = plan['pieces']['CD.main']
    assert main['imports'] and set(main['imports']) <= set(plan['nodes'])


def test_bundle_theorems_are_proved_once_in_a_bundle_not_in_every_piece(g, plan):
    # q148 (planar packing): one `decide +kernel` certificate lemma was re-proved in 54 pieces, 129k s
    # of planned piece time for a 35k s build; as bundle material it is checked once and imported
    lem = ('CD.pick_eq', 'CD.size_zero')
    assert all(any(x in p['keep'] for p in plan['pieces'].values()) for x in lem)
    P = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6,
                    cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='CDB',
                    bundle_theorems=set(lem) | {'CD.main', 'CD.not_a_node'})
    assert C.check_plan(g, P) == []
    assert all(any(x in b['nodes'] for b in P['bundles']) for x in lem)
    assert not any(x in p['keep'] for x in lem for p in P['pieces'].values())
    assert 'CD.main' in P['nodes'] and not any('CD.main' in b['nodes'] for b in P['bundles'])   # a target stays one


def test_promote_shared_makes_a_widely_kept_theorem_a_statement():
    # q148: seven analytic lemmas were each kept in 1738 pieces; every piece fit its budget alone, so
    # the greedy pass never promoted them, and the Bernstein pieces they swelled promoted 2700 nodes
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    for t in TARGETS:
        g.nodes[t].deps.add('CD.simpA')                            # their `simp` uses it: a recorded use
    cost = C.size_costs(g, bytes_per_second=100000)
    cost['CD.simpA'] = 6.0
    kw = dict(budget=10, piece_size=10**6, bundle_budget=10, bundle_size=10**6, cost=cost, bundle_prefix='CDB')
    P = C.make_plan(g, TARGETS, **kw)
    assert 'CD.simpA' not in P['nodes'] and sum('CD.simpA' in p['keep'] for p in P['pieces'].values()) == 3
    Q = C.make_plan(g, TARGETS, promote_shared=True, **kw)
    assert C.check_plan(g, Q) == []
    assert 'CD.simpA' in Q['nodes']
    assert [n for n, p in Q['pieces'].items() if 'CD.simpA' in p['keep']] == ['CD.simpA']
    cost['CD.simpA'] = 4.0                                    # 4 s kept twice more: under one budget
    assert 'CD.simpA' not in C.make_plan(g, TARGETS, promote_shared=True, **kw)['nodes']


def test_config_kernel_lemmas_in_bundles_names_the_kernel_decided_theorems(g):
    cli = _carve_script()
    assert cli.bundle_theorems({}, g) == set()
    assert cli.bundle_theorems({'kernel_lemmas_in_bundles': True}, g) == {'CD.Co.rdef_pos'}   # not the instance


def test_keep_together_makes_a_group_one_bundle_with_what_lies_between():
    # q685: `markedAt` reuses proofs lifted by `markedAtSource`, and text names both by number
    g, p = _copy_plan(True)
    where = lambda q: {k: b['name'] for b in q['bundles'] for k in b['nodes']}
    group = ["CC.dbl'", "CC.quad'"]
    q = C.keep_together(g, p, [group, ['CC.six']], {})
    w = where(q)
    assert C.check_plan(g, q) == [] and C.bundle_cycles(g, q) == [] and set(w) == set(where(p))
    assert {k for k in w if w[k] == w[group[0]]} == set(group) and [k for k in w if w[k] == w['CC.six']] == ['CC.six']
    # dbl lies between dbl' and quad; from one big bundle the group is cut out, the rest before and after it
    for q0 in (p, _copy_plan(False)[1]):
        q = C.keep_together(g, q0, [["CC.dbl'", 'CC.quad']], {})
        w = where(q)
        assert {k for k in w if w[k] == w['CC.quad']} == {"CC.dbl'", 'CC.dbl', "CC.quad'", 'CC.quad'}
        assert C.check_plan(g, q) == [] and C.bundle_cycles(g, q) == [] and set(w) == set(where(q0))
        assert C.kept_together(q, [["CC.dbl'", 'CC.quad'], ['CC.six']]) == {w['CC.quad']}
        assert C.keep_together(g, q, [["CC.dbl'", 'CC.quad']], {}) == q
    with pytest.raises(C.CarveError, match='not bundle material'):
        C.keep_together(g, p, [['CC.nosuch']], {})
    with pytest.raises(C.CarveError, match='published'):
        C.keep_together(g, dict(p, frozen=[where(p)["CC.quad'"]]), [group], {})


def test_config_bundle_theorems_names_theorems_one_by_one(g):
    # q685: the key was in a config and read by nothing, so the theorem would have stayed a piece's business
    cli = _carve_script()
    cfg = {'targets': TARGETS, 'bundle_theorems': ['CD.pick_eq']}
    assert cli.bundle_theorems(cfg, g) == {'CD.pick_eq'}
    both = cli.bundle_theorems(dict(cfg, kernel_lemmas_in_bundles=True), g)
    assert both == {'CD.pick_eq', 'CD.Co.rdef_pos'}
    P = C.make_plan(g, TARGETS, bundle_theorems=cli.bundle_theorems(cfg, g))
    assert C.check_plan(g, P) == [] and any('CD.pick_eq' in b['nodes'] for b in P['bundles'])
    for bad, why in ((dict(cfg, bundle_theorems=['CD.nosuch']), 'not a theorem'),
                     (dict(cfg, bundle_theorems=[TARGETS[0]]), 'published statement'),
                     (dict(cfg, forced=['CD.pick_eq']), 'published statement'),
                     (dict(cfg, bundle_theorems=['CD.simpA']), 'no target uses')):
        with pytest.raises(SystemExit, match=why):
            cli.bundle_theorems(bad, g)


def test_kernel_lemmas_in_bundles_takes_only_computational_leaves(monkeypatch):
    # q148: `bound2 := by … decide` also used analytic lemmas (`ts_contains`, `RBox.lower_lt`); taking
    # it put 19k non-kernel theorems (Taylor caps, integrals) into bundles with it, 5 statements left
    from types import SimpleNamespace as NS
    cli = _carve_script()
    T = lambda *deps: NS(theorem=True, instance=False, deps=set(deps))
    nodes = {'leaf': T('data'), 'leaf2': T('leaf', 'data'), 'mixed': T('leaf', 'analytic'),
             'analytic': T('data'), 'atop': T('mixed'), 'data': NS(theorem=False, instance=False, deps=set())}
    monkeypatch.setattr(cli.C, 'kernel_weights', lambda g: {'leaf': 1, 'leaf2': 1, 'mixed': 1, 'atop': 1})
    assert cli.bundle_theorems({'kernel_lemmas_in_bundles': True}, NS(nodes=nodes)) == {'leaf', 'leaf2'}


def test_check_plan_flags_a_definition_missing_from_the_bundles(g, plan):
    # Erdős 3 B006 ("Unknown identifier `A.space`"): a bundle lost a definition one of its own
    # members needs. The check must say which and why.
    bad = json.loads(json.dumps(plan))
    for b in bad['bundles']:
        if 'CD.Space' in b['nodes']:
            b['nodes'].remove('CD.Space')
    probs = C.check_plan(g, bad)
    assert probs and any('CD.Space' in p for p in probs)


def test_forced_theorem_a_definition_needs_is_a_clear_error_without_statement_imports(g):
    # StrictInverseFirstPower (2026-10-18): forcing Bieberbach's |a₂| ≤ 2, which the instance
    # `CompactSpace DiskFamily` needs, crashed make_plan with KeyError. `CD.double_eq` is a theorem
    # the definition `CD.doubleWitness` uses, so it is bundle material once `CD.uses_witness` is a target.
    # With bundles_import_statements off (the default is on) that stays a clear error.
    with pytest.raises(C.CarveError, match=r'CD\.double_eq.*bundle.*CD\.doubleWitness'):
        C.make_plan(g, ['CD.uses_witness'], forced=['CD.double_eq'], cost=C.size_costs(g),
                    bundles_import_statements=False)
    # a target pulled into a bundle the same way gets the same error
    with pytest.raises(C.CarveError, match=r'CD\.double_eq.*bundle'):
        C.make_plan(g, ['CD.uses_witness', 'CD.double_eq'], cost=C.size_costs(g),
                    bundles_import_statements=False)


def _stmt_plan(g, **kw):
    return C.make_plan(g, ['CD.uses_witness', 'CD.main', 'CD.uses_sized'], forced=['CD.double_eq'],
                       budget=0.05, piece_size=10**6, bundle_budget=1.0, bundle_size=10**6,
                       cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='S',
                       chunker='schedule', **kw)


def test_a_forced_theorem_definitions_need_is_published_and_their_bundles_import_it(g, tmp_path):
    # prove2.me's /submit-definition may import `Theorems.Thm_…` (a definition built by
    # Classical.choose from AGT.brouwer_fixed_point published, 2026-10-18), so a theorem that
    # definitions need need not be re-proved inside a bundle: forced, it is published as a
    # statement and the bundles that need it import that statement
    p = _stmt_plan(g)
    assert 'CD.double_eq' in p['nodes']
    assert all('CD.double_eq' not in b['nodes'] for b in p['bundles'])
    wit = next(b for b in p['bundles'] if 'CD.doubleWitness' in b['nodes'])
    assert wit['statements'] == ['CD.double_eq']
    assert C.check_plan(g, p) == []
    # the order: the statement's own bundles, the statement, its proof, then the bundles importing
    # it (a bundle may import a theorem only once it is Proved: "Imported platform theorems must be
    # Proved at submission time", 2026-10-18)
    order = C.publish_order(p)
    wave = {x: i for i, w in enumerate(order['waves']) for x in w}
    st, pc = 'statement:CD.double_eq', 'piece:CD.double_eq'
    assert wave[st] < wave[pc] < wave['bundle:' + wit['name']]
    for b in p['stubs']['CD.double_eq']['bundles'] + p['pieces']['CD.double_eq']['bundles']:
        assert wave['bundle:' + b] < wave[pc]
        assert 'CD.double_eq' not in next(x for x in p['bundles'] if x['name'] == b).get('statements', ())
    assert pc in order['deps']['bundle:' + wit['name']]
    out = tmp_path / 'out'
    C.generate(g, p, str(out))
    bundle = (out / 'lib' / ('Def_%s.lean' % wit['name'])).read_text()
    assert 'import Theorems.Thm_CD_double_eq\n' in bundle
    for f in (out / 'lib').glob('Def_*.lean'):
        assert not re.search(r'^theorem double_eq\b', f.read_text(), re.M), f.name
    assert re.search(r'^theorem double_eq_oai\b', (out / 'solutions' / 'Sol_CD_double_eq.lean').read_text(), re.M)


def test_statement_groups_are_built_in_dependency_order():
    # q257 (triangular atomic certificate, 2026-11-11): forced `actualSchwartz_*` (fields of a structure
    # definition) and `tail_finite_column_bound` (which the operator definitions need) each got a pinned
    # group of what their statement and proof need, built in name order. actualSchwartz's group came
    # first and took the operators with everything below them, certificate data included, so
    # tail_finite_column_bound's proof needed data in a bundle downstream of the bundle importing
    # tail_finite_column_bound itself: "publish order: bundle:OAIQ257X005 depends on itself". A statement
    # whose group needs material that imports another statement goes after that statement.
    from types import SimpleNamespace as NS
    D = lambda *deps: NS(theorem=False, deps=set(deps))
    nodes = {'data': D(), 'op': D('kb', 'data'), 'pair': D('op'), 'other': D()}
    g = NS(nodes=nodes)
    B = {'data', 'op', 'pair', 'other'}
    needs = {'as': {'pair', 'data'}, 'kb': {'data'}, 'zz': {'other'}}
    assert C.statement_group_order(g, needs, B) == ['kb', 'as', 'zz']
    # no constraint: name order, as before
    assert C.statement_group_order(g, {'b': {'data'}, 'a': {'other'}}, B) == ['a', 'b']
    # a cycle (each needs material importing the other) keeps name order for the rest; plan reports it
    nodes2 = dict(nodes, op2=D('as'))
    assert C.statement_group_order(NS(nodes=nodes2), {'as': {'op'}, 'kb': {'op2'}}, B | {'op2'}) == ['as', 'kb']


def test_a_piece_needing_a_bundle_that_imports_its_statement_is_made_self_contained(g, tmp_path):
    # ZeroTemperatureSK (2026-10-18): a forced statement's piece imported the bundle that imports
    # that statement; the bundle waits for the statement to be Proved, the proof waits for the
    # bundle, and publishing deadlocks. Here the piece of CD.double_eq is made to import the
    # bundle importing it (as an instance or attribute root can pull it in).
    p = json.loads(json.dumps(_stmt_plan(g)))
    wit = next(b for b in p['bundles'] if 'CD.doubleWitness' in b['nodes'])
    pc = p['pieces']['CD.double_eq']
    pc['bundles'] = [wit['name']]
    assert any('CD.double_eq' in x and 'cycle' in x for x in C.check_plan(g, p))
    with pytest.raises(C.CarveError, match='depends on itself'):
        C.publish_order(p)
    # the carver resolves it: the piece keeps what its proof needs and imports only bundles that
    # come before the statement (its stub's), never one importing it
    q = C.resolve_piece_cycles(g, p)
    assert q == ['CD.double_eq']
    pc = p['pieces']['CD.double_eq']
    assert pc['selfcontained'] and wit['name'] not in pc['bundles']
    assert C.check_plan(g, p) == []
    order = C.publish_order(p)
    wave = {x: i for i, w in enumerate(order['waves']) for x in w}
    assert wave['piece:CD.double_eq'] < wave['bundle:' + wit['name']]
    out = tmp_path / 'out'
    C.generate(g, p, str(out), what=('pieces',), names=['CD.double_eq'])
    sol = (out / 'solutions' / 'Sol_CD_double_eq.lean').read_text()
    assert 'Def_%s' % wit['name'] not in sol and re.search(r'^theorem double_eq_oai\b', sol, re.M)
    # make_plan never returns such a cycle
    assert C.resolve_piece_cycles(g, _stmt_plan(g)) == []


def test_a_self_contained_piece_imports_the_safe_bundles_its_kept_roots_need():
    # GRHLean (2026-11-27): a self-contained piece kept an instance (an extra root, for typeclass search)
    # whose dependency sat in the bundle of a safe statement the piece did not import; check_plan said
    # "needs …, neither kept, imported nor in its bundles". The piece now imports that bundle too.
    from types import SimpleNamespace as NS
    N = lambda *deps: NS(deps=set(deps), sorry=False, size=1)
    nodes = {'t': N('w'), 'w': N(), 'inst': N('d'), 'd': N(), 'u': N(), 'own': N()}

    class G:
        def __init__(self):
            self.nodes = nodes

        def closure(self, roots, stop=()):
            out, todo = set(), list(roots)
            while todo:
                k = todo.pop()
                if k in out:
                    continue
                out.add(k)
                if k not in stop or k in roots:
                    todo += nodes[k].deps
            return out

        def extra_roots(self, keep, stop, skip=(), before=False, quiet=()):
            return {'inst'} if 'inst' not in keep else set()
    plan = {'bundles': [{'name': 'B0', 'nodes': ['own'], 'imports': []},
                        {'name': 'B1', 'nodes': ['d'], 'imports': []},
                        {'name': 'B2', 'nodes': ['w'], 'imports': [], 'statements': ['t']}],
            'nodes': ['t', 'u'],
            'stubs': {'t': {'bundles': ['B0']}, 'u': {'bundles': ['B1']}},
            'pieces': {'t': {'keep': ['t'], 'imports': [], 'bundles': ['B2'], 'size': 1},
                       'u': {'keep': ['u'], 'imports': [], 'bundles': ['B1'], 'size': 1}}}
    assert C.resolve_piece_cycles(G(), plan) == ['t']
    pc = plan['pieces']['t']
    assert 'inst' in pc['keep'] and 'w' in pc['keep']
    assert 'B1' in pc['bundles'] and 'B2' not in pc['bundles']


def test_a_piece_a_bundle_waits_for_through_another_statement_is_a_cycle():
    # GRHLean (2026-11-27): bundle B1 imports statement s, whose piece imports statement t; t's piece
    # imports B2, which imports B1. B1 waits for t's piece through s (publish_order), so t's piece is
    # in a cycle that piece_cycles did not report, and `names` stopped on "depends on itself".
    plan = {'bundles': [{'name': 'B0', 'nodes': ['a'], 'imports': []},
                        {'name': 'B1', 'nodes': ['b'], 'imports': ['B0'], 'statements': ['s']},
                        {'name': 'B2', 'nodes': ['c'], 'imports': ['B1']}],
            'nodes': ['s', 't'],
            'stubs': {'s': {'bundles': ['B0']}, 't': {'bundles': ['B0']}},
            'pieces': {'s': {'keep': ['s'], 'imports': ['t'], 'bundles': ['B0']},
                       't': {'keep': ['t'], 'imports': [], 'bundles': ['B2']}}}
    with pytest.raises(C.CarveError, match='depends on itself'):
        C.publish_order(plan)
    assert ('t', 'B1') in C.piece_cycles(plan)


def test_a_cycle_through_another_piece_and_its_bundle_is_a_piece_cycle():
    # GRHLean (2026-11-27): piece formEnd_ext imported bundle 199, which imports statement lineMultiplier,
    # whose piece imported bundle 156, which imports statement formEnd_ext
    plan = {'bundles': [{'name': 'B0', 'nodes': ['a'], 'imports': []},
                        {'name': 'B1', 'nodes': ['b'], 'imports': ['B0'], 'statements': ['t']},
                        {'name': 'B2', 'nodes': ['c'], 'imports': ['B0'], 'statements': ['s']}],
            'nodes': ['s', 't'],
            'stubs': {'s': {'bundles': ['B0']}, 't': {'bundles': ['B0']}},
            'pieces': {'s': {'keep': ['s'], 'imports': [], 'bundles': ['B1']},
                       't': {'keep': ['t'], 'imports': [], 'bundles': ['B2']}}}
    with pytest.raises(C.CarveError, match='depends on itself'):
        C.publish_order(plan)
    cyc = C.piece_cycles(plan)
    assert ('t', 'B2') in cyc and ('s', 'B1') in cyc
    pos, bimp, _ = C._plan_index(plan)
    assert {plan['bundles'][i]['name'] for i in C._needs_piece(plan, bimp, 't')} == {'B1', 'B2'}


def test_every_statement_that_cannot_be_published_is_named_at_once():
    # q895 (2026-12-25): `plan` left them out one at a time, a whole make_plan for each. Here the
    # statements of t and u use bundles importing t and u; v's piece only needs resolving.
    from types import SimpleNamespace as NS
    nodes = {k: NS(deps=set(), sorry=False, size=1) for k in ['a', 'b', 'c', 'd', 't', 'u', 'v']}

    class G:
        def __init__(self):
            self.nodes = nodes

        def closure(self, roots, stop=()):
            return set(roots)

        def extra_roots(self, keep, stop, skip=(), before=False, quiet=()):
            return set()
    B = lambda n, k, *st: {'name': n, 'nodes': [k], 'imports': [], 'statements': list(st)}
    piece = lambda n, b: {'keep': [n], 'imports': [], 'bundles': [b], 'size': 1}
    plan = {'bundles': [B('B0', 'a'), B('B1', 'b', 't'), B('B2', 'c', 'u'), B('B3', 'd', 'v')],
            'nodes': ['t', 'u', 'v'],
            'stubs': {'t': {'bundles': ['B1']}, 'u': {'bundles': ['B2']}, 'v': {'bundles': ['B0']}},
            'pieces': {'t': piece('t', 'B1'), 'u': piece('u', 'B2'), 'v': piece('v', 'B3')}}
    with pytest.raises(C.Unpublishable, match='t cannot be published: its statement needs bundles that wait') as e:
        C.resolve_piece_cycles(G(), plan)
    assert e.value.names == ['t', 'u']
    assert plan['pieces']['v']['bundles'] == ['B0']


def test_an_external_attributed_declaration_is_never_kept_by_a_piece(g):
    # DiamondDistortion (2026-10-19): the published bundle's `@[reducible] def Edge` was an
    # external definition, yet the extra roots (instances and attributed declarations whose
    # dependencies are present) put the port's copy back into the piece: "already declared"
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='CDB', external_defs={'CD.Space.size_eq': 'Definitions.Def_X'})
    assert not any('CD.Space.size_eq' in pc['keep'] for pc in p['pieces'].values())
    assert not any('CD.Space.size_eq' in b['nodes'] for b in p['bundles'])
    assert C.check_plan(g, p) == []


def test_split_keeps_the_statements_a_bundle_imports(g):
    p = _stmt_plan(g)
    wit = next(b for b in p['bundles'] if 'CD.doubleWitness' in b['nodes'])
    q = C.split_bundles(g, p, [wit['name']], C.size_costs(g, bytes_per_second=10000), 0.002)
    parts = [b for b in q['bundles'] if 'CD.doubleWitness' in b['nodes']]
    assert parts and parts[0].get('statements') == ['CD.double_eq']
    assert C.check_plan(g, q) == []


@pytest.mark.lean
def test_bundles_importing_a_statement_compile_and_show_its_sorry(g, tmp_path):
    # sorry-safe locally: a bundle member resting on the imported statement shows sorryAx, as a
    # piece importing a statement does
    p = _stmt_plan(g)
    _compile_in_publish_order(g, p, tmp_path)
    wit = next(b for b in p['bundles'] if 'CD.doubleWitness' in b['nodes'])
    chk = tmp_path / 'Axioms.lean'
    chk.write_text('import Definitions.Def_%s\n#print axioms CD.doubleWitness\n' % wit['name'])
    assert 'sorryAx' in C.compile_file(str(chk), None, str(tmp_path / 'olean'))


def test_sorry_never_reaches_a_bundle_or_piece(g, plan):
    # Erdős 3 B022 ("declaration uses `sorry`"): a port's stubbed proof leaked into a bundle
    assert g.nodes['CD.sorried'].sorry and not g.nodes['CD.double'].sorry
    assert plan['sorry'] == [] and C.check_plan(g, plan) == []
    bad = C.make_plan(g, ['CD.uses_sorry'], cost=C.size_costs(g), bundle_prefix='X')
    assert 'CD.sorried' in bad['sorry']
    probs = C.check_plan(g, bad)
    assert any('CD.sorried uses sorry' in p for p in probs)
    b = next(b['name'] for b in bad['bundles'] if 'CD.sorried' in b['nodes'])
    with pytest.raises(C.CarveError, match='sorry'):
        C.gen_bundle(g, bad, b)


def test_check_plan_reports_bundle_import_cycles_as_cycles(g):
    # UniversalFInfinity (2026-10-18): a hand-pinned bundle missed one dependency, so it and a
    # later bundle needed each other; the imports were silently reduced away and the check only
    # said "needs … from bundle …, not imported". A cycle can never be published: say so.
    plan = {'bundles': [{'name': 'Y0', 'nodes': ['CD.Space.size'], 'imports': []},
                        {'name': 'Y1', 'nodes': ['CD.Space', 'CD.Space.size_eq'], 'imports': []}],
            'nodes': [], 'pieces': {}, 'stubs': {}}
    probs = C.check_plan(g, plan)
    cyc = [p for p in probs if 'cycle' in p]
    assert len(cyc) == 1
    assert 'Y0' in cyc[0] and 'Y1' in cyc[0]
    # the witnesses: which member needs which declaration across the cycle
    assert 'CD.Space.size' in cyc[0] and 'CD.Space.size_eq' in cyc[0]
    # an acyclic plan reports none
    plan['bundles'] = [{'name': 'Y0', 'nodes': ['CD.Space'], 'imports': []},
                       {'name': 'Y1', 'nodes': ['CD.Space.size', 'CD.Space.size_eq'], 'imports': ['Y0']}]
    assert not [p for p in C.check_plan(g, plan) if 'cycle' in p]


def _pinned_plan(g, pinned, targets=('CD.main', 'CD.size_zero')):
    return C.make_plan(g, list(targets), forced=['CD.size_zero'], budget=0.05, piece_size=10**6,
                       bundle_budget=1.0, bundle_size=10**6,
                       cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='P',
                       chunker='schedule', pinned=pinned)


def test_pinned_definitions_get_their_own_small_bundle_closed_under_dependencies(g):
    # UniversalFInfinity (2026-10-18): named statements (Higman, Whitehead, Milnor) should import a
    # few definitions, not the 850-declaration bundle the scheduler put them in; the split pinned
    # them by hand through `frozen`, and a missed dependency made an import cycle.
    p = _pinned_plan(g, {'space': ['CD.Space.size']})
    first = p['bundles'][0]
    # the pinned group is the first bundle, closed under dependencies (CD.Space came in itself)
    assert first['name'] == 'P000' and set(first['nodes']) == {'CD.Space', 'CD.Space.size'}
    assert first['imports'] == []
    assert C.check_plan(g, p) == []
    # a statement using only pinned definitions imports only the pinned bundle
    assert p['stubs']['CD.size_zero']['bundles'] == ['P000']
    # nothing pinned twice; later groups take what earlier ones left
    p2 = _pinned_plan(g, [['CD.Space'], ['CD.Space.size', 'CD.Space.coord']])
    assert p2['bundles'][0]['nodes'] == ['CD.Space']
    # Space.coord's module sees the rfl simp lemma Space.size_eq, which simp may use silently: the
    # closure takes implicit dependencies too
    assert set(p2['bundles'][1]['nodes']) == {'CD.Space.size', 'CD.Space.coord', 'CD.Space.size_eq'}
    assert p2['bundles'][1]['imports'] == ['P000']
    assert C.check_plan(g, p2) == []


def test_an_oversize_pinned_group_is_cut_into_bundles_of_the_size_limit(g):
    # PlanarPacking q153 (2026-11-03): a forced fact's proof needed 92,000 table definitions, which
    # pinning kept as one 60 MB bundle (prove2.me refuses over 1 MiB; `gen` stopped "OVER 1 MiB").
    # A group over bundle_size or bundle_budget is cut like any bundle material, in dependency order.
    pin = {'a': ['CD.Space.size', 'CD.Space.coord']}
    p = C.make_plan(g, ['CD.main', 'CD.size_zero'], forced=['CD.size_zero'], budget=0.05, piece_size=10**6,
                    bundle_budget=1.0, bundle_size=150, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='P', chunker='schedule', pinned=pin)
    held = {'CD.Space', 'CD.Space.size', 'CD.Space.coord', 'CD.Space.size_eq'}
    parts = [b for b in p['bundles'] if held & set(b['nodes'])]
    assert len(parts) >= 2 and held == {n for b in parts for n in b['nodes']}
    assert all(sum(g.nodes[n].size for n in b['nodes']) <= 150 for b in parts)
    assert C.check_plan(g, p) == []


def test_a_pinned_group_frozen_bundles_already_hold_makes_no_bundle(g):
    # q153 PlanarPacking re-plan (2026-11-06): every pinned group was in a published (frozen) bundle,
    # and each still became a bundle, empty: 17 refused "definition is required and must be a
    # non-empty string"
    pin = {'space': ['CD.Space.size']}
    p = _pinned_plan(g, pin)
    names = [b['name'] for b in p['bundles']]
    p2 = C.make_plan(g, ['CD.main', 'CD.size_zero'], forced=['CD.size_zero'], budget=0.05, piece_size=10**6,
                     bundle_budget=1.0, bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                     bundle_prefix='P', chunker='schedule', pinned=pin, frozen=(p, names))
    assert all(b['nodes'] for b in p2['bundles'])
    assert [b['name'] for b in p2['bundles']] == names
    assert C.check_plan(g, p2) == []


def _whole_plan(g):
    # a large budget: no promotion, so CD.main's piece keeps every lemma its proof needs
    return C.make_plan(g, TARGETS, budget=100, piece_size=10**6, bundle_budget=0.01, bundle_size=10**6,
                       cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='CDB', chunker='schedule')


def test_split_piece_promotes_inside_one_piece_and_leaves_the_rest_of_the_plan_alone(g):
    # dbenbenn 2026-11-06: q153's four slow pieces were split by a frozen global re-plan, which changed
    # ~2,000 other pieces' text (a day of measuring); a person would split the one piece
    P = _whole_plan(g)
    cost = C.size_costs(g, bytes_per_second=10000)
    Q, new = C.split_piece(g, P, 'CD.main', P['pieces']['CD.main']['cost'] / 2, cost)
    assert new and set(Q['nodes']) == set(P['nodes']) | set(new)
    assert Q['bundles'] == P['bundles']
    for n in P['pieces']:
        if n != 'CD.main':
            assert Q['pieces'][n] == P['pieces'][n] and Q['stubs'][n] == P['stubs'][n]
    assert set(new) <= set(Q['pieces']['CD.main']['imports'])
    assert Q['pieces']['CD.main']['cost'] < P['pieces']['CD.main']['cost']
    assert not set(new) & set(Q['pieces']['CD.main']['keep'])
    assert all(set(Q['pieces'][m]['keep']) < set(P['pieces']['CD.main']['keep']) for m in new)
    assert C.check_plan(g, Q) == [] and C.piece_cycles(Q) == []


def test_rekeep_makes_pieces_import_the_statements_they_kept_copies_of(g):
    # q259 2026-11-17: a lemma promoted after the pieces were built (split_piece promotes inside one piece) was
    # still proved as a private copy by every other piece keeping it (7,710 of 8,767 unsent pieces there).
    # rekeep_pieces re-derives pieces against the current statements, promoting nothing, and changes only
    # those that shrink.
    g = copy.deepcopy(g)
    for t in TARGETS:
        g.nodes[t].deps.add('CD.simpA')                            # their `simp` uses it: a recorded use
    P = _whole_plan(g)
    cost = C.size_costs(g, bytes_per_second=10000)
    k = 'CD.simpA'                                   # kept by all three pieces
    keeping = {n for n, p in P['pieces'].items() if k in p['keep'] and n != k}
    assert len(keeping) == 3
    Q = json.loads(json.dumps(P))
    kit = C._PieceKit(g, Q, cost, 'schedule')        # promoted late, as a split does: the others keep their copies
    kit.nodes.add(k)
    Q['nodes'] = sorted(kit.nodes)
    Q['pieces'][k], Q['stubs'][k] = kit.record(k), kit.stub(k)
    assert C.check_plan(g, Q) == []
    R, changed = C.rekeep_pieces(g, Q, list(Q['pieces']), cost, 'schedule')
    assert set(changed) == keeping
    for m in changed:
        assert k not in R['pieces'][m]['keep'] and k in R['pieces'][m]['imports']
        assert R['pieces'][m]['cost'] <= Q['pieces'][m]['cost']
    assert R['pieces'][k] == Q['pieces'][k]
    assert R['nodes'] == Q['nodes'] and R['bundles'] == Q['bundles'] and R['stubs'] == Q['stubs']
    assert C.check_plan(g, R) == [] and C.piece_cycles(R) == []
    assert C.rekeep_pieces(g, R, list(R['pieces']), cost, 'schedule')[1] == []      # idempotent
    # only the pieces asked about change
    assert C.rekeep_pieces(g, Q, sorted(keeping)[:1], cost, 'schedule')[1] == sorted(keeping)[:1]


def test_an_instance_command_is_never_a_statement(g):
    # q241 (2026-11-10): the plan promoted `instance poly_forms : PolyTime forms` (an instance of a Prop
    # class is a theorem), measuring passed, and `prose` failed late with "no theorem in the stub"; q240's
    # automatic split of a slow piece promoted a `CompleteSpace` instance the same way. A statement stub must
    # be a `theorem`, so the plan and split-piece never promote an `instance` command, and one forced or
    # targeted is refused at plan time, saying how to make it a theorem.
    i = 'CD.LI.instPropCOfNatNat'                     # `local instance : PropC 3`, a theorem
    assert g.nodes[i].theorem
    cost = dict(C.size_costs(g, bytes_per_second=10000), **{i: 1.0})
    kw = dict(budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6, cost=cost, bundle_prefix='PI')
    p = C.make_plan(g, ['CD.LI.uses_propc_a'], **kw)
    assert i not in p['nodes'] and i in p['pieces']['CD.LI.uses_propc_a']['keep']
    q = C.make_plan(g, ['CD.LI.uses_propc_a'], **dict(kw, budget=100))
    with pytest.raises(C.CarveError, match='nothing in its piece'):
        C.split_piece(g, q, 'CD.LI.uses_propc_a', 0.0, cost)
    for kind in ('forced', 'targets'):
        args = (['CD.LI.uses_propc_a'], [i]) if kind == 'forced' else ([i], [])
        with pytest.raises(C.CarveError, match=r'instance.*@\[instance\] theorem'):
            C.make_plan(g, *args, **kw)
    # a global one too (`instance instPosFive : Pos 5`)
    with pytest.raises(C.CarveError, match=r'CD\.Co\.instPosFive.*instance'):
        C.make_plan(g, ['CD.Co.var_user'], ['CD.Co.instPosFive'], **kw)


def test_split_piece_refuses_a_piece_with_nothing_to_promote(g):
    P = _whole_plan(g)
    cost = C.size_costs(g, bytes_per_second=10000)
    small = min(P['pieces'], key=lambda n: len(P['pieces'][n]['keep']))
    with pytest.raises(C.CarveError, match='nothing in its piece'):
        C.split_piece(g, P, small, 0.0, cost, exclude=P['pieces'][small]['keep'])


@pytest.mark.lean
def test_a_split_piece_compiles(g, tmp_path):
    P = _whole_plan(g)
    Q, _ = C.split_piece(g, P, 'CD.main', P['pieces']['CD.main']['cost'] / 2,
                         C.size_costs(g, bytes_per_second=10000))
    _compile_in_publish_order(g, Q, tmp_path)


def test_an_oversize_pinned_group_is_cut_with_the_plans_own_chunker(g, monkeypatch):
    # q153 (2026-11-07): the 92,000-table pinned group was cut by the scheduler even in a `closure` plan, and
    # its mixed bundles left ~1,400 proofs importing 300+ MB; cut by need, 100 did
    seen = []
    real = C.chunk_bundles_closure
    monkeypatch.setattr(C, 'chunk_bundles_closure', lambda *a, **k: seen.append(len(a[1])) or real(*a, **k))
    pin = {'a': ['CD.Space.size', 'CD.Space.coord']}
    p = C.make_plan(g, ['CD.main', 'CD.size_zero'], forced=['CD.size_zero'], budget=0.05, piece_size=10**6,
                    bundle_budget=1.0, bundle_size=150, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='P', chunker='closure', pinned=pin)
    assert seen and seen[0] == 4            # the pinned group's four declarations went through the closure chunker
    assert C.check_plan(g, p) == []


def test_pinning_refuses_what_is_not_bundle_material(g):
    with pytest.raises(C.CarveError, match='CD.double_succ'):
        _pinned_plan(g, [['CD.double_succ']])
    with pytest.raises(C.CarveError, match='CD.nonexistent'):
        _pinned_plan(g, [['CD.nonexistent']])


def _local_inst_plan():
    # the named local instance cdLocalInst stays out of every bundle, so both the statement and its
    # solution emit it again; the solution keeps only the statement's own declaration
    t = 'CD.uses_local_inst'
    return t, {'bundles': [{'name': 'L0', 'nodes': ['CD.Wide', 'CD.Aux.auxOnly'], 'imports': []}],
               'nodes': [t], 'external_defs': {}, 'external': [],
               'stubs': {t: {'bundles': ['L0']}},
               'pieces': {t: {'keep': [t], 'imports': [], 'bundles': ['L0']}}}


def test_statement_and_solution_never_declare_the_same_local_instance(g):
    # UniversalFInfinity Milnor.contractible (2026-10-18): the statement and its solution kept the
    # same declarations, so both re-emitted `local instance …_r461751_1` under one name, and the
    # verifier's file (solution, then the statement) said "has already been declared"
    from p2mlib import localcheck as L
    t, plan = _local_inst_plan()
    stub, sol = C.gen_stub(g, plan, t), C.gen_piece(g, plan, t)
    pre = ''.join(l + '\n' for l in stub.split('\n') if l.startswith('import '))
    body = '\n'.join(l for l in stub.split('\n') if not l.startswith('import '))
    chk = L.server_check_text(sol, pre, body, t)
    names = re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?local instance (?:\([^)]*\)\s*)?([^\s:({\[]+)', chk, re.M)
    assert names and len(names) == len(set(names)), names
    # and the statement still has its instance (its binders may need it)
    assert re.search(r'local instance cdLocalInst_r', stub)


@pytest.mark.lean
def test_statement_and_solution_compile_together_in_the_verifiers_form(g, tmp_path):
    from p2mlib import localcheck as L
    t, plan = _local_inst_plan()
    out = str(tmp_path / 'out')
    C.generate(g, plan, out)
    olean = str(tmp_path / 'olean')
    C.compile_file(os.path.join(out, 'lib', 'Def_L0.lean'), 'Definitions.Def_L0', olean)
    stub = open(os.path.join(out, 'lib', 'Thm_%s.lean' % C.slug(t))).read()
    C.compile_file(os.path.join(out, 'lib', 'Thm_%s.lean' % C.slug(t)), 'Theorems.Thm_' + C.slug(t), olean)
    sol = open(os.path.join(out, 'solutions', 'Sol_%s.lean' % C.slug(t))).read()
    pre = ''.join(l + '\n' for l in stub.split('\n') if l.startswith('import '))
    body = '\n'.join(l for l in stub.split('\n') if not l.startswith('import '))
    chk = tmp_path / 'Chk.lean'
    chk.write_text(L.server_check_text(sol, pre, body, t))
    C.compile_file(str(chk), None, olean)


def _kept_here_plan(g):
    return C.make_plan(g, ['CD.uses_keptHere'], budget=100, piece_size=10**6, bundle_budget=100,
                       bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                       bundle_prefix='N', chunker='schedule')


def test_a_local_notation_with_nothing_kept_after_it_goes_with_its_variable(g):
    # UniversalFInfinity B005 (2026-10-18): `local notation "hf" => (Fact.out : Function.Injective
    # f)` stayed for a local instance using it that was never emitted again, while `variable (f :
    # …)` went (nothing kept followed): "Unknown identifier `f` at quotation precheck". A local
    # notation with no kept declaration after it in its scope serves nothing, as a variable.
    p = _kept_here_plan(g)
    txt = C.gen_bundle(g, p, p['bundles'][0]['name'])
    assert 'def keptHere' in txt
    assert '"XW"' not in txt and 'variable (x : Wide)' not in txt


@pytest.mark.lean
def test_a_dropped_variables_notation_does_not_break_the_bundle(g, tmp_path):
    _compile_in_publish_order(g, _kept_here_plan(g), tmp_path)


def test_publish_order_puts_statements_after_bundles_and_pieces_last(plan):
    order = C.publish_order(plan, external=['CD.main'])
    wave = {x: i for i, w in enumerate(order['waves']) for x in w}
    assert 'statement:CD.main' not in wave             # published by someone else
    for n, st in plan['stubs'].items():
        if n == 'CD.main':
            continue
        for b in st['bundles']:
            assert wave['bundle:' + b] < wave['statement:' + n]
    for n, p in plan['pieces'].items():
        for i in p['imports']:
            assert wave['statement:' + i] < wave['piece:' + n]


# ---------------------------------------------------------------- carving

def carve(g, keep, have=(), **kw):
    keep = set(keep)
    have = {C.pubname(c) for k in keep | set(have) for c in g.nodes[k].names}
    return C.Carver(g).carve(keep, have, **kw)


def test_multiline_variable_include_and_omit_lose_a_dropped_binder(g):
    # `variable (A …)\n  (n …)\n  (hx : Aux.auxOnly = 1)` with Aux.auxOnly gone: only the hx group
    # goes; `include hx` goes; the two-line `omit\n  hx in` head of a kept theorem goes whole
    txt = carve(g, {'CD.size_zero', 'CD.double_succ', '_private.CarveDev.Mid.0.CD.helper',
                    'CD.double_eq'}, {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.Space.size_eq'})
    assert 'hx' not in txt and 'auxOnly' not in txt
    assert re.search(r'variable \(A : Space\)\s+\(n : Nat\)', txt)
    assert 'omit' not in txt and 'include' not in txt
    assert 'theorem size_zero : A.size = 0 := by simp' in txt


def test_empty_namespace_block_goes_with_its_notation_and_attributes(g):
    txt = carve(g, {'CD.double_eq'}, {'CD.double'})
    assert 'CD.Aux' not in txt and 'AUX' not in txt and 'attribute' not in txt
    assert 'theorem double_eq' in txt


def test_ranges_stop_at_the_next_declaration(g):
    # `def Space.size` (with its doc comment) sits on the line before `@[simp] theorem
    # Space.size_eq`: dropping one must leave the other whole, attribute and all
    txt = carve(g, {'CD.Space.size_eq'}, {'CD.Space', 'CD.Space.size'})
    assert '@[simp] theorem Space.size_eq (A : Space) : A.size = 0 := rfl' in txt
    assert 'def Space.size' not in txt and 'always zero' not in txt
    txt2 = carve(g, {'CD.Space.size'}, {'CD.Space'})
    assert 'def Space.size (_A : Space) : Nat := 0' in txt2 and 'size_eq' not in txt2


def test_children_of_an_available_declaration_are_not_redeclared(g):
    txt = carve(g, {'CD.Space.size'}, {'CD.Space'})
    assert 'structure Space' not in txt and 'carrier' not in txt


def test_missing_trailing_newline_does_not_merge_names(g):
    # Base.lean ends in `end CD.Aux` with no newline; Mid's section follows it
    txt = carve(g, {'CD.Aux.aux_eq', 'CD.uses_hx'}, {'CD.Aux.auxOnly'})
    assert 'end CD.Aux\n' in txt and 'Auxend' not in txt and 'Auxsection' not in txt


def test_local_notation_with_a_gone_identifier_is_dropped(g):
    # Mid's `local notation "DE" => double_eq`, double_eq not kept: the notation goes (Lean would
    # answer "Unknown identifier at quotation precheck")
    txt = carve(g, {'CD.uses_hx'}, {'CD.Aux.auxOnly'})
    assert '"DE"' not in txt
    txt2 = carve(g, {'CD.double_zero', 'CD.double_eq'}, {'CD.double'})
    assert 'local notation "DE" => double_eq' in txt2


def test_open_of_a_dead_namespace_is_dropped(g):
    # Erdős 3 B007 ("unknown namespace `_root_.OAI.Set`"): Top's `open Aux` and
    # `open _root_.CD.Aux in` name CD.Aux, which nothing kept or available populates
    keep = {'CD.main', '_private.CarveDev.Top.0.CD.helper'}
    have = {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.List.headOr', 'CD.size_zero',
            'CD.double_succ', 'CD.List.headOr_nil'}
    txt = carve(g, keep, have)
    assert 'open Aux' not in txt and 'CD.Aux' not in txt
    txt2 = carve(g, {'CD.top_aux'}, {'CD.Aux.auxOnly', 'CD.Aux.aux_eq'})
    assert 'open Aux' in txt2 and 'open _root_.CD.Aux in' in txt2


def test_open_that_would_see_a_later_module_namespace_is_pinned_to_root(g):
    # Alt (namespace CD.List) comes before Mid in the carved file, but Mid never imported Alt:
    # its `open List` meant only `_root_.List`, and must keep meaning that
    txt = carve(g, {'CD.List.headOr', 'CD.double_zero', 'CD.double_eq'}, {'CD.double'})
    assert txt.index('-- module CarveDev.Alt') < txt.index('-- module CarveDev.Mid')
    assert 'open _root_.List' in txt
    # without Alt in the file it is rooted too: CD.List exists in the project, and a statement is
    # read after its solution, which may declare it (Erdős 3 v2, `open MvPolynomial`)
    txt2 = carve(g, {'CD.double_zero', 'CD.double_eq'}, {'CD.double'})
    assert 'open _root_.List' in txt2


def test_macro_commands_are_refused(g):
    with pytest.raises(C.CarveError, match='macro'):
        carve(g, {'CD.Mac.useMac'})


def test_examples_and_diagnostics_are_dropped(g):
    txt = carve(g, {'CD.double_succ', 'CD.double_eq', '_private.CarveDev.Mid.0.CD.helper'},
                {'CD.double'})
    assert 'example' not in txt and '#check' not in txt


def test_private_collisions_are_renamed_consistently(g):
    keep = {'CD.main', '_private.CarveDev.Top.0.CD.helper', 'CD.double_succ',
            '_private.CarveDev.Mid.0.CD.helper', 'CD.double_eq', 'CD.size_zero', 'CD.Space.size_eq'}
    have = {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.List.headOr', 'CD.List.headOr_nil'}
    txt = carve(g, keep, have, rename=C.collision_renames(g))
    assert 'private theorem helper_p0 : True' in txt and 'private theorem helper_p1 : 1 = 1' in txt
    assert txt.count('have := helper_p0') == 1 and txt.count('have := helper_p1') == 1


def test_deprivatize_for_bundles(g):
    txt = carve(g, {'_private.CarveDev.Mid.0.CD.helper'}, deprivatize=True)
    assert 'private' not in txt and 'theorem helper : True' in txt


def test_universes_stay_in_their_module_section(g, plan):
    # Base, Mid and Top each declare `universe u`; each module is its own section, where a level
    # may be declared again, and `solution` names the target's levels explicitly
    txt = C.gen_piece(g, plan, 'CD.top_pick')
    assert txt.count('universe u\n') == len(re.findall('^-- module ', txt, re.M))
    assert txt.rstrip().endswith(
        'theorem solution.{u} : type_of% @CD.top_pick_oai.{u} := @CD.top_pick_oai.{u}')


# ---------------------------------------------------------------- generated files

def test_stub_is_the_statement_in_its_context(g, plan):
    n = next(x for x in plan['nodes'] if x == 'CD.size_zero') if 'CD.size_zero' in plan['nodes'] \
        else 'CD.main'
    txt = C.gen_stub(g, plan, n)
    assert re.search(r'^import Definitions\.Def_CDB\d+', txt, re.M)
    assert txt.rstrip().endswith('end CD\nend')
    assert ':= by\n  sorry' in txt and 'rw [' not in txt and 'simp' not in txt.split('theorem', 1)[1]
    assert '/--' not in txt


def test_piece_renames_the_target_and_ends_with_solution(g, plan):
    txt = C.gen_piece(g, plan, 'CD.main')
    assert re.search(r'^theorem main_oai \(A : Space\)', txt, re.M)
    assert txt.rstrip().endswith('theorem solution : type_of% @CD.main_oai := @CD.main_oai')
    for i in plan['pieces']['CD.main']['imports']:
        assert 'import Theorems.Thm_%s\n' % C.slug(i) in txt
    assert 'theorem main ' not in txt


def test_generated_sizes_are_reported(g, plan, tmp_path):
    report = C.generate(g, plan, str(tmp_path))
    assert report['over_cap'] == []
    for f in report['files']:
        if '/lib/Def_' in f or '/solutions/' in f:
            assert 'sorry' not in open(f).read(), f
    files = {os.path.relpath(p, tmp_path) for p in report['files']}
    assert {'lib/Def_%s.lean' % b['name'] for b in plan['bundles']} <= files
    assert 'solutions/Sol_CD_main.lean' in files and 'lib/Thm_CD_top_aux.lean' in files


def test_cost_from_build_log():
    log = ('✔ [3/9] Built CarveDev.Base (1.5s)\n⚠ [4/9] Built CarveDev.Mid (820ms)\n'
           'info: something else\n')
    assert C.parse_build_log(log) == {'CarveDev.Base': 1.5, 'CarveDev.Mid': 0.82}


# ---------------------------------------------------------------- with Lean

@pytest.mark.lean
def test_tools_reproduce_the_recordings(tmp_path):
    from record_fixtures import CARVE_ROOTS
    rec = C.record_fixture(FIX, 'CarveDev', CARVE_ROOTS, str(tmp_path / 'olean'), str(tmp_path / 'rec'))
    for rel in rec:
        new = open(os.path.join(tmp_path, 'rec', rel), encoding='utf-8').read()
        old = open(os.path.join(FIX, rel), encoding='utf-8').read()
        assert new == old, rel


@pytest.mark.lean
def test_generated_files_compile_in_publish_order(g, plan, tmp_path):
    _compile_in_publish_order(g, plan, tmp_path)


@pytest.mark.lean
def test_scoped_notations_and_silent_simp_lemmas_compile(g, tmp_path):
    # one-declaration bundles: a scoped notation and an rfl simp lemma land apart from their users
    p = C.make_plan(g, ['CD.uses_scoped', 'CD.uses_sized'], budget=0.05, piece_size=10**6,
                    bundle_budget=0.0001, bundle_size=10**6,
                    cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='N',
                    chunker='schedule')
    _compile_in_publish_order(g, p, tmp_path)


@pytest.mark.lean
def test_pinned_bundles_compile(g, tmp_path):
    # a pinned bundle carries everything its members need: it compiles on its own, first
    _compile_in_publish_order(g, _pinned_plan(g, [['CD.Space'], ['CD.Space.size', 'CD.Space.coord']]), tmp_path)


def _compile_in_publish_order(g, plan, tmp_path, **gen):
    out = str(tmp_path / 'out')
    C.generate(g, plan, out, **gen)
    olean = str(tmp_path / 'olean')
    # the platform's view: Definitions.Def_*, Theorems.Thm_*, and each solution on its own
    order = C.publish_order(plan)
    for wave in order['waves']:
        for item in wave:
            kind, name = item.split(':', 1)
            if kind == 'bundle':
                C.compile_file(os.path.join(out, 'lib', 'Def_%s.lean' % name),
                               'Definitions.Def_' + name, olean)
            elif kind == 'statement':
                C.compile_file(os.path.join(out, 'lib', 'Thm_%s.lean' % C.slug(name)),
                               'Theorems.Thm_' + C.slug(name), olean)
            else:
                mod = 'Solutions.Sol_' + C.slug(name)
                C.compile_file(os.path.join(out, 'solutions', 'Sol_%s.lean' % C.slug(name)), mod, olean)
                # the verifier's check (p2mlib.localcheck): the solution, then the published
                # statement in the same file, then `theorem _check : type_of% @T := @solution`
                from p2mlib import localcheck
                stub = open(os.path.join(out, 'lib', 'Thm_%s.lean' % C.slug(name)), encoding='utf-8').read()
                sol = open(os.path.join(out, 'solutions', 'Sol_%s.lean' % C.slug(name)), encoding='utf-8').read()
                pre = ''.join(l + '\n' for l in stub.split('\n') if l.startswith('import '))
                stmt = '\n'.join(l for l in stub.split('\n') if not l.startswith('import '))
                chk = tmp_path / ('Chk_%s.lean' % C.slug(name))
                chk.write_text(localcheck.server_check_text(sol, pre, stmt, name))
                C.compile_file(str(chk), None, olean)


def test_command_line_plan_gen_order(tmp_path):
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    cfg.write_text(json.dumps({'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'],
                               'targets': TARGETS, 'external': ['CD.main'], 'work': str(work),
                               'out': str(tmp_path / 'out'), 'bundle_prefix': 'CDB',
                               'budget': 0.05, 'bundle_budget': 0.005, 'bytes_per_second': 10000}))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')

    def run(*a):
        r = subprocess.run([sys.executable, script] + list(a), capture_output=True, text=True)
        assert r.returncode == 0, r.stdout + r.stderr
        return r.stdout
    out = run('plan', str(cfg))
    assert 'bundles' in out and 'PROBLEM' not in out
    assert re.search(r'members need [\d.]+ s\): fits$', out, re.M), out     # each chain's verdict (q154)
    chk = run('check', str(cfg))
    assert 'plan OK' in chk and 'heaviest bundle import chains' in chk
    run('gen', str(cfg))
    assert (tmp_path / 'out' / 'solutions' / 'Sol_CD_main.lean').exists()
    assert not (tmp_path / 'out' / 'lib' / 'Thm_CD_main.lean').exists()      # external
    waves = run('order', str(cfg))
    assert waves.startswith('wave 0') and 'statement:CD.main' not in waves
    # split: only the bundle measured over the limit is cut, the old plan is kept as a backup
    P = json.loads((work / 'plan.json').read_text())
    big = max(P['bundles'], key=lambda b: len(b['nodes']))
    times = {b['name']: {'secs': 99.0 if b is big else 1.0, 'ok': True} for b in P['bundles']}
    (tmp_path / 'times.json').write_text(json.dumps(times))
    assert len(big['nodes']) > 1
    out = run('split', str(cfg), str(tmp_path / 'times.json'), '--limit', '60')
    assert 'split %s' % big['name'] in out
    Q = json.loads((work / 'plan.json').read_text())
    assert len(Q['bundles']) > len(P['bundles'])
    assert json.loads((work / 'plan.pre_split.json').read_text()) == P
    assert 'plan OK' in run('check', str(cfg))
    # a second round keeps the first round's backup (q172)
    run('split', str(cfg), str(tmp_path / 'times.json'), '--limit', '60')
    assert json.loads((work / 'plan.pre_split.1.json').read_text()) == P
    assert json.loads((work / 'plan.pre_split.json').read_text()) == Q


def test_command_line_pinned(tmp_path):
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    cfg.write_text(json.dumps({'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'],
                               'targets': ['CD.main'], 'forced': ['CD.size_zero'],
                               'external': ['CD.main'], 'work': str(work), 'out': str(tmp_path / 'out'),
                               'bundle_prefix': 'CDP', 'budget': 0.05, 'bundle_budget': 1.0,
                               'bytes_per_second': 10000, 'chunker': 'schedule',
                               'pinned': {'space': ['CD.Space.size']}}))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')
    r = subprocess.run([sys.executable, script, 'plan', str(cfg)], capture_output=True, text=True)
    assert r.returncode == 0 and 'PROBLEM' not in r.stdout, r.stdout + r.stderr
    P = json.loads((work / 'plan.json').read_text())
    assert set(P['bundles'][0]['nodes']) == {'CD.Space', 'CD.Space.size'}
    assert P['stubs']['CD.size_zero']['bundles'] == ['CDP000']


def test_notation_tokens_and_their_uses():
    # Hecke 7/8 stub ProbeEuler.pow_mul_sqrt: `variable (p : O)` outlived its `local notation "O"`
    assert C._notation_tokens('local notation "O" => ActualEisensteinCubic.O') == {'O'}
    assert C._notation_tokens('local infixl:65 " ∣_ " => f') == {'∣_'}
    assert C._uses_token('(p : O)', 'O') and C._uses_token('Ideal O', 'O')
    assert not C._uses_token('(p : Odd n)', 'O') and not C._uses_token('(x : A.O)', 'O')
    assert C._uses_token('a ∣_ b', '∣_')


def test_local_instance_names_go_after_the_keyword():
    # an anonymous `local instance` is named when carved, so an importer can re-activate it
    from types import SimpleNamespace as N

    def cmd(text):
        b = text.encode()
        return N(text_bytes=b), N(start=N(byte=0), end=N(byte=len(b)))
    i, c = cmd('noncomputable local instance : Fintype (MulChar R ℂ) := Fintype.ofFinite _')
    assert C._local_instance(i, c) == (True, len('noncomputable local instance'))
    i, c = cmd('local instance (priority := 10) {ι : Type*} : DecidableEq (ι ⊕ Fin 2) := x')
    assert C._local_instance(i, c) == (True, len('local instance (priority := 10)'))
    i, c = cmd('local instance foo : Bar := x')
    assert C._local_instance(i, c) == (True, None)
    i, c = cmd('instance : Bar := x')
    assert C._local_instance(i, c) == (False, None)


# ---------------------------------------------------------------- external definitions, statement suffix

@pytest.fixture(scope='module')
def ext_plan(g):
    # CD.double is provided by someone else's published bundle (Erdős 3: marwahaha's
    # Def_ErdosReciprocal defines the target's own definitions)
    return C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                       bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                       bundle_prefix='CDB', external_defs={'CD.double': 'Definitions.Def_Ext'},
                       statement_suffix='_s2', external=['CD.main'])


def test_external_definitions_stay_out_of_bundles_and_pieces(g, ext_plan):
    assert ext_plan['external_defs'] == {'CD.double': 'Definitions.Def_Ext'}
    assert all('CD.double' not in b['nodes'] for b in ext_plan['bundles'])
    assert all('CD.double' not in p['keep'] for p in ext_plan['pieces'].values())


def test_check_plan_counts_external_definitions_as_available(g, ext_plan):
    # StrongThinTree (2026-10-18): every bundle member and piece using one of the published
    # Def_StrongThinTree declarations was reported "needs …, which is in no bundle", so
    # `carve.py plan` refused a consistent plan. External definitions are available everywhere.
    assert C.check_plan(g, ext_plan) == []
    # without the external_defs entry the same plan is inconsistent, and the check says so
    bare = json.loads(json.dumps(ext_plan))
    bare['external_defs'] = {}
    probs = C.check_plan(g, bare)
    assert probs and all('CD.double' in p for p in probs)


def test_files_using_an_external_definition_import_its_bundle(g, ext_plan, tmp_path):
    C.generate(g, ext_plan, str(tmp_path))
    users = []
    for f in sorted((tmp_path / 'lib').iterdir()) + sorted((tmp_path / 'solutions').iterdir()):
        t = f.read_text()
        assert not re.search(r'^\s*(noncomputable\s+)?def\s+double\b', t, re.M), f.name
        if re.search(r'\bdouble\b', re.sub(r'^import .*$', '', t, flags=re.M)):
            users.append(f.name)
            assert 'import Definitions.Def_Ext\n' in t, f.name
    assert users


def test_stub_imports_only_external_definitions_its_statement_uses(ext_plan):
    # Petty projection (2026-10-18): the Mathlib-only statement brunnMinkowski_euclidean imported
    # the published Def_PettyProjectionVolume because its *proof* uses `Space`; a stub's proof is
    # `sorry`, so only what the statement needs (`sig`) decides its external imports, as it
    # already decides its bundle imports
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    assert 'CD.double' not in g2.nodes['CD.top_aux'].sig
    g2.nodes['CD.top_aux'].deps = g2.nodes['CD.top_aux'].deps | {'CD.double'}
    assert 'Def_Ext' not in C.gen_stub(g2, ext_plan, 'CD.top_aux')
    # a statement that does use the external definition still imports it
    assert 'CD.double' in g2.nodes['CD.double_succ'].sig
    assert 'import Definitions.Def_Ext\n' in C.gen_stub(g2, ext_plan, 'CD.double_succ')
    # a piece keeps its proof, so a proof-only use still imports it there
    assert 'import Definitions.Def_Ext\n' in C.gen_piece(g2, ext_plan, 'CD.top_aux')


def _cli():
    import importlib
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'scripts'))
    return importlib.import_module('carve')


def test_external_theorems_are_imported_not_carved(g, tmp_path):
    # Petty projection (2026-10-18): the port's Brouwer step calls someone else's published
    # standalone AGT.brouwer_fixed_point (Theorems.Thm_AGT_brouwer_fixed_point). Config
    # `external_theorems` {name: Theorems module} works like external_defs: the theorem is never
    # carved or published again, counts as available, and the files using it import its module.
    # (CD.Aux.aux_eq stands in for the external theorem; DeclGraph reports such a theorem as a
    # node because carve.py passes its module with --also.)
    CLI = _cli()
    cfg = {'external_defs': {'CD.double': 'Definitions.Def_Ext'},
           'external_theorems': {'CD.Aux.aux_eq': 'Theorems.Thm_Ext'}}
    ext = CLI.external_map(cfg)
    assert ext == {'CD.double': 'Definitions.Def_Ext', 'CD.Aux.aux_eq': 'Theorems.Thm_Ext'}
    P = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='CDB', external_defs=ext, external=['CD.main'])
    assert 'CD.Aux.aux_eq' not in P['nodes']
    assert all('CD.Aux.aux_eq' not in b['nodes'] for b in P['bundles'])
    assert all('CD.Aux.aux_eq' not in p['keep'] for p in P['pieces'].values())
    assert 'CD.Aux.aux_eq' not in P['sorry']
    assert C.check_plan(g, P) == []
    piece = C.gen_piece(g, P, 'CD.top_aux')
    assert 'import Theorems.Thm_Ext\n' in piece
    assert not re.search(r'^\s*(theorem|lemma)\s+aux_eq\b', piece, re.M)
    # the graph step asks DeclGraph for the external theorems' modules too
    assert CLI.also_modules(cfg) == ['Theorems.Thm_Ext']


def test_external_theorems_outside_the_graph_are_left_out_with_a_note(g, capsys):
    # q260 (2026-11-12): an extension of the KadisonSimilarity carve listed that carve's live statements as
    # external_theorems; six lay outside the Kadison-Kastler closure, and `plan` stopped on "unknown external
    # definition OAI.KadisonSimilarity.list_equal_square_orbit_comparison". They are unused there: left out.
    CLI = _cli()
    cfg = {'external_defs': {'CD.double': 'Definitions.Def_Ext'},
           'external_theorems': {'CD.Aux.aux_eq': 'Theorems.Thm_Ext', 'Far.away': 'Theorems.Thm_Far',
                                 'Far.other': 'Theorems.Thm_Other'}}
    ext = CLI.external_map(cfg, g)
    assert ext == {'CD.double': 'Definitions.Def_Ext', 'CD.Aux.aux_eq': 'Theorems.Thm_Ext'}
    out = capsys.readouterr().out
    assert 'Far.away' in out and 'Far.other' in out and '2 external_theorems' in out
    assert CLI.external_map(cfg) == dict(cfg['external_defs'], **cfg['external_theorems'])   # no graph: all
    P = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='CDB', external_defs=ext, external=['CD.main'])
    assert C.check_plan(g, P) == []


def test_external_theorem_modules_do_not_leak_their_imports():
    # CrouzeixHilbert (2026-10-19): with external_theorems, DeclGraph reports the Theorems module
    # as a project module (--also), so ext_imports walked into it and every carved file importing
    # a module that imports it got the theorem's own Definitions bundle
    # (Def_MilnorDynamics_NormalFamilies), even the Mathlib-only statements. An external theorem's
    # module is imported only where the theorem is used (the external map), with its own imports.
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    m = sorted(g2.infos)[0]
    g2.infos['Theorems.Thm_X'] = g2.infos[m]
    g2.imports['Theorems.Thm_X'] = ['Mathlib', 'Definitions.Def_Other']
    g2.imports[m] = list(g2.imports.get(m, [])) + ['Theorems.Thm_X']
    out = g2.ext_imports([m])
    assert 'Definitions.Def_Other' not in out
    assert 'Theorems.Thm_X' not in out


def test_decl_graph_command_passes_also_modules(monkeypatch, tmp_path):
    seen = {}

    class R:
        returncode = 0
        stdout = stderr = ''

    def run(cmd, **kw):
        seen['cmd'] = cmd
        return R()
    monkeypatch.setattr(C.subprocess, 'run', run)
    C.run_decl_graph(str(tmp_path / 'g.jsonl'), 'P', ['P.Main'], ws=str(tmp_path),
                     also=['Theorems.Thm_Ext'])
    cmd = seen['cmd']
    assert cmd[cmd.index('--run') + 1:] == [C.DECLGRAPH, '--also', 'Theorems.Thm_Ext',
                                             str(tmp_path / 'g.jsonl'), 'P', 'P.Main']


@pytest.mark.lean
def test_decl_graph_takes_several_prefixes(monkeypatch, tmp_path):
    # q900 (elliptic RH): an extension's new modules lie in a folder of their own and import the parent port's
    for m, text in (('PA.M', 'theorem PA.one : 1 = 1 := rfl\n'),
                    ('PB.N', 'import PA.M\ntheorem PB.two : 1 = 1 := PA.one\n')):
        p = tmp_path / 'src' / (m.replace('.', '/') + '.lean')
        p.parent.mkdir(parents=True)
        p.write_text(text)
        C.compile_file(str(p), m, str(tmp_path / 'olean'))
    monkeypatch.setenv('LEAN_PATH', str(tmp_path / 'olean'))

    def nodes(prefix):
        C.run_decl_graph(str(tmp_path / 'g.jsonl'), prefix, ['PB.N'])
        recs = [json.loads(l) for l in open(tmp_path / 'g.jsonl') if l.strip()]
        return {r['n']: r['v'] for r in recs if 'n' in r}
    assert nodes('PB') == {'PB.two': []}
    assert nodes('PB,PA') == {'PA.one': [], 'PB.two': ['PA.one']}


def test_statements_get_the_suffix_except_external_ones(g, ext_plan, tmp_path):
    assert C.statement_name(ext_plan, 'CD.top_aux') == 'CD.top_aux_s2'
    assert C.statement_name(ext_plan, 'CD.main') == 'CD.main'
    C.generate(g, ext_plan, str(tmp_path))
    stub = (tmp_path / 'lib' / 'Thm_CD_top_aux_s2.lean').read_text()
    assert re.search(r'^theorem top_aux_s2\b', stub, re.M)
    assert not (tmp_path / 'lib' / 'Thm_CD_main.lean').exists()      # external: not ours to publish
    piece = (tmp_path / 'solutions' / 'Sol_CD_top_aux_s2.lean').read_text()
    assert re.search(r'^theorem top_aux_s2_oai\b', piece, re.M)
    assert piece.rstrip().endswith('type_of% @CD.top_aux_s2_oai := @CD.top_aux_s2_oai')
    main = (tmp_path / 'solutions' / 'Sol_CD_main.lean').read_text()
    assert main.rstrip().endswith('type_of% @CD.main_oai := @CD.main_oai')
    for i in ext_plan['pieces']['CD.main']['imports']:
        s = C.statement_name(ext_plan, i)
        assert 'import Theorems.Thm_%s\n' % C.slug(s) in main
        short = i.rsplit('.', 1)[1]
        if re.search(r'\b%s\b' % short, main):
            assert re.search(r'\b%s_s2\b' % short, main)


def test_patches_apply_to_every_generated_file(g, plan, tmp_path):
    # proof fixes go in post-carve literal replacements, never in the port's source: the carver
    # cuts modules by the command ranges recorded when the port was compiled (Erdős 3, 2026-10-16)
    pat = [{'literal_old': 'theorem double_succ', 'literal_new': '-- patched\ntheorem double_succ'}]
    res = C.generate(g, plan, str(tmp_path), patches=pat)
    hit = [f for f in res['files'] if '-- patched\ntheorem double_succ' in open(f).read()]
    assert hit
    assert res['patches_unused'] == []
    res2 = C.generate(g, plan, str(tmp_path), patches=[{'literal_old': 'NO SUCH TEXT', 'literal_new': 'x'}])
    assert res2['patches_unused'] == ['NO SUCH TEXT']


def test_noncomputable_definitions_marks_every_def_a_bundle_or_piece_declares():
    # q684 (2026-12-04): a bundle spent 325 of 442 s compiling code no proof runs (types that need heavy
    # whnf make the compiler slow); with an explicit `noncomputable` on each definition it took 142 s.
    # `noncomputable section` still compiles what it can, so it does not help.
    text = ('def a : Nat := 1\nabbrev b := a\ninstance : Inhabited Nat := ⟨a⟩\n'
            '@[simp] protected def c := 2\nprivate instance d : Inhabited Bool := ⟨true⟩\n'
            'noncomputable def e := 3\ntheorem t : a = 1 := rfl\nstructure S where\n  x : Nat\n'
            '  def_ : Nat\nderiving instance Repr for S\npartial def f : Nat := f\n')
    assert C.noncomputable_definitions(text) == (
        'noncomputable def a : Nat := 1\nnoncomputable abbrev b := a\n'
        'noncomputable instance : Inhabited Nat := ⟨a⟩\n@[simp] protected noncomputable def c := 2\n'
        'private noncomputable instance d : Inhabited Bool := ⟨true⟩\nnoncomputable def e := 3\n'
        'theorem t : a = 1 := rfl\nstructure S where\n  x : Nat\n  def_ : Nat\n'
        'deriving instance Repr for S\npartial def f : Nat := f\n')


def test_gen_marks_definitions_noncomputable_when_asked(g, plan, tmp_path):
    res = C.generate(g, plan, str(tmp_path / 'a'))
    plain = ''.join(open(f).read() for f in res['files'])
    res2 = C.generate(g, plan, str(tmp_path / 'b'), noncomputable=True)
    marked = ''.join(open(f).read() for f in res2['files'])
    assert re.search(r'(?m)^(def|abbrev) ', plain) and not re.search(r'(?m)^(def|abbrev) ', marked)
    assert marked == C.noncomputable_definitions(marked)


def test_monomorphic_nodes_are_stated_and_proved_at_type(g, plan, tmp_path):
    # q151 (2026-11-02): 34 statements of a Lie-group carve failed the verifier's CoeT fallback (types of
    # 10^7-10^8 nodes unshared) while every goal was stated over `Type`; a node listed `monomorphic` has
    # its statement, and its whole piece, at `Type`, and a `solution` with no universe parameters
    res = C.generate(g, plan, str(tmp_path), monomorphic=['CD.top_pick'])
    stub = open(tmp_path / 'lib' / 'Thm_CD_top_pick.lean').read()
    piece = open(tmp_path / 'solutions' / 'Sol_CD_top_pick.lean').read()
    assert 'theorem top_pick {α : Type} (a : α)' in stub
    assert 'theorem top_pick_oai {α : Type} (a : α)' in piece
    assert 'theorem pick_eq {α : Type} (a : α)' in piece
    assert piece.rstrip().endswith('theorem solution : type_of% @CD.top_pick_oai := @CD.top_pick_oai')
    other = open(tmp_path / 'lib' / ('Def_%s.lean' % plan['bundles'][0]['name'])).read()
    assert 'Sort u' in other or 'Type u' in other            # bundles keep their universes
    assert all('Type*' not in open(f).read() for f in res['files'] if 'top_pick' in f)
    assert C.monomorphize('structure S : Type where\n  x : Sort*\nuniverse u v\ndef f (a : Type u) (b : Type _) '
                          '(c : Sort v) (d : Type (max u v)) : Type := a') == (
        'structure S : Type where\n  x : Type\nuniverse u v\ndef f (a : Type) (b : Type) '
        '(c : Type) (d : Type (max 0 1)) : Type := a')
    # explicit universe arguments follow the same substitution (q151: `UnitaryReducedVanishing.{u, v} G`
    # with `G : Type` was "Application type mismatch")
    assert C.monomorphize('universe u v\nvariable {G : Type u}\ntheorem t (h : P.{u, v} G) (E : Type v) : '
                          'Q.{max u v} E := sorry') == (
        'universe u v\nvariable {G : Type}\ntheorem t (h : P.{0, 0} G) (E : Type) : Q.{max 0 0} E := sorry')


def test_monomorphic_on_a_frozen_polymorphic_statement_stops_gen(g, plan, tmp_path):
    # q240 (2026-11-11): `monomorphic` set after streaming began did nothing to the statements: the publisher
    # had locked their stubs (written as published), while the pieces were written at `Type`, so each piece
    # stated another theorem than its statement and failed late. gen now stops at once and says what to do.
    C.generate(g, plan, str(tmp_path / 'a'), what=('stubs',), names=['CD.top_pick'])
    fn = 'Thm_CD_top_pick.lean'
    poly = open(tmp_path / 'a' / 'lib' / fn).read()
    with pytest.raises(C.CarveError, match=r'(?s)monomorphic.*CD\.top_pick.*frozen.*statement_suffixes'):
        C.generate(g, plan, str(tmp_path / 'b'), frozen_stubs={fn: poly}, monomorphic=['CD.top_pick'])
    # a statement frozen at `Type` already (monomorphic before the first publish) is fine
    C.generate(g, plan, str(tmp_path / 'c'), monomorphic=['CD.top_pick'])
    mono = open(tmp_path / 'c' / 'lib' / fn).read()
    C.generate(g, plan, str(tmp_path / 'd'), frozen_stubs={fn: mono}, monomorphic=['CD.top_pick'])


def test_a_file_over_the_size_cap_loses_its_comments(g, plan, tmp_path):
    # q151 (2026-11-02): folding four statements into a live piece made it 1,091,190 bytes, over
    # prove2.me's 1 MiB cap; without OpenAI's comments and docstrings it was 1,016,518
    big = '/-- ' + 'x' * (C.SIZE_CAP + 10) + ' -/\n'
    pat = [{'literal_old': 'theorem double_succ', 'literal_new': big + '-- note\ntheorem double_succ'}]
    res = C.generate(g, plan, str(tmp_path), patches=pat)
    hit = [f for f in res['files'] if 'theorem double_succ' in open(f).read()]
    assert hit and res['over_cap'] == []
    for f in hit:
        txt = open(f).read()
        assert 'xxxx' not in txt and '-- note' not in txt
    small = [f for f in res['files'] if f not in hit and '-- module' in open(f).read()]
    assert small                                  # files under the cap keep their comments


def test_a_file_over_the_cap_is_said_when_it_is_written(g, plan, tmp_path, capsys):
    # q857: 1 MiB files were listed only when gen ended, ~7 h after the first was written
    big = 'theorem big : True := by\n' + '  have : True := trivial\n' * (C.SIZE_CAP // 25 + 10) + '  trivial\n'
    res = C.generate(g, plan, str(tmp_path), patches=[{'literal_old': 'theorem double_succ',
                                                       'literal_new': big + 'theorem double_succ'}])
    out = capsys.readouterr().out
    assert res['over_cap'] and all('OVER 1 MiB' in out and f in out for f in res['over_cap'])


def test_a_recursive_declarations_self_calls_take_its_rename():
    # q151 (2026-11-02): `lemma compact_lie_virtually_abelian … termination_by …` calls itself; the piece
    # renamed the declaration `compact_lie_virtually_abelian_oai` and kept the calls, which Lean had
    # recorded as references to a local (the recursive function's fvar): "Unknown identifier"
    from types import SimpleNamespace as NS
    text = b'theorem rec_thm (n : Nat) : n = n := by\n  have := rec_thm 0\n  have := other_thm\n  rfl\n'
    a = text.index(b'rec_thm')
    b2 = text.index(b'rec_thm', a + 1)
    o = text.index(b'other_thm')
    idents = [{'role': 'decl', 'name': 'rec_thm', 'start': a, 'end': a + 7},
              {'role': 'ref', 'name': 'rec_thm', 'start': b2, 'end': b2 + 7},
              {'role': 'ref', 'name': 'other_thm', 'start': o, 'end': o + 9}]
    readings = {a: C.Reading((), (a, a + 7), set(), [(a, a + 7, ''), (a, a + 7, 'R.rec_thm')], binder=True),
                b2: C.Reading((), (b2, b2 + 7), set(), [(b2, b2 + 7, '')]),
                o: C.Reading((), (o, o + 9), set(), [(o, o + 9, '')])}
    g = NS(reading=lambda info, c, i: readings[i['start']])
    cv = C.Carver.__new__(C.Carver)
    cv.g = g
    cv._rename_text = lambda *args: []
    info, c = NS(text_bytes=text), NS(idents=idents, resolved=[])
    edits = sorted(cv._rename_edits(info, c, 'M', [], {'R.rec_thm': 'rec_thm_oai'}))
    assert edits == [(a, a + 7, 'rec_thm_oai'), (b2, b2 + 7, 'rec_thm_oai')]


def test_a_named_hole_is_not_renamed_with_the_theorem_that_fills_it():
    # q902 (2026-12-27): `refine ⟨x, ?left, …⟩` then `case left => refine c.cert …`: Lean records the theorem at the
    # hole too, and the piece read `⟨x, cert_q895, …⟩`, "Unknown identifier"
    from types import SimpleNamespace as NS
    text = b'  refine \xe2\x9f\xa8?left, 1\xe2\x9f\xa9\n  case left => exact c.cert\n'
    h, r = text.index(b'?left'), text.index(b'c.cert')
    for lead in (0, 1):                 # the token with its question mark, or without
        idents = [{'role': 'ref', 'name': 'left', 'start': h + lead, 'end': h + 5},
                  {'role': 'ref', 'name': 'c.cert', 'start': r, 'end': r + 6}]
        readings = {h + lead: C.Reading((), (h, h + 5), set(), [(h, h + 5, 'R.cert')]),
                    r: C.Reading((), (r, r + 6), set(), [(r, r + 6, 'R.cert')])}
        cv = C.Carver.__new__(C.Carver)
        cv.g = NS(reading=lambda info, c, i: readings[i['start']])
        cv._rename_text = lambda *args: []
        edits = cv._rename_edits(NS(text_bytes=text), NS(idents=idents, resolved=[]), 'M', [], {'R.cert': 'cert_q895'})
        assert edits == [(r + 2, r + 6, 'cert_q895')]


def test_statement_suffixes_rename_single_statements(g, plan, tmp_path):
    # q151 (2026-11-02): 15 live universe-polymorphic statements could be neither proved (the verifier's
    # CoeT fallback) nor folded (the folded piece was 1.27 MB); they are published again at `Type` under
    # `<name>_m`, and their importers' pieces import the copies
    node = 'CD.top_pick'
    importer = [n for n, p in plan['pieces'].items() if node in p['imports']]
    P = dict(plan, statement_suffixes={node: '_m'})
    assert C.statement_name(P, node) == 'CD.top_pick_m'
    assert C.statement_name(P, 'CD.top_aux') == 'CD.top_aux'
    res = C.generate(g, P, str(tmp_path), monomorphic=[node])
    stub = open(tmp_path / 'lib' / 'Thm_CD_top_pick_m.lean').read()
    assert 'theorem top_pick_m {α : Type}' in stub
    assert not (tmp_path / 'lib' / 'Thm_CD_top_pick.lean').exists()
    assert (tmp_path / 'solutions' / 'Sol_CD_top_pick_m.lean').exists()
    for n in importer:
        txt = open(tmp_path / 'solutions' / ('Sol_%s.lean' % C.slug(C.statement_name(P, n)))).read()
        assert 'import Theorems.Thm_CD_top_pick_m' in txt


# ---------------------------------------------------------------- extending a published carve

def _carve_cli(tmp_path, name, **extra):
    """A carve config of the fixture under tmp_path/name, and a runner of carve.py on it."""
    import shutil
    import subprocess
    import sys
    work = tmp_path / name / 'work'
    work.mkdir(parents=True)
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / name / 'carve.json'
    cfg.write_text(json.dumps(dict({
        'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'], 'targets': TARGETS,
        'external': ['CD.main'], 'work': str(work), 'out': str(tmp_path / name / 'out'),
        'bundle_prefix': 'CDB', 'budget': 0.05, 'bundle_budget': 0.005, 'bytes_per_second': 10000},
        **extra)))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')

    def run(*a, ok=True):
        r = subprocess.run([sys.executable, script] + list(a), capture_output=True, text=True,
                           env=dict(os.environ, P2M_WORKSPACE=str(tmp_path / 'ws')))
        assert (r.returncode == 0) == ok, r.stdout + r.stderr
        return r.stdout + r.stderr
    (tmp_path / 'ws').mkdir(exist_ok=True)
    return cfg, work, tmp_path / name / 'out', run


def test_split_piece_cli_rewrites_only_the_split_piece_and_its_new_statements(tmp_path):
    cfg, work, out, run = _carve_cli(tmp_path, 'a', budget=100, chunker='schedule', bundle_budget=0.01)
    run('plan', str(cfg))
    run('gen', str(cfg))
    before = {p: p.read_bytes() for p in out.rglob('*.lean')}
    stamp = {p: p.stat().st_mtime_ns for p in before}
    o = run('split-piece', str(cfg), 'CD.main')
    done = json.loads(o.split('SPLIT_PIECES ', 1)[1].splitlines()[0])
    assert list(done) == ['CD.main'] and done['CD.main']
    assert (work / 'plan.pre_split_piece.json').exists()
    P = json.load(open(work / 'plan.json'))
    assert set(done['CD.main']) <= set(P['pieces']['CD.main']['imports'])
    changed = {p.name for p in out.rglob('*.lean') if p not in before or p.stat().st_mtime_ns != stamp[p]}
    want = {'Sol_CD_main.lean'} | {'Thm_%s.lean' % C.slug(m) for m in done['CD.main']} | \
        {'Sol_%s.lean' % C.slug(m) for m in done['CD.main']} | {'Thm_CD_main.lean'}
    assert changed <= want and {'Sol_CD_main.lean'} | {'Thm_%s.lean' % C.slug(m) for m in done['CD.main']} <= changed
    assert (out / 'lib' / 'Thm_CD_main.lean').read_bytes() == before[out / 'lib' / 'Thm_CD_main.lean'] \
        if (out / 'lib' / 'Thm_CD_main.lean') in before else True
    run('check', str(cfg))
    run('split-piece', str(cfg), 'CD.nope', ok=False)


def test_split_many_skips_a_piece_with_nothing_to_promote_when_asked(g, monkeypatch):
    # q153 (2026-11-09): one unsplittable piece (a single declaration) stopped a round of 176 memory splits
    import importlib.util
    spec = importlib.util.spec_from_file_location('carve_cli_t', os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py'))
    CLI = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(CLI)
    P = _whole_plan(g)
    cost = C.size_costs(g, bytes_per_second=10000)
    real = CLI.C.split_piece

    def fake(g_, Q, n, *a, **k):
        if n == 'CD.top_pick':
            raise C.CarveError('CD.top_pick: nothing in its piece can be a statement (...)')
        return real(g_, Q, n, *a, **k)
    monkeypatch.setattr(CLI.C, 'split_piece', fake)
    with pytest.raises(C.CarveError, match='nothing in its piece'):
        CLI.split_many(g, P, 'CD.main,CD.top_pick', cost, {'chunker': 'schedule'})
    Q, done, un = CLI.split_many(g, P, 'CD.main,CD.top_pick', cost, {'chunker': 'schedule'}, skip_unsplittable=True)
    assert list(done) == ['CD.main'] and done['CD.main'] and list(un) == ['CD.top_pick']
    assert Q['pieces']['CD.top_pick'] == P['pieces']['CD.top_pick']


def test_split_many_halves_the_proof_closure_not_the_extra_roots(g):
    # q853 (2026-12-17): a 147 s piece (gseal_cN) asked for 2 parts came back "0 new statements": the target was
    # half the recorded keep, which counts the instances and attributed lemmas extra_roots adds, while
    # split_piece compares only the proof's closure (fresh) with it; with those roots half the cost the
    # closure already met the target and nothing was promoted. The target is the closure's cost / parts.
    import importlib.util
    spec = importlib.util.spec_from_file_location('carve_cli_t2', os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py'))
    CLI = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(CLI)
    P = _whole_plan(g)
    cost = dict(C.size_costs(g, bytes_per_second=10000))
    kit = C._PieceKit(g, P, cost, 'schedule')
    extra = set(P['pieces']['CD.main']['keep']) - kit.fresh('CD.main')
    assert 'CD.Co.rdef' in extra
    cost['CD.Co.rdef'] = 0.2                         # the extra roots outweigh the closure
    Q, done, un = CLI.split_many(g, P, 'CD.main=2', cost, {'chunker': 'schedule'}, skip_unsplittable=True)
    assert done.get('CD.main'), done
    assert C.check_plan(g, Q) == []


def test_gen_applies_recorded_repairs(tmp_path):
    # carve_measure cuts a failing context command and records the cut in work/repairs.json;
    # Boone-Higman (2026-10-24): a later `carve.py gen` rewrote the bundle without the cut, so the
    # regenerated file differed from the one measured and published
    cfg, work, out, run = _carve_cli(tmp_path, 'a')
    run('plan', str(cfg))
    run('gen', str(cfg))
    assert 'open _root_.List\n' in (out / 'lib' / 'Def_CDB002.lean').read_text()
    (work / 'repairs.json').write_text(json.dumps({'Def_CDB002.lean': ['open _root_.List']}))
    run('gen', str(cfg))
    assert 'open _root_.List' not in (out / 'lib' / 'Def_CDB002.lean').read_text()
    # a recorded cut that no longer matches is reported, not silently dropped
    (work / 'repairs.json').write_text(json.dumps({'Def_CDB002.lean': ['open NoSuch']}))
    assert 'STALE REPAIR Def_CDB002.lean' in run('gen', str(cfg))


def test_gen_takes_frozen_bundles_verbatim_from_the_published_copy(tmp_path):
    # Extending a published carve (Boone-Higman option (c), 2026-10-24): a second carve with the
    # first carve's bundles `frozen` regenerated them from the graph, without the first carve's
    # measure-time repair, and the agent copied the published files over by hand. A published
    # bundle is frozen: gen writes exactly its published text.
    cfg, work, out, run = _carve_cli(tmp_path, 'first')
    run('plan', str(cfg))
    run('gen', str(cfg))
    pub = tmp_path / 'published'
    pub.mkdir()
    for b in ('CDB000', 'CDB002'):
        txt = (out / 'lib' / ('Def_%s.lean' % b)).read_text()
        if b == 'CDB002':                                   # the first carve's repair
            from p2mlib import repair as RP
            txt = RP.apply_cuts(txt, ['open _root_.List'])[0]
            assert 'open _root_.List' not in txt
        (pub / ('Def_%s.lean' % b)).write_text(txt)
    frozen = {'plan': str(work / 'plan.json'), 'bundles': ['CDB000', 'CDB002']}
    cfg2, work2, out2, run2 = _carve_cli(tmp_path, 'second', frozen=dict(frozen, lib=str(pub)))
    run2('plan', str(cfg2))
    run2('gen', str(cfg2))
    for b in ('CDB000', 'CDB002'):
        assert (out2 / 'lib' / ('Def_%s.lean' % b)).read_bytes() == (pub / ('Def_%s.lean' % b)).read_bytes()
    # the published copy may also come from the workspace (fetch_theorems.py writes it there);
    # the first carve's repairs, named by `frozen.repairs`, make the regenerated text agree
    (work / 'repairs.json').write_text(json.dumps({'Def_CDB002.lean': ['open _root_.List']}))
    cfg3, work3, out3, run3 = _carve_cli(tmp_path, 'third', frozen=dict(
        frozen, repairs=str(work / 'repairs.json')))
    (tmp_path / 'ws' / 'Definitions').mkdir()
    for b in ('CDB000', 'CDB002'):
        (tmp_path / 'ws' / 'Definitions' / ('Def_%s.lean' % b)).write_bytes((pub / ('Def_%s.lean' % b)).read_bytes())
    run3('plan', str(cfg3))
    assert 'differs' not in run3('gen', str(cfg3))
    assert (out3 / 'lib' / 'Def_CDB002.lean').read_bytes() == (pub / 'Def_CDB002.lean').read_bytes()
    # a frozen bundle the generator would now write differently is reported (the copy still wins)
    (tmp_path / 'ws' / 'Definitions' / 'Def_CDB002.lean').write_text(
        (pub / 'Def_CDB002.lean').read_text() + '-- published later\n')
    msg = run3('gen', str(cfg3))
    assert 'Def_CDB002' in msg and 'differs' in msg
    assert (out3 / 'lib' / 'Def_CDB002.lean').read_text().endswith('-- published later\n')


def test_gen_takes_published_statements_verbatim_from_frozen_lib(tmp_path):
    # oaiq-081 (2026-10-30): a frozen re-plan of an overlap carve regenerated 13 live statements with an
    # extra `import` or a different `attribute [-instance]` line; publish_early's drift check refuses
    # that, so no slow piece could be re-split. A published statement is as frozen as a bundle: gen
    # writes the copy in frozen.lib byte for byte.
    cfg, work, out, run = _carve_cli(tmp_path, 'first')
    run('plan', str(cfg))
    run('gen', str(cfg))
    pub = tmp_path / 'published'
    pub.mkdir()
    thm = sorted(p.name for p in (out / 'lib').glob('Thm_*.lean'))[0]
    for b in ('CDB000', 'CDB002'):
        (pub / ('Def_%s.lean' % b)).write_bytes((out / 'lib' / ('Def_%s.lean' % b)).read_bytes())
    (pub / thm).write_text((out / 'lib' / thm).read_text() + '-- as published\n')
    frozen = {'plan': str(work / 'plan.json'), 'bundles': ['CDB000', 'CDB002'], 'lib': str(pub)}
    cfg2, work2, out2, run2 = _carve_cli(tmp_path, 'second', frozen=frozen)
    run2('plan', str(cfg2))
    run2('gen', str(cfg2))
    assert (out2 / 'lib' / thm).read_bytes() == (pub / thm).read_bytes()


def test_gen_fails_on_a_patch_matching_no_generated_file(tmp_path):
    # oaiq-123 (NuclearUltrapower): post-carve patches naming a collision-suffixed instance
    # (`normEntryOrder_r606002_1`) silently stopped matching after a snapshot change; gen only
    # listed "patches matching no generated file". A full gen now fails and names the patch.
    pat = tmp_path / 'patches.json'
    pat.write_text(json.dumps([
        {'literal_old': 'theorem double_succ', 'literal_new': 'theorem double_succ', 'why': 'matches'},
        {'literal_old': 'normEntryOrder_r606002_1', 'literal_new': 'x', 'why': 'stale instance name'}]))
    cfg, work, out, run = _carve_cli(tmp_path, 'a', patches=str(pat))
    run('plan', str(cfg))
    msg = run('gen', str(cfg), ok=False)
    assert 'normEntryOrder_r606002_1' in msg and 'stale instance name' in msg, msg
    assert 'theorem double_succ' not in msg.split('MATCHING NO GENERATED FILE')[-1]
    # the files are written all the same, so the stale patch can be checked against them
    assert (out / 'solutions' / 'Sol_CD_main.lean').exists()
    # a partial gen (named files, or one kind) cannot tell
    run('gen', str(cfg), 'pieces')
    run('gen', str(cfg), 'all', 'CD.top_pick')
    pat.write_text(json.dumps([{'literal_old': 'theorem double_succ',
                                'literal_new': 'theorem double_succ', 'why': 'matches'}]))
    run('gen', str(cfg))


def test_a_patch_only_a_frozen_file_would_take_fails_gen_and_a_thawed_file_takes_it(tmp_path):
    # q128 (2026-10-30): publish_early froze every bundle of the plan; OAIQ023F039 then stopped on the
    # verifier before it was live, and a post-carve patch for it ran "cleanly": gen wrote the frozen text,
    # so no copy carried the patch and split_run resent nothing. A frozen file whose item is not live is
    # listed in `frozen.thawed` (carve_pipeline) and generated with the patches; a patch whose only match
    # is a frozen file still written as published fails a full gen, naming both.
    cfg, work, out, run = _carve_cli(tmp_path, 'first')
    run('plan', str(cfg))
    run('gen', str(cfg))
    pub = tmp_path / 'published'
    pub.mkdir()
    for b in ('CDB000', 'CDB002'):
        (pub / ('Def_%s.lean' % b)).write_bytes((out / 'lib' / ('Def_%s.lean' % b)).read_bytes())
    thm = sorted(p.name for p in (out / 'lib').glob('Thm_*.lean'))[0]
    (pub / thm).write_text((out / 'lib' / thm).read_text() + '-- as published\n')
    old = 'def quad (n : Nat)'
    assert [f.name for f in out.rglob('*.lean') if old in f.read_text()] == ['Def_CDB002.lean']
    pat = tmp_path / 'patches.json'
    pat.write_text(json.dumps([{'literal_old': old, 'literal_new': '-- patched\n' + old, 'why': 'F039 fix'}]))
    frozen = {'plan': str(work / 'plan.json'), 'bundles': ['CDB000', 'CDB002'], 'lib': str(pub)}
    cfg2, work2, out2, run2 = _carve_cli(tmp_path, 'second', frozen=frozen, patches=str(pat))
    run2('plan', str(cfg2))
    msg = run2('gen', str(cfg2), ok=False)
    assert 'PATCH ON A FROZEN FILE ONLY' in msg and 'Def_CDB002.lean' in msg and 'F039 fix' in msg, msg
    assert 'thawed' in msg and 'MATCHING NO GENERATED FILE' not in msg
    assert '-- patched' not in (out2 / 'lib' / 'Def_CDB002.lean').read_text()
    # thawed (frozen, but not live): generated with the patch; a thawed statement is regenerated too
    cfg2.write_text(json.dumps(dict(json.load(open(cfg2)), frozen=dict(frozen, thawed=['Def_CDB002.lean', thm]))))
    run2('gen', str(cfg2))
    assert '-- patched\n' + old in (out2 / 'lib' / 'Def_CDB002.lean').read_text()
    assert (out2 / 'lib' / thm).read_text() == (out / 'lib' / thm).read_text()
    assert (out2 / 'lib' / 'Def_CDB000.lean').read_bytes() == (pub / 'Def_CDB000.lean').read_bytes()
    # a thawed bundle needs no published copy
    (pub / 'Def_CDB002.lean').unlink()
    run2('gen', str(cfg2))
    # a patch the published copy already carries is not reported (published after the patch was written)
    (pub / 'Def_CDB002.lean').write_text((out2 / 'lib' / 'Def_CDB002.lean').read_text())
    cfg2.write_text(json.dumps(dict(json.load(open(cfg2)), frozen=frozen)))
    run2('gen', str(cfg2))



def test_gen_noncomputable_accepts_a_patch_the_published_copy_carries(tmp_path):
    """q684: `noncomputable` is added after the patches, so the published copy of a patched definition
    reads `noncomputable def`; the patch is still carried and `gen` must not call it frozen-only."""
    old = 'def quad (n : Nat)'
    pat = tmp_path / 'patches.json'
    pat.write_text(json.dumps([{'literal_old': old, 'literal_new': '-- patched\n' + old, 'why': 'x'}]))
    cfg, work, out, run = _carve_cli(tmp_path, 'first', patches=str(pat), noncomputable=True)
    run('plan', str(cfg))
    run('gen', str(cfg))
    assert '-- patched\nnoncomputable ' + old in (out / 'lib' / 'Def_CDB002.lean').read_text()
    pub = tmp_path / 'published'
    pub.mkdir()
    for b in ('CDB000', 'CDB002'):
        (pub / ('Def_%s.lean' % b)).write_bytes((out / 'lib' / ('Def_%s.lean' % b)).read_bytes())
    frozen = {'plan': str(work / 'plan.json'), 'bundles': ['CDB000', 'CDB002'], 'lib': str(pub)}
    cfg2, work2, out2, run2 = _carve_cli(tmp_path, 'second', frozen=frozen, patches=str(pat), noncomputable=True)
    run2('plan', str(cfg2))
    run2('gen', str(cfg2))
    assert (out2 / 'lib' / 'Def_CDB002.lean').read_bytes() == (pub / 'Def_CDB002.lean').read_bytes()

def test_gen_refuses_a_frozen_bundle_without_a_published_copy(tmp_path):
    cfg, work, out, run = _carve_cli(tmp_path, 'first')
    run('plan', str(cfg))
    cfg2, _, out2, run2 = _carve_cli(tmp_path, 'second', frozen={
        'plan': str(work / 'plan.json'), 'bundles': ['CDB000']})
    run2('plan', str(cfg2))
    msg = run2('gen', str(cfg2), ok=False)
    assert 'CDB000' in msg and 'fetch_theorems.py' in msg
    assert not (out2 / 'lib' / 'Def_CDB000.lean').exists()


# ---------------------------------------------------------------- the schedule chunker

def _bundle_depth(plan):
    pos = {b['name']: i for i, b in enumerate(plan['bundles'])}
    d = {}
    for b in plan['bundles']:
        assert all(pos[i] < pos[b['name']] for i in b['imports']), 'imports must come first'
        d[b['name']] = 1 + max([d[i] for i in b['imports']], default=0)
    return max(d.values())


@pytest.fixture(scope='module')
def sched_plan(g):
    return C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.01,
                       bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                       bundle_prefix='CDB', chunker='schedule')


def test_schedule_chunker_covers_bundle_material_once_and_fits(g, plan, sched_plan):
    allb = [k for b in sched_plan['bundles'] for k in b['nodes']]
    assert sorted(allb) == sorted(k for b in plan['bundles'] for k in b['nodes'])
    assert len(allb) == len(set(allb))
    cost = C.size_costs(g, bytes_per_second=10000)
    for b in sched_plan['bundles']:
        assert len(b['nodes']) == 1 or sum(cost[k] for k in b['nodes']) <= 0.01 + 1e-9
    C.check_plan(g, sched_plan)


def test_schedule_chunker_depth_is_the_longest_dependency_chain(g, sched_plan):
    # with every declaration about a full budget, the import depth can be no less than the longest
    # dependency chain of bundle material; list scheduling reaches it (here Space -> size -> size_eq).
    # (The band chunker keeps a module whole and so may exceed the budget instead.)
    B = {k for b in sched_plan['bundles'] for k in b['nodes']}
    ex = C.implicit_deps(g, B, B)          # silent simp lemmas order bundles too
    memo = {}

    def chain(k):
        if k not in memo:
            memo[k] = 1 + max([chain(d) for d in g.nodes[k].deps | ex.get(k, set()) if d in B and d != k], default=0)
        return memo[k]
    assert _bundle_depth(sched_plan) == max(chain(k) for k in B)


def test_repaired_declarations_need_their_patch(tmp_path):
    # the port stubbed a proof with sorry and a post-carve patch supplies it (Erdős 3 v2:
    # booleanSelectedDerivative_contDiff): mark it repaired, and generation refuses a file that
    # still contains sorry, so a patch that stops applying cannot slip a sorry through
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    C.mark_repaired(g2, ['CD.sorried'])
    p = C.make_plan(g2, ['CD.uses_sorry'], cost=C.size_costs(g2), bundle_prefix='X')
    assert p['sorry'] == [] and C.check_plan(g2, p) == []
    fix = [{'literal_old': 'theorem sorried : double 2 = 4 := sorry', 'literal_new': 'theorem sorried : double 2 = 4 := rfl'}]
    res = C.generate(g2, p, str(tmp_path), what=('bundles',), patches=fix)
    assert res['patches_unused'] == []
    with pytest.raises(C.CarveError, match='sorry'):
        C.generate(g2, p, str(tmp_path / 'nopatch'), what=('bundles',))


def test_schedule_chunker_keeps_silent_simp_lemmas_visible(g):
    # sizedZero's embedded `by simp` uses the rfl simp lemma Space.size_eq with no trace in the term:
    # list scheduling by recorded dependencies alone may put the lemma in a bundle the definition's
    # bundle does not import (Erdős 3 v2, 2026-10-16: six bundles failed "simp made no progress")
    p = C.make_plan(g, ['CD.uses_sized'], budget=0.05, piece_size=10**6, bundle_budget=0.0001,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='S', chunker='schedule')
    where = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    assert 'CD.sizedZero' in where and 'CD.Space.size_eq' in where
    imps = {b['name']: set(b['imports']) for b in p['bundles']}

    def closure(n, seen=None):
        seen = set() if seen is None else seen
        for i in imps[n]:
            if i not in seen:
                seen.add(i)
                closure(i, seen)
        return seen
    b = where['CD.sizedZero']
    assert where['CD.Space.size_eq'] == b or where['CD.Space.size_eq'] in closure(b)


def test_scoped_notation_scope_is_read_from_both_forms():
    # Mathlib `scoped[X] cmd` names X from the root; core `scoped notation` uses the current namespace
    assert C.scoped_scope('scoped[Indicator] notation3 "𝟭_[" s "]" => s', 'OAI', 'scopedNS') == 'Indicator'
    assert C.scoped_scope("scoped[Combinatorics.Additive'] notation3:max \"E[\" s \"]\" => s",
                          'OAI.Finset', 'scopedNS') == "Combinatorics.Additive'"
    assert C.scoped_scope('scoped notation "⟪" x "⟫" => f x', 'CDScope', 'notation') == 'CDScope'
    assert C.scoped_scope('/-- doc -/ scoped infixl:71 " ○ " => f', 'A.B', 'mixfix') == 'A.B'
    assert C.scoped_scope('local notation "AUX" => auxOnly', 'CD.Aux', 'notation') is None
    assert C.scoped_scope('notation "AUX" => auxOnly', 'CD.Aux', 'notation') is None


def _scoped_key(g):
    ks = [k for k, nd in g.nodes.items() if nd.kind == 'notation']
    assert len(ks) == 1, ks
    return ks[0]


def test_a_scoped_notation_is_a_node_its_openers_depend_on(g):
    # a scoped notation lives in exactly one bundle, and whatever opens its scope must see that
    # bundle: `open scoped X` fails with "unknown namespace" otherwise (Erdős 3 v2, 2026-10-16)
    k = _scoped_key(g)
    nd = g.nodes[k]
    assert nd.module == 'CarveDev.Base' and not nd.theorem and nd.names == []
    assert 'CD.double' in nd.deps
    assert k in g.nodes['CD.viaScoped'].deps
    assert k not in g.nodes['CD.sizedZero'].deps          # same module, not in the scope


def test_a_scoped_notation_is_emitted_in_exactly_one_bundle(g, tmp_path):
    p = C.make_plan(g, ['CD.uses_scoped'], budget=0.05, piece_size=10**6, bundle_budget=0.0001,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='N', chunker='schedule')
    k = _scoped_key(g)
    where = {n: b['name'] for b in p['bundles'] for n in b['nodes']}
    assert k in where and 'CD.viaScoped' in where
    C.generate(g, p, str(tmp_path), what=('bundles',))
    carriers = [f.name for f in (tmp_path / 'lib').iterdir() if '"⟪"' in f.read_text()]
    assert carriers == ['Def_%s.lean' % where[k]]
    imps = {b['name']: set(b['imports']) for b in p['bundles']}

    def closure(n, seen=None):
        seen = set() if seen is None else seen
        for i in imps[n]:
            if i not in seen:
                seen.add(i)
                closure(i, seen)
        return seen
    b = where['CD.viaScoped']
    assert where[k] == b or where[k] in closure(b)


def test_a_binder_using_a_field_of_another_variable_goes_with_its_declaration(g):
    # `variable (hS : S.big)`: field notation on the variable S names CD.Space.big; a file without
    # it must drop the group (Erdős 3 v2 B109/B170 "Invalid field `UnitIntervalValued`")
    out = C.Carver(g).carve({'CD.Space.field_free'}, g.have_names({'CD.Space.field_free', 'CD.Space'}),
                            sorry={'CD.Space.field_free'})
    assert 'S.big' not in out
    assert 'theorem field_free' in out


def test_an_unused_local_notation_keeps_no_variable_alive(g):
    out = C.Carver(g).carve({'CD.note_free'}, g.have_names({'CD.note_free'}), sorry={'CD.note_free'})
    assert '"WZ"' not in out
    assert 'Wide' not in out
    assert 'theorem note_free' in out


def test_a_used_local_notation_stays(g):
    # the existing fixture: `local notation "DE" => double_eq` used by double_succ's proof
    out = C.Carver(g).carve({'CD.double_succ'}, g.have_names(set(g.closure({'CD.double_succ'}))))
    if re.search(r'\bDE\b', out.split('local notation "DE"')[-1]):
        assert 'local notation "DE"' in out


def test_repaired_declarations_take_the_dependencies_of_their_patched_proofs():
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    assert g2.nodes['CD.sorried'].sorry
    C.mark_repaired(g2, {'CD.sorried': ['CD.double_eq']})
    nd = g2.nodes['CD.sorried']
    assert not nd.sorry and 'CD.double_eq' in nd.deps
    C.mark_repaired(g2, ['CD.sorried'])                      # the plain list form still works
    with pytest.raises(C.CarveError):
        C.mark_repaired(g2, {'CD.sorried': ['CD.nonexistent']})


def test_an_open_shadowed_by_a_project_namespace_elsewhere_is_rooted(g):
    # Base's `open Nat` meant Lean's Nat; CD.Nat exists in Mid. A statement is appended to its
    # solution by the verifier, after whatever namespaces the solution declares, so the open must
    # say which Nat it means wherever it lands
    out = C.Carver(g).carve({'CD.succ_pos_cd'}, g.have_names({'CD.succ_pos_cd'}), sorry={'CD.succ_pos_cd'})
    assert re.search(r'^open _root_\.Nat$', out, re.M), out


def test_a_bundle_waits_for_every_piece_its_statements_rest_on():
    # Eilenberg–Ganea (2026-10-25): bundle OAIEGC001 imports the statement d1_basis_cert, whose
    # piece imports eleven block statements; the piece came back SKETCH_ACCEPTED, the statement
    # stayed Open until the blocks were proved, and the bundle was refused ("Imported platform
    # theorems must be Proved at submission time"). The bundle waits for the whole closure.
    plan = {'bundles': [{'name': 'B0', 'nodes': [], 'imports': []},
                        {'name': 'B1', 'nodes': [], 'imports': ['B0'], 'statements': ['S']}],
            'nodes': ['S', 'T', 'U', 'X'],
            'stubs': {'S': {'bundles': ['B0']}, 'T': {'bundles': ['B0']}, 'U': {'bundles': ['B0']},
                      'X': {'bundles': ['B0']}},
            'pieces': {'S': {'bundles': ['B0'], 'imports': ['T', 'E']},
                       'T': {'bundles': ['B0'], 'imports': ['U']},
                       'U': {'bundles': ['B0'], 'imports': []},
                       'X': {'bundles': ['B0'], 'imports': []}},
            'external': ['E']}
    deps = C.publish_order(plan, external=['E'])['deps']['bundle:B1']
    assert {'piece:S', 'piece:T', 'piece:U'} <= set(deps)
    assert 'piece:X' not in deps and 'piece:E' not in deps


def test_measured_bundle_times_rescale_the_estimates_of_their_declarations():
    cost = {'a': 1.0, 'b': 3.0, 'c': 2.0, 'd': 5.0}
    bundles = [{'name': 'X0', 'nodes': ['a', 'b']}, {'name': 'X1', 'nodes': ['c']}, {'name': 'X2', 'nodes': ['d']}]
    times = {'X0': {'secs': 25.0, 'ok': True}, 'X1': {'secs': 4.0, 'ok': True},
             'X2': {'secs': 0, 'ok': False}}
    out = C.calibrate_costs(cost, bundles, times, scale=1.5, overhead=5.0)
    assert out['a'] + out['b'] == pytest.approx((25.0 - 5.0) * 1.5)
    assert out['a'] / out['b'] == pytest.approx(1 / 3)       # shares within a bundle kept
    assert out['c'] == pytest.approx(0.5 * 1.5)                # floor: never below 0.5 s local
    assert out['d'] == 5.0                                     # failed: estimate unchanged
    assert cost['a'] == 1.0                                    # input not mutated


def test_kernel_decided_declarations_weigh_what_they_evaluate(g):
    # `by decide` / `decide +kernel` makes the kernel evaluate the terms the statement names; the
    # command itself is a hundred bytes. Shared by text size, oaiq-098's 3559 `decide +kernel`
    # lemmas (Planar packing CachedData) were planned as one 55 s bundle and took 2806 s.
    w = C.kernel_weights(g)
    assert w['CD.Co.rdef_pos'] == g.nodes['CD.Co.rdef'].size
    assert 'CD.Co.rdef' not in w and 'CD.main' not in w
    assert C.kernel_decided('by decide +kernel') and C.kernel_decided(':= by\n  decide (kernel := true)')
    assert C.kernel_decided('by native_decide') and C.kernel_decided('by fin_cases i <;> decide')
    assert not C.kernel_decided('by simp [decide_eq_true_eq]') and not C.kernel_decided('h.decide')


def test_module_costs_share_by_size_plus_kernel_weight():
    from types import SimpleNamespace as NS
    nodes = {'M.data': NS(size=900), 'M.lem': NS(size=100)}
    g = NS(by_module={'M': ['M.data', 'M.lem']}, nodes=nodes)
    plain = C.module_costs(g, {'M': 20.5}, scale=1.0)
    assert plain['M.lem'] == pytest.approx(2.0)
    out = C.module_costs(g, {'M': 20.5}, scale=1.0, kernel={'M.lem': 900})
    assert out['M.lem'] == pytest.approx(20.0 * 1000 / 1900)
    assert out['M.data'] + out['M.lem'] == pytest.approx(20.0)    # the module total is unchanged


def test_measured_times_keyed_as_carve_measure_writes_them():
    # carve_measure.py keys work/times.json by publish item (`bundle:OAIEG012`); calibrate_costs and
    # `carve.py split` looked bundles up by bare name, so Eilenberg–Ganea's 284 s bundle was never
    # split ("26 bundles -> 26", 2026-10-25)
    cost = {'a': 1.0, 'b': 3.0}
    bundles = [{'name': 'X0', 'nodes': ['a', 'b']}]
    out = C.calibrate_costs(cost, bundles, {'bundle:X0': {'secs': 25.0, 'ok': True}})
    assert out['a'] + out['b'] == pytest.approx((25.0 - 5.0) * 1.5)
    assert C.bundle_time({'bundle:X0': {'secs': 25.0, 'ok': True}}, 'X0')['secs'] == 25.0
    assert C.bundle_time({'X0': {'secs': 7.0, 'ok': True}}, 'X0')['secs'] == 7.0
    assert C.bundle_time({'piece:X0': {'secs': 7.0, 'ok': True}}, 'X0') is None
    assert C.slow_bundles(bundles + [{'name': 'X1', 'nodes': []}],
                          {'bundle:X0': {'secs': 61.0, 'ok': True},
                           'bundle:X1': {'secs': 99.0, 'ok': False}}, 60.0) == ['X0']


def test_a_variable_with_nothing_kept_after_it_goes(g):
    out = C.Carver(g).carve({'CD.trail_kept'}, g.have_names({'CD.trail_kept'}))
    assert 'variable (q : Nat)' in out
    assert 'Inhabited Wide' not in out


def test_binders_are_not_dropped_by_guessing(g):
    # the carver never guesses from text whether a binder group is needed (a field read by its
    # short name, B065; project names in it that no kept declaration uses, B066): both guesses
    # dropped binders a declaration needed (B107, B167, B248). It reads what Lean resolved: in
    # `(hF : ∀ k, (F k).big)` the field is CD.Space.big, which this file lacks, so the group goes
    # (the text alone could not tell, and the group was left for p2mlib.repair to cut)
    out = C.Carver(g).carve({'CD.Space.paren_free'}, g.have_names({'CD.Space.paren_free', 'CD.Space'}),
                            sorry={'CD.Space.paren_free'})
    assert '(F k).big' not in out and 'theorem paren_free' in out
    out = C.Carver(g).carve({'CD.Space.paren_free'},
                            g.have_names({'CD.Space.paren_free', 'CD.Space', 'CD.Space.big'}),
                            sorry={'CD.Space.paren_free'})
    assert '(F k).big' in out
    out = C.Carver(g).carve({'CD.unused_var_free'}, g.have_names({'CD.unused_var_free', 'CD.double'}))
    assert '(hq :' in out and '(hk :' in out


def test_a_variable_group_a_kept_declaration_uses_stays(g):
    have = g.have_names({'CD.uses_hk', 'CD.double'})
    out = C.Carver(g).carve({'CD.uses_hk'}, have, sorry={'CD.uses_hk'})
    assert 'variable (hk : double k0 = k0)' in out
    assert 'k0' in out


def test_a_field_of_a_local_does_not_count_as_a_project_constant_for_variable_use(g):
    have = g.have_names({'CD.uses_hk1'})
    out = C.Carver(g).carve({'CD.uses_hk1'}, have, sorry={'CD.uses_hk1'})
    assert '(hk1 : k1.succ = k1 + 1)' in out


def test_a_field_after_a_parenthesis_does_not_count_for_variable_use(g):
    # CD.pred is in the file (B167: VectorPolynomial.map was), so only the variable-use rule is
    # tested: with CD.pred absent the short-name field rule of B065 would drop the group, a
    # known false positive of reading fields by short name
    out = C.Carver(g).carve({'CD.uses_hk2'}, g.have_names({'CD.uses_hk2', 'CD.pred'}),
                            sorry={'CD.uses_hk2'})
    assert '(hk2 : (k1 + 1).pred = k1)' in out


def test_an_open_before_its_namespace_is_created_in_the_same_module_is_rooted(g):
    out = C.Carver(g).carve({'CD.natAbs_cd'}, g.have_names({'CD.natAbs_cd'}), sorry={'CD.natAbs_cd'})
    assert re.search(r'^open _root_\.Int$', out, re.M), out


def test_a_dotted_declaration_reads_its_body_in_its_own_namespace(g):
    assert 'CD.Space.size_eq' in g.nodes['CD.Space.cd_unused_simp'].deps


def test_a_local_instance_in_scope_that_nothing_kept_uses_stays_out(g):
    # every local instance in scope used to come back; Lean's record says no_inst_use never used
    # cdLocalInst, while uses_local_inst's statement did (`default : Wide`, instance search)
    out = C.Carver(g).carve({'CD.no_inst_use'}, g.have_names({'CD.no_inst_use', 'CD.Wide'}))
    assert 'theorem no_inst_use' in out and not re.search(r'^local instance', out, re.M), out
    out = C.Carver(g).carve({'CD.no_inst_use', 'CD.uses_local_inst'},
                            g.have_names({'CD.no_inst_use', 'CD.uses_local_inst', 'CD.Wide'}))
    assert out.count('local instance cdLocalInst_r') == 1
    assert out.index('local instance cdLocalInst_r') < out.index('theorem uses_local_inst')
    assert 'CD.cdLocalInst' in g.nodes['CD.uses_local_inst'].sig


def test_a_named_local_instance_not_imported_is_emitted_again_under_a_unique_name(g):
    out = C.Carver(g).carve({'CD.uses_local_inst'}, g.have_names({'CD.uses_local_inst', 'CD.Wide'}),
                            sorry={'CD.uses_local_inst'})
    m = re.search(r'^local instance (cdLocalInst_r\w+) : Inhabited Wide', out, re.M)
    assert m, out
    assert not re.search(r'^local instance cdLocalInst :', out, re.M)


def test_split_bundles_cuts_only_the_slow_ones_and_keeps_the_rest(g):
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=10.0,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='S', chunker='schedule')
    big = max(p['bundles'], key=lambda b: len(b['nodes']))
    assert len(big['nodes']) >= 2
    times = {b['name']: {'secs': 100.0 if b is big else 10.0, 'ok': True} for b in p['bundles']}
    cost = C.calibrate_costs(C.size_costs(g, bytes_per_second=10000), p['bundles'], times,
                             scale=1.5, overhead=5.0)
    q = C.split_bundles(g, p, [big['name']], cost, budget=90.0, bundle_prefix='S')
    old = {b['name']: b for b in p['bundles']}
    new = {b['name']: b for b in q['bundles']}
    for n, b in old.items():                       # the others: same declarations, same names
        if n != big['name']:
            assert new[n]['nodes'] == b['nodes']
    parts = [b for b in q['bundles'] if b['name'] not in old or b['name'] == big['name']]
    assert len(parts) >= 2 and big['name'] in new
    assert sorted(k for b in parts for k in b['nodes']) == sorted(big['nodes'])
    assert all(sum(cost[k] for k in b['nodes']) <= 90.0 * 1.15 for b in parts)
    assert C.check_plan(g, q) == []
    pos = {b['name']: i for i, b in enumerate(q['bundles'])}
    assert all(pos[i] < pos[b['name']] for b in q['bundles'] for i in b['imports'])


def test_split_bundles_ignores_a_guessed_simp_edge_against_the_plan_order(g, monkeypatch):
    # q249: implicit_deps said a declaration of the live first bundle "may use" simp lemmas of later
    # bundles (it compiled without them); split_bundles counted the guess and raised "bundle split
    # made an import cycle". A guessed edge counts only toward a bundle the old one already imported.
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='S', chunker='schedule')
    last = next(b for b in reversed(p['bundles']) if b['imports'])
    first = next(b for b in p['bundles'] if b['name'] == last['imports'][0])
    k, d = first['nodes'][0], last['nodes'][-1]      # first <- last: the guess closes a cycle
    real = C.implicit_deps
    monkeypatch.setattr(C, 'implicit_deps', lambda *a: {**real(*a), k: real(*a).get(k, set()) | {d}})
    big = max(p['bundles'], key=lambda b: len(b['nodes']))
    q = C.split_bundles(g, p, [big['name']], C.size_costs(g, bytes_per_second=10000), budget=0.001,
                        bundle_prefix='S')
    pos = {b['name']: i for i, b in enumerate(q['bundles'])}
    assert all(pos[i] < pos[b['name']] for b in q['bundles'] for i in b['imports'])
    # the same for a recorded dependency added after the bundle was published (q249: global-notation
    # nodes, text-detected since e208fd3)
    monkeypatch.setattr(C, 'implicit_deps', real)
    monkeypatch.setattr(g.nodes[k], 'deps', g.nodes[k].deps | {d})
    q = C.split_bundles(g, p, [big['name']], C.size_costs(g, bytes_per_second=10000), budget=0.001,
                        bundle_prefix='S')
    pos = {b['name']: i for i, b in enumerate(q['bundles'])}
    assert all(pos[i] < pos[b['name']] for b in q['bundles'] for i in b['imports'])


def test_a_local_instance_comes_back_before_a_variable_that_needs_it(g):
    out = C.Carver(g).carve({'CD.uses_hdef'}, g.have_names({'CD.uses_hdef', 'CD.Wide'}),
                            sorry={'CD.uses_hdef'})
    i = out.find('local instance cdLocalInst_r')
    j = out.find('variable (hdef')
    assert i >= 0 and j >= 0 and i < j, out


def test_dot_notation_uses_of_a_renamed_statement_are_renamed(g):
    have = g.have_names({'CD.uses_dot_thm', 'CD.Space.coord_eq', 'CD.Space.coord', 'CD.Space'})
    out = C.Carver(g).carve({'CD.uses_dot_thm'}, have, rename={'CD.Space.coord_eq': 'coord_eq_s2'})
    assert 'A.coord_eq_s2' in out and '(id A).coord_eq_s2' in out, out


def test_a_notation_used_by_a_re_emitted_local_instance_stays(g):
    out = C.Carver(g).carve({'CD.uses_hdef2'}, g.have_names({'CD.uses_hdef2', 'CD.Wide'}),
                            sorry={'CD.uses_hdef2'})
    i, j = out.find('local notation "WD"'), out.find('local instance cdLocalInst2_r')
    assert i >= 0 and j >= 0 and i < j, out


def test_an_open_reading_a_namespace_through_an_earlier_open_keeps_it(g):
    # Kaplansky 2026-10-18: `open _root_.SimpleGraph _root_.OAI.SimpleGraph Walk` in ReducedWalks
    # meant (also) SimpleGraph.Walk; carving away OAI.SimpleGraph.Walk dropped the token and the
    # bundle lost `length_eq_zero_iff`. Here `open _root_.List Perm` also opens List.Perm
    out = C.Carver(g).carve({'CD.perm_length_cd'}, g.have_names({'CD.perm_length_cd'}))
    m = re.search(r'^open _root_\.List (\S+)$', out, re.M)
    assert m and m.group(1) in ('Perm', '_root_.List.Perm'), out


def test_a_long_open_reads_later_tokens_without_doubling_its_candidates():
    # q247 2026-11-11: every reading of every token became a prefix for the next, 2^k strings for an
    # `open` of k tokens (carve gen at 40 GiB on one stub). Only readings under a known namespace
    # can lead anywhere; one that does (through an earlier token's reading) is still found
    from types import SimpleNamespace as NS
    k = 60
    toks = ['Mathlib%d' % i for i in range(k - 1)] + ['Q']
    text = ('open ' + ' '.join(toks)).encode()
    idents, pos = [], len('open ')
    for t in toks:
        idents.append({'role': 'open', 'name': t, 'start': pos, 'end': pos + len(t)})
        pos += len(t) + 1
    g = NS(proj_ns={'P', 'P.Q'}, ext_ns=set(), ns_stems={'P', 'P.Q'},
           scope_opens=lambda info, c, m: ['P'],
           ns_existed=lambda x, m, before=None: x in ('P', 'P.Q'))
    car = C.Carver.__new__(C.Carver)
    car.g, car.alive_pos = g, {}
    c = NS(idents=idents, namespace='', index=5)
    assert car._open(NS(text_bytes=text), c, 'M', {'P', 'P.Q'}, (0, len(text))) == []
    # P.Q is gone from the carved file: its token goes
    r = car._open(NS(text_bytes=text), c, 'M', {'P'}, (0, len(text)))
    assert r == [(idents[-1]['start'], len(text), '')]


def test_renaming_a_declaration_leaves_a_same_named_lean_declaration_alone(g):
    # Kaplansky 2026-10-18: renaming MultipleHNN.of_injective to of_injective_oai also renamed
    # Mathlib's HNNExtension.of_injective, read as dot notation on a local by its short name
    have = g.have_names({'CD.uses_core_succ', 'CD.Pkg.succ_le_succ'})
    out = C.Carver(g).carve({'CD.uses_core_succ'}, have, rename={'CD.Pkg.succ_le_succ': 'succ_le_succ_oai'})
    assert 'Nat.succ_le_succ h' in out and 'succ_le_succ_oai' not in out, out


# ---------------------------------------------------------------- fields and same-short-name names
# (CarveDev/Fields.lean; the three carver bugs of 2026-10-23's plain carves)

def test_a_field_token_is_not_read_as_a_namespace_constant(g):
    # PosteriorReplicas: `(E.rules ω).fixed_quadratic_memory` gave a false import of the theorem
    # OAI.PosteriorRegression.fixed_quadratic_memory. Here `(o.inner 0).fqm` is Inner.fqm, not CD.fqm
    deps = g.nodes['CD.Outer.fqm'].deps
    assert 'CD.Inner.fqm' in deps and 'CD.fqm' not in deps
    # `(k1 + 1).pred` is Nat.pred, not the project's CD.pred
    assert 'CD.pred' not in g.nodes['CD.uses_hk2'].deps


def test_dot_notation_needs_the_constant_or_its_type_in_the_term_even_in_a_shared_namespace(g):
    # PosteriorReplicas: a project namespace that is also a namespace of a published external
    # bundle (ext_ns) let a short-name reading through without the compiled-constant check
    g2 = C.Graph(g.consts, g.imports, set(g.ext_ns) | {'CD'}, g.infos)
    deps = g2.nodes['CD.outer_dot'].deps
    assert 'CD.Outer.fqm' in deps and 'CD.fqm' not in deps
    # genuine dot-notation dependencies stay
    assert 'CD.Outer.cp' in g2.nodes['CD.uses_outer_cp'].deps
    assert 'CD.Space.coord_eq' in g2.nodes['CD.size_via_coord'].deps


def test_renaming_leaves_a_namespaced_reference_to_another_declaration_alone(g):
    # Problem355: renaming AuxiliaryZeroCount.weighted_count_le_log also renamed the reference
    # `ZeroGlobalCount.weighted_count_le_log` inside it (the head is a namespace, not a local)
    have = g.have_names({'CD.AZ.wcl', 'CD.ZG.wcl'})
    out = C.Carver(g).carve({'CD.AZ.wcl'}, have, rename={'CD.AZ.wcl': 'wcl_oai'})
    assert 'theorem wcl_oai' in out and 'apply ZG.wcl\n' in out, out


def test_renaming_leaves_a_same_short_name_definition_in_the_statement_alone(g):
    # PermanentBorder: renaming HasBorderDeterminant.coefficientPolynomial also renamed the
    # definition `coefficientPolynomial` in its own statement, where Lean cannot read the
    # declaration being declared
    have = g.have_names({'CD.Outer.cp', 'CD.cp', 'CD.Outer', 'CD.Inner'})
    out = C.Carver(g).carve({'CD.Outer.cp'}, have, rename={'CD.Outer.cp': 'cp_oai'})
    assert 'theorem Outer.cp_oai' in out and ': cp (o.inner 0).val' in out, out
    # a genuine dot-notation use of the renamed declaration is still renamed
    have = g.have_names({'CD.uses_outer_cp', 'CD.Outer.cp', 'CD.cp', 'CD.Outer', 'CD.Inner'})
    out = C.Carver(g).carve({'CD.uses_outer_cp'}, have, rename={'CD.Outer.cp': 'cp_oai'})
    assert ':= o.cp_oai' in out and 'cp (o.inner 0).val = ' in out, out


def test_generate_refuses_a_file_the_soundness_guard_would_refuse(g, plan, tmp_path):
    # WLTime (2026-10-23): a bundle kept OpenAI's `def prelude`; the platform's soundness guard
    # refuses the token `prelude` even as an identifier, found only on publishing (compile_error)
    pt = [{'literal_old': 'def double (n : Nat)', 'literal_new': 'def prelude (n : Nat) : Nat := n\ndef double (n : Nat)'}]
    with pytest.raises(C.CarveError, match='prelude'):
        C.generate(g, plan, str(tmp_path / 'out'), patches=pt)


# ---------------------------------------------------------------- exports and instances across modules

def _section(txt, module):
    """The text of one module's section in a carved file."""
    i = txt.index('-- module %s\n' % module)
    j = txt.find('\nsection\n-- module ', i)
    return txt[i:j if j >= 0 else len(txt)]


def _propc_plan(g):
    return C.make_plan(g, ['CD.LI.uses_propc_a', 'CD.LI.uses_propc_b', 'CD.LI.uses_propc_sig',
                           'CD.LI.uses_propc_sig_b'], budget=100, bundle_budget=100,
                       cost=C.size_costs(g), bundle_prefix='Q', chunker='schedule')


def test_an_anonymous_local_instance_whose_name_another_module_took_comes_back(g):
    # Problem340 (2026-10-24): sibling modules each declared `local instance : Fact ((0 : ℝ) < 100)`;
    # an instance of a Prop class is a theorem, Lean lets two modules declare the same one, and
    # both got one generated name. The declaration graph keeps one constant per name, so the other
    # module's command was nobody's node and never came back for its declarations: the pieces
    # failed (a global instance was patched in by hand).
    assert 'CD.LI.instPropCOfNatNat' in g.nodes          # InstA's; InstB's command has no node
    p = _propc_plan(g)
    for n, mod in (('CD.LI.uses_propc_a', 'CarveDev.InstA'), ('CD.LI.uses_propc_b', 'CarveDev.InstB'),
                   ('CD.LI.uses_propc_sig', 'CarveDev.InstA'), ('CD.LI.uses_propc_sig_b', 'CarveDev.InstB')):
        piece, stub = C.gen_piece(g, p, n), C.gen_stub(g, p, n)
        # a statement stub carries the instance only when its statement needs it (`needsPropC 3`:
        # instance search, no name in the text); `PropC 3 := inferInstance` needs it in its proof only
        texts = [(piece, _section(piece, mod))] + ([(stub, stub)] if '_sig' in n else [])
        # in force again: its command re-emitted, or (InstA's, which a bundle carries for the
        # statements needing it) re-activated from the bundle
        for txt, sec in texts:
            m = re.search(r'^(local instance \S+ : PropC 3|attribute \[local instance\] \S*instPropC)', sec, re.M)
            assert m, txt
            assert m.start() < sec.index('theorem uses_propc')
        if '_sig' not in n:
            assert 'local instance' not in stub, stub


def test_a_local_instance_of_a_prop_class_comes_back_for_every_proof_in_its_scope():
    # q237-nodal-sets (2026-11-10): 22 modules declare `local instance : Fact (Module.finrank ℝ AmbientBase =
    # 4+1)` (anonymous, or named by the port); `centeredSphereChart_source` (`stereographic'_source (-p)`) and
    # three more needed theirs, but nothing recorded a use (the elaborated terms name none, and no class problem
    # matched), so two bundles and two pieces lost it: "failed to synthesize Fact …". An instance of a Prop class
    # carries no data: put back in force where it was in force in the port, it cannot change a term, only which
    # proof instance search finds. So it comes back for every kept proof in its scope; a statement stub still
    # gets it only on a record of its statement's use (Problem340 above). Here InstA's and InstB's `PropC 3`
    # with every record of uses_propc_a's and uses_propc_b's use removed.
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    for t in ('CD.LI.uses_propc_a', 'CD.LI.uses_propc_b'):
        user = g.nodes[t]
        c = g.infos[user.module].commands[user.cmd]
        c.insts = c.sig_insts = []
        for f in ('inst_keys', 'used_keys', 'sig_used_keys'):
            setattr(c, f, [x for x in getattr(c, f) or () if not x.startswith('CD.LI.PropC')])
        for n in user.names:
            for f in ('t', 'v'):
                g.consts[n][f] = [x for x in g.consts[n][f] if x != 'CD.LI.instPropCOfNatNat']
        g.nodes[t].deps.discard('CD.LI.instPropCOfNatNat')
    p = _propc_plan(g)
    for n, mod in (('CD.LI.uses_propc_a', 'CarveDev.InstA'), ('CD.LI.uses_propc_b', 'CarveDev.InstB')):
        piece = C.gen_piece(g, p, n)
        sec = _section(piece, mod)
        m = re.search(r'^(local instance \S+ : PropC 3|attribute \[local instance\] \S*instPropC)', sec, re.M)
        assert m and m.start() < sec.index('theorem uses_propc'), piece
        assert 'local instance' not in C.gen_stub(g, p, n)
    # a data class's local instance with no record still stays out (dq_for's Dq, its class unnamed by the text)
    g = _unrecorded_dq_for()
    nd = g.nodes['CD.LF.dq_for']
    g.infos[nd.module].commands[nd.cmd].resolved = [r for r in g.infos[nd.module].commands[nd.cmd].resolved
                                                    if not r[2].startswith('CD.LC.Dq')]
    keep = {'CD.LC.Dq', 'CD.LF.dq_for'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep)), 'CarveDev.LocalFor')
    assert not re.search(r'^(local instance|attribute \[local instance\])', sec, re.M), sec


@pytest.mark.lean
def test_local_instances_sharing_a_name_compile(g, tmp_path):
    _compile_in_publish_order(g, _propc_plan(g), tmp_path)


def _export_plan():
    t = 'CD.Ex.word_len'
    return {'bundles': [{'name': 'E0', 'nodes': ['CD.Ex.Word', 'CD.Ex.Word.len'], 'imports': []},
                        {'name': 'E1', 'nodes': ['CD.Ex.Coding', 'CD.Ex.instCodingNat'], 'imports': []}],
            'nodes': [t], 'external_defs': {}, 'external': [],
            'stubs': {t: {'bundles': ['E0']}},
            'pieces': {t: {'keep': [t], 'imports': [], 'bundles': ['E0']}}}


def test_an_export_goes_where_its_namespace_exists(g):
    # RationalHitting (2026-10-24): `export Coding (code)` stayed in bundle OAIQWRHT000 with the rest
    # of its namespace block, but the class Coding was in OAIQWRHT001, which 000 does not import:
    # "unknown namespace `Coding`". An export, like an open, needs its namespace in the file.
    p = _export_plan()
    assert C.check_plan(g, p) == []
    e0, e1 = C.gen_bundle(g, p, 'E0'), C.gen_bundle(g, p, 'E1')
    assert not re.search(r'^export', e0, re.M) and 'structure Word' in e0
    assert re.search(r'^export Coding \(code\)$', e1, re.M)
    for txt in (C.gen_stub(g, p, 'CD.Ex.word_len'), C.gen_piece(g, p, 'CD.Ex.word_len')):
        assert not re.search(r'^export', txt, re.M)


def test_a_published_name_has_no_question_or_exclamation_mark():
    # q888 (2026-12-23): `theorem absDegree?_flag` became Theorems.Thm_…_absDegree?_flag_q888, "module name …
    # is not portable: contains character '?'" at the first line of the statement and of every piece importing it
    p = {'statement_suffix': '_q9'}
    assert C.statement_name(p, 'A.B.absDegree?_flag') == 'A.B.absDegreeQ_flag_q9'
    assert C.statement_name({}, 'A.get!_eq') == 'A.getE_eq'
    assert C._stmt_renames(None, {}, ['A.get!_eq', 'A.b']) == {'A.get!_eq': 'getE_eq'}
    assert C.statement_name({'external': ['A.get!_eq']}, 'A.get!_eq') == 'A.get!_eq'      # someone else's: as it is


def test_an_export_is_judged_by_the_declarations_it_names_not_by_a_namesake_namespace(g):
    # q888 (Yamabe Def_OAIQ888YS031, 2026-12-23): `export Geometry (panelMetric …)` of the class
    # `OAI.Yamabe.Surgery.Pants.Geometry`, carved into a later bundle, stayed because `OAI.Geometry` was a
    # namespace of the file: "Unknown constant `OAI.Geometry.panelMetric`".
    m = 'CarveDev.InstBase'
    info = g.infos[m]
    c = next(c for c in info.commands if c.short_kind == 'export')
    code = next(n for x in C.prefixes(c.namespace) for n in g.pub.get(C.join(x, 'Coding.code'), ()))
    namesake = c.namespace.split('.')[0] + '.Coding'
    assert namesake + '.code' != C.pubname(code)
    opens = g.scope_opens(info, c, m)
    cv = C.Carver(g)
    assert cv._export(info, c, m, set(), {namesake}, opens) is None
    real = C.pubname(code).rsplit('.', 1)[0]
    assert cv._export(info, c, m, {C.pubname(code)}, {namesake, real}, opens) == []


@pytest.mark.lean
def test_exports_compile(g, tmp_path):
    _compile_in_publish_order(g, _export_plan(), tmp_path)


def test_an_instance_a_module_never_saw_is_hidden_again(g):
    # RationalHitting (2026-10-24): the instance witnessCharZero (Generator.lean) reached the carved
    # list_hits piece's Certificates.lean declarations through a bundle; `algebraMap ℚ` elaborated
    # through it there, and a `rwa [RingHom.ext_rat …]` no longer matched (a post-carve patch).
    # Here box_default (InstBase) is `rfl` only with boxInhabitedA: InstLate's later boxInhabited,
    # in the same bundle, would win. The module's section hides it: `attribute [-instance]`.
    p = _leak_plan()
    for txt in (C.gen_piece(g, p, 'CD.LI.box_default'), C.gen_stub(g, p, 'CD.LI.box_default')):
        sec = _section(txt, 'CarveDev.InstBase') if '-- module' in txt else txt
        m = re.search(r'^attribute \[-instance\] (.*)$', sec, re.M)
        assert m and '_root_.CD.LI.boxInhabited' in m.group(1).split(), txt
        assert '_root_.CD.LI.boxInhabitedA' not in m.group(1).split()
    # an instance of the declaration's own module, declared after it, cannot be hidden: reported
    leaks = C.instance_leaks(g, p)
    assert ('piece:CD.LI.late_default', 'CD.LI.late_default', 'CD.LI.boxInhabited') in leaks
    assert not [x for x in leaks if x[1] != 'CD.LI.late_default']
    assert not C._global_instance(g, 'CD.LI.instPropCOfNatNat')
    assert C.leak_summary(leaks) == ['CD.LI.boxInhabited: 1 declaration in 2 files '
                                     '(piece:CD.LI.late_default, statement:CD.LI.late_default)']
    # the filter: InstLate's box-free declarations, or one whose problems no Inhabited answers,
    # are not reported even when later instances show
    p['bundles'][0]['nodes'].remove('CD.LI.boxInhabited')
    assert C.instance_leaks(g, p) == []


def test_only_external_instances_the_file_imports_are_hidden(g):
    # Eilenberg–Ganea (2026-10-24): every bundle, statement and piece hid the StdSimplex shim's
    # instances (`attribute [-instance] _root_.Convexity.StdSimplex.instInhabited …`), external
    # definitions of Def_OAIStdSimplexCompat, which most files do not import: "Unknown constant".
    # A file's names are its imports' names, external definitions included only through the
    # external bundles it (or a bundle or statement it imports) actually imports.
    p = _leak_plan()
    for k in ('CD.LI.boxInhabited', 'CD.LI.defaultBox'):     # defaultBox uses boxInhabited
        p['bundles'][0]['nodes'].remove(k)
    p['external_defs'] = {'CD.LI.boxInhabited': 'Definitions.Def_Other'}
    for txt in (C.gen_piece(g, p, 'CD.LI.box_default'), C.gen_stub(g, p, 'CD.LI.box_default'),
                C.gen_bundle(g, p, 'L0')):
        assert 'Def_Other' not in txt, txt
        assert not re.search(r'^attribute \[-instance\].*boxInhabited(?!A)', txt, re.M), txt
    # imported (here: every bundle declaration is external, in the one external bundle), it is
    # visible and hidden again as before
    q = _leak_plan()
    q['external_defs'] = {k: 'Definitions.Def_Ext' for k in q['bundles'][0]['nodes']}
    q['bundles'] = []
    for k in q['stubs']:
        q['stubs'][k]['bundles'] = []
        q['pieces'][k]['bundles'] = []
    txt = C.gen_piece(g, q, 'CD.LI.box_default')
    assert 'import Definitions.Def_Ext' in txt
    m = re.search(r'^attribute \[-instance\] (.*)$', txt, re.M)
    assert m and '_root_.CD.LI.boxInhabited' in m.group(1).split(), txt


def _leak_plan():
    ts = ['CD.LI.box_default', 'CD.LI.box_get', 'CD.LI.box_default_local', 'CD.LI.late_default']
    return {'bundles': [{'name': 'L0', 'nodes': ['CD.LI.Box', 'CD.LI.Box.get', 'CD.LI.boxInhabited',
                                                 'CD.LI.boxInhabitedA', 'CD.LI.defaultBox'], 'imports': []}],
            'nodes': ts, 'external_defs': {}, 'external': [],
            'stubs': {x: {'bundles': ['L0']} for x in ts},
            'pieces': {x: {'keep': [x], 'imports': [], 'bundles': ['L0']} for x in ts}}


@pytest.mark.lean
def test_hidden_instances_compile(g, tmp_path):
    p = _leak_plan()
    for t in ('CD.LI.late_default',):            # the unhidable leak: its rfl fails
        p['nodes'].remove(t)
        del p['stubs'][t], p['pieces'][t]
    _compile_in_publish_order(g, p, tmp_path)


def test_names_declared_or_naming_a_case_are_never_written_in_full(g):
    # RationalHitting (2026-10-24): the constructor `| transfer (a b : K) …` of `Eval`, whose name
    # is also a definition in the file, was pinned to `| _root_.….Eval.transfer` (a constructor name
    # is a binder: Lean records it, but it is no reference). PermanentBorder: `| zero =>` of
    # `induction … with` was pinned to `| _root_.Nat.zero` ("Invalid alternative name")
    out = C.Carver(g).carve({'CD.Step'}, g.have_names({'CD.Step', 'CD.transfer'}))
    assert '  | transfer (n : Nat) : Step n (transfer n)' in out, out
    have = g.have_names({'CD.Tree.size_pos', 'CD.Tree', 'CD.Tree.size', 'CD.Other.leaf'})
    out = C.Carver(g).carve({'CD.Tree.size_pos'}, have)
    assert '  | leaf => exact Nat.one_pos' in out, out
    # `| @leaf =>` too (RationalHitting list_hits: `| @_root_.….Formula.Eval.inv h a … =>`)
    out = C.Carver(g).carve({"CD.Tree.size_pos'"}, have | {'CD.Tree.size_pos'})
    assert '  | @leaf => exact Nat.one_pos' in out, out
    # the case name is Lean's CD.Tree.leaf, the opened CD.Other.leaf would be the text's reading
    c = g.infos['CarveDev.Fields'].commands[g.nodes['CD.Tree.size_pos'].cmd]
    leaf = next(i for i in c.idents if i['name'] == 'leaf')
    assert C._alternative_name(g.infos['CarveDev.Fields'], leaf)


@pytest.fixture(scope='module')
def g_text():
    """The fixture graph with Lean's records removed: every identifier read from text, as for a
    module the elaborated port has no record of (the fallback)."""
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    for info in g2.infos.values():
        for c in info.commands:
            c.resolved = c.insts = c.sig_insts = c.inst_keys = c.declares = None
            c.declares_kinds = c.kinds_used = c.used_keys = c.sig_used_keys = None
    return C.Graph(g2.consts, g2.imports, g2.ext_ns, g2.infos)


def test_a_case_name_read_from_text_is_not_written_in_full(g_text):
    # OAIQ895SHA644 (q900, 2026-12-26): `induction z using El.ind with | view p hp =>`, no record for `view`: the text
    # rules read a constant into the case name and wrote `| _root_.….HX.Obj.view p hp` ("Invalid alternative name")
    info, node = g_text.infos['CarveDev.Fields'], g_text.nodes['CD.Tree.size_pos']
    c = info.commands[node.cmd]
    leaf = next(i for i in c.idents if i['name'] == 'leaf')
    assert g_text.reading(info, c, leaf) is None                     # the fallback
    cv = C.Carver(g_text)
    seen = []
    # what the module saw is one constant, what the file holds is another: the case that is written in full
    hits = lambda tok, ns, opens, ok: (seen.append(tok), (['CD.Other.leaf'] if len(seen) % 2 else ['CD.Tree.leaf'], 0))[1]
    real, g_text.lean_hits = g_text.lean_hits, hits
    try:
        leaf['role'], role = 'ref', leaf['role']
        edits = cv._pin_edits(info, c, node.module, set(), [], c.end.byte, set())
    finally:
        g_text.lean_hits, leaf['role'] = real, role
    assert not [e for e in edits if e[0] == leaf['start']], edits


def test_a_bracketed_fun_before_with_does_not_make_the_cases_patterns():
    # q685 2026-12-30: `cases h : table e (fun i => (t i).head) with | two => …` was taken for alternatives of the `fun`, and
    # became `| _root_.….TapeChoice.two =>` ("Invalid alternative name")
    from types import SimpleNamespace as S
    def head(text):
        b = text.encode()
        return C._match_pattern_head(S(text_bytes=b), {'start': b.index(b'two'), 'end': b.index(b'two') + 3})
    assert not head('  cases h : table e (fun i => (t i).head) with\n  | one => a\n  | two => b\n')
    assert not head('  cases h : f ⟨fun i => t i, [fun j => j]⟩ with\n  | two => b\n')
    assert head('  match h : table e (fun i => (t i).head) with\n  | one => a\n  | two => b\n')
    assert head('  exact (f fun i => match i with\n    | one => a\n    | two => b)\n')
    assert head('  cases h : g (fun i => match i with | one => a | two => b)\n')


def test_the_text_reading_remains_the_logged_fallback(g, g_text):
    # with records nothing is read from text in the fixture, but for the other names of a notation body that does not
    # elaborate where it stands (HygNote: `pair … room`, `room` a variable declared further down)
    assert {(os.path.basename(f), n) for f, _, n in g.fallbacks} == {('HygNote.lean', 'pair')}
    # without them, the text rules of 2026-10-16..23 still decide, and each guess is logged
    assert 'CD.Space.coord_eq' in g_text.nodes['CD.size_via_coord'].deps          # B024
    assert 'CD.Wide.succ' not in g_text.nodes['CD.uses_hk1'].deps                   # UniversalFInfinity
    assert 'CD.double_eq' in g_text.nodes['CD.size_zero'].deps                     # notation by scope
    deps = g_text.nodes['CD.Outer.fqm'].deps                                        # PosteriorReplicas
    assert 'CD.Inner.fqm' in deps and 'CD.fqm' not in deps
    assert g_text.fallbacks and all(len(x) == 3 for x in g_text.fallbacks)
    have = g_text.have_names({'CD.AZ.wcl', 'CD.ZG.wcl'})                           # Problem355
    out = C.Carver(g_text).carve({'CD.AZ.wcl'}, have, rename={'CD.AZ.wcl': 'wcl_oai'})
    assert 'theorem wcl_oai' in out and 'apply ZG.wcl\n' in out, out
    # every local instance in scope comes back, used or not (the rule before the records)
    out = C.Carver(g_text).carve({'CD.no_inst_use'}, g_text.have_names({'CD.no_inst_use', 'CD.Wide'}))
    assert re.search(r'^local instance cdLocalInst_r', out, re.M), out


# ---------------------------------------------------------------- coercions and foreign attributes

def _coer_plan(g, targets, bundle_budget=100):
    return C.make_plan(g, targets, budget=100, bundle_budget=bundle_budget,
                       cost=C.size_costs(g), bundle_prefix='CO', chunker='schedule')


def test_a_coercion_instance_that_elaborates_away_is_a_dependency(g):
    # Kirchberg–Rørdam (batch 3): `↑p` elaborates to `p.carrier` and `f n` to `f.toFun n`, so the
    # CoeSort/CoeFun instances were in no constant and no record, and the bundles lost them
    # ("Function expected"); the agent pinned them by hand
    assert 'CD.Co.instCoeSortPackType' in g.nodes['CD.Co.Pack.first'].deps
    assert 'CD.Co.coeFnFn' in g.nodes['CD.Co.fn_double_apply'].deps
    # in the statement's binders and type too
    assert 'CD.Co.instCoeSortPackType' in g.nodes['CD.Co.Pack.first'].sig
    # a declaration that does not use the coerced function does not need the instance
    assert 'CD.Co.coeFnFn' not in g.nodes['CD.Co.rdef'].deps
    assert 'CD.Co.instCoeSortPackType' not in g.nodes['CD.Co.Fn.double'].deps


def test_a_coercion_instance_on_an_abbreviated_subtype_is_a_dependency(g):
    # Elasticity (oaiq-006): `instance : CoeFun Test _ := ⟨fun f => f.val⟩` on `abbrev Test := {f // …}`;
    # its value names `Test` only (Subtype.val is a projection), so the wrapped-function rule saw nothing
    inst = [k for k in g.nodes if 'instCoeFun' in k and 'Tst' in k]
    assert len(inst) == 1, inst
    assert inst[0] in g.nodes['CD.Co.Tst.ev'].deps
    assert inst[0] not in g.nodes['CD.Co.rdef'].deps
    assert inst[0] not in g.nodes['CD.Co.Tst'].deps


def test_the_bundle_of_a_coerced_declaration_carries_the_coercion_instance(g):
    p = _coer_plan(g, ['CD.Co.fn_double_apply'])
    holders = {n for b in p['bundles'] for n in b['nodes']}
    assert {'CD.Co.coeFnFn', 'CD.Co.Fn.double'} <= holders


@pytest.mark.lean
def test_coercion_instances_compile(g, tmp_path):
    _compile_in_publish_order(g, _coer_plan(g, ['CD.Co.fn_double_apply', 'CD.Co.pack_first_eq']), tmp_path)


def test_a_global_attribute_the_file_may_not_set_is_not_repeated_where_a_bundle_carries_it(g):
    # `attribute [instance_reducible] rdef` on a declaration a bundle defines: Lean refuses it in
    # another file ("failed to set reducibility status, `rdef` has not been defined in this file,
    # consider using the `local` modifier"). The carver knew only reducible/irreducible/semireducible.
    keep, have = {'CD.Co.rdef_pos'}, g.have_names({'CD.Co.rdef_pos', 'CD.Co.rdef'})
    out = C.Carver(g).carve(keep, have)
    assert 'theorem rdef_pos' in out
    # Lean lets only rdef's own file set it, so the command is in rdef's module and the bundle
    # holding rdef carries it (a persistent attribute)
    assert not re.search(r'^attribute', out, re.M), out
    # where the declaration is, the global attribute stays
    out = C.Carver(g).carve({'CD.Co.rdef', 'CD.Co.rdef_pos'}, g.have_names({'CD.Co.rdef', 'CD.Co.rdef_pos'}))
    assert re.search(r'^attribute \[instance_reducible\] rdef$', out, re.M), out
    assert 'local instance_reducible' not in out


@pytest.mark.lean
def test_foreign_attributes_compile(g, tmp_path):
    p = C.make_plan(g, ['CD.Co.rdef_pos'], budget=100, bundle_budget=100, cost=C.size_costs(g),
                    bundle_prefix='AT', chunker='schedule', pinned=[['CD.Co.rdef']])
    _compile_in_publish_order(g, p, tmp_path)


def test_every_attribute_lean_restricts_to_the_declaring_file_is_known():
    # measured with Lean 4.33.1 (an attribute command in a file importing `foo`)
    for a in ('reducible', 'irreducible', 'semireducible', 'instance_reducible', 'inline', 'noinline',
              'macro_inline', 'always_inline', 'specialize', 'nospecialize', 'never_extract',
              'match_pattern', 'elab_as_elim', 'export', 'unbox', 'implemented_by', 'extern'):
        assert C.restricted_attribute('attribute [%s] foo' % a), a
    for a in ('simp', 'instance', 'ext', 'coe', 'default_instance'):
        assert not C.restricted_attribute('attribute [%s] foo' % a), a
    assert not C.restricted_attribute('attribute [local instance_reducible] foo')


def test_a_local_instance_that_won_a_subproblem_comes_back_though_no_term_names_it(monkeypatch):
    # Kirchberg–Rørdam (batch 3): `local instance : SMul ℂ Defect` answered a subproblem while
    # `Defect →ₗ[ℂ] A` was elaborated, and the final term kept a defeq instance instead: no constant,
    # no `insts` entry. Carved without it, instance search timed out (the agent raised
    # synthInstance.maxHeartbeats). The problems instance search solved (`inst_keys`) still show it.
    # (uses_local_inst uses Wide, so the carrier rule brings the instance back anyway, and names
    # `default`, of Inhabited's namespace, so the q221 rule does too; both are off here, to pin the
    # inst_keys test alone.)
    monkeypatch.setattr(C.Carver, '_carrier_used', lambda *a: False)
    monkeypatch.setattr(C.Carver, '_class_named', staticmethod(lambda *a: False))
    for asked, comes_back in ((['Inhabited CD.Wide'], True), (['Inhabited CD.Wide CD.Other'], True),
                              (['Inhabited CD.Other'], False), (['Nonempty CD.Wide'], False), ([], False)):
        g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
        user = g.nodes['CD.uses_local_inst']
        c = g.infos[user.module].commands[user.cmd]
        c.insts, c.sig_insts, c.used_keys, c.sig_used_keys, c.inst_keys = [], [], [], [], list(asked)
        for n in user.names:           # its compiled constants do not name the instance either
            g.consts[n]['t'] = [x for x in g.consts[n]['t'] if x != 'CD.cdLocalInst']
            g.consts[n]['v'] = [x for x in g.consts[n]['v'] if x != 'CD.cdLocalInst']
        out = C.Carver(g).carve({'CD.uses_local_inst'}, g.have_names({'CD.uses_local_inst', 'CD.Wide'}))
        assert bool(re.search(r'^local instance cdLocalInst_r\w+ : Inhabited Wide', out, re.M)) == comes_back, \
            (asked, out)


def test_an_instance_only_a_variable_binder_needs_is_a_dependency_of_the_declarations_in_scope(g):
    # Kirchberg–Rørdam bundle: `variable (h0 : W.x 0 0 * v = v)` elaborates `OfNat (Fin rankNum) 0`
    # through the global `NeZero rankNum` instance; the declarations below do not use h0, so none
    # named the instance, the bundle lacked it and its `variable` line failed
    assert 'CD.Co.instPosFive' in g.nodes['CD.Co.var_user'].deps
    assert 'CD.Co.instPosFive' in g.nodes['CD.Co.var_user'].sig
    assert 'CD.Co.instPosFive' not in g.nodes['CD.Co.rdef'].deps


@pytest.mark.lean
def test_variable_binders_needing_an_instance_compile(g, tmp_path):
    _compile_in_publish_order(g, _coer_plan(g, ['CD.Co.var_user'], bundle_budget=0.0001), tmp_path)


def test_a_restricted_attribute_on_an_external_declaration_is_kept_local(g):
    # Coboundary (2026-10-26): `attribute [reducible] Face`, with Face in a published bundle
    # (external_defs), was dropped, so every proof that saw through Face failed in the carved file.
    # No bundle of the carve carries it and Lean lets only Face's file set it globally.
    keep, have = {'CD.Co.rdef_pos'}, g.have_names({'CD.Co.rdef_pos', 'CD.Co.rdef'})
    out = C.Carver(g).carve(keep, have, external={'CD.Co.rdef'})
    assert re.search(r'^attribute \[local instance_reducible\] _root_\.CD\.Co\.rdef$', out, re.M), out
    assert out.index('attribute [local') < out.index('-- module')          # at the top: the port's is global
    out = C.Carver(g).carve(keep, have)
    assert not re.search(r'^attribute', out, re.M), out


# `deriving instance Fintype for Skeleton` declares an instance (`instFintypeSkeleton`), but the
# command has no `decl_kind` and no `names`, so it was nobody's node: every bundle holding any of
# its module's commands got a copy, and a copy in a bundle that lacked the instance it uses
# (`instFintypeMarker`, another bundle's) failed (PeriodicGroups HeadTour, 2026-10-26).

def test_a_deriving_instance_command_is_a_declaration_command():
    class Cmd:
        decl_kind = None
        short_kind = 'deriving'
        names = []

    assert C._is_decl_command(Cmd())
    Cmd.short_kind = 'open'
    assert not C._is_decl_command(Cmd())


# `alias ⟨PolyConnIn.polyReaches, PolyReaches.polyConnIn⟩ := polyConnIn_iff_polyReaches` (Batteries' iff
# alias) is an `aliasLR` command: not a declaration command, so its two constants were nobody's node, a
# theorem using one lost the dependency, and the command stayed in a bundle without the iff it names
# (CircleDomains q146, Schoenflies PolyLocal: "Unknown constant `polyConnIn_iff_polyReaches`").

def test_an_iff_alias_command_is_a_declaration_command():
    class Cmd:
        decl_kind = None
        short_kind = 'aliasLR'
        names = []

    assert C._is_decl_command(Cmd())


# `open Aux` in Top comes before the `namespace CD.Aux` block Top ends with. Mid made CD.Aux earlier,
# but a bundle holding only Top's `laterConst` does not import Mid: the `open` is dead there.
# The carver counted a namespace made by any command of the module as alive for every `open` of
# it (PeriodicGroups BooleanCircuits, 2026-10-26: "unknown namespace `Structured.Device.Formula`").

def test_open_before_the_namespace_block_that_makes_it_is_dropped(g):
    keep = {'CD.main', '_private.CarveDev.Top.0.CD.helper', 'CD.Aux.laterConst'}
    have = {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.List.headOr', 'CD.size_zero',
            'CD.double_succ', 'CD.List.headOr_nil'}
    txt = carve(g, keep, have)
    assert 'open Aux' not in txt and 'laterConst' in txt


# `attribute [-simp] a b` with a and b gone: the command lost its targets but not its `simp` token,
# and was emitted as `attribute [-simp] ` ("expected identifier" at the next `end`;
# PeriodicGroups BooleanCircuits, 2026-10-26).

def test_attribute_command_whose_targets_are_all_gone_is_dropped(g):
    keep = {'CD.main', '_private.CarveDev.Top.0.CD.helper'}
    have = {'CD.Space', 'CD.Space.size', 'CD.double', 'CD.List.headOr', 'CD.size_zero',
            'CD.double_succ', 'CD.List.headOr_nil'}
    txt = carve(g, keep, have)
    assert 'attribute [-simp]' not in txt


class _FakeInfo:
    def __init__(self, text):
        self.text_bytes = text.encode()


class _FakeCmd:
    def __init__(self, text, groups):
        self.binders = groups
        self.idents = []
        for grp in groups:
            for name, pos in grp['refs']:
                self.idents.append({'role': 'ref', 'name': name, 'start': pos, 'end': pos + len(name)})


def test_a_name_bound_again_earlier_in_one_variable_command_is_not_lost_for_its_later_groups():
    # OpenAI KL invariance (2026-10-26): `{B : Type ub} [CommRing B] [Algebra k B] (e : A ≃ₐ[k] B)`
    # after an earlier `{A B : Type ua}` whose B was dropped: the later groups mention the new B,
    # bound by the group just before them, and were cut as if they named the dropped one
    text = 'variable {B : Type ub} [CommRing B] (e : B)'
    pos = lambda s, k=0: [m for m in __import__('re').finditer(r'\b%s\b' % s, text)][k].start()
    groups = [dict(names=['B'], start=9, end=22, refs=[]),
              dict(names=[], start=23, end=34, refs=[('B', pos('B', 1))]),
              dict(names=['e'], start=35, end=43, refs=[('B', pos('B', 2))])]
    c = _FakeCmd(text, groups)
    carver = C.Carver.__new__(C.Carver)
    carver._gone = lambda *a, **k: False
    carver.g = type('G', (), {'reading': staticmethod(lambda *a: None)})()
    dropped = {'B'}
    assert carver._variable(_FakeInfo(text), c, 'M', set(), [], dropped, set()) is False
    assert dropped == set()


def test_a_local_borel_space_instance_answers_an_opens_measurable_space_problem():
    # FKMaps (oaiq-021, 2026-10-26): `local instance : BorelSpace C(unitInterval, ℝ) := ⟨rfl⟩` supplies
    # `OpensMeasurableSpace C(unitInterval, ℝ)` through `BorelSpace.opensMeasurable`; the problem's class
    # is the parent, so the instance was carved away and the piece failed to synthesize it.
    import types
    inst = types.SimpleNamespace(declares=[('inst', 'BorelSpace', ['ContinuousMap', 'Real'])])
    asked = types.SimpleNamespace(inst_keys=['OpensMeasurableSpace ContinuousMap Real'])
    other = types.SimpleNamespace(inst_keys=['Nonempty ContinuousMap Real'])
    assert C._could_answer(inst, asked)
    assert not C._could_answer(inst, other)


def test_a_fully_generic_local_instance_answers_any_problem_of_its_class():
    # DilutedSpin (oaiq-041, 2026-10-27): `local instance (β : Type) : DecidableEq β := Classical.decEq β`
    # declares no head constants, so the heads-subset test never fired; a piece asking `DecidableEq Option`
    # lost the instance and failed to synthesize `DecidableEq (Option S.Vertex)`.
    import types
    inst = types.SimpleNamespace(declares=[('inst', 'DecidableEq', [])])
    asked = types.SimpleNamespace(inst_keys=['DecidableEq Option'])
    other = types.SimpleNamespace(inst_keys=['Fintype Option'])
    assert C._could_answer(inst, asked)
    assert C._could_answer(inst, other)       # a generic Decidable* instance counts for any recorded problem (next test)
    # a generic instance of another class answers problems of its own class only (the Decidable*
    # widening above is for decidability alone); aae14f3 asserted this against `other`, a Fintype
    # problem, which a generic Fintype instance does answer (102b62a)
    generic_fintype = types.SimpleNamespace(declares=[('inst', 'Fintype', [])])
    assert C._could_answer(generic_fintype, other)
    assert not C._could_answer(generic_fintype, asked)


def test_a_local_decidable_instance_is_kept_for_a_command_that_asks_about_its_type():
    # DilutedSpin (oaiq-041): `local instance (S) : DecidableEq (Edge S) := Classical.decEq _` is used by
    # `rw [requirements_selector]` through an instance argument unification assigns, so LeanInfo records
    # neither the instance nor a `DecidableEq` problem; the command only asks `Fintype Edge`. A decidability
    # instance is kept when its type's head constants occur among the command's problems.
    import types
    inst = types.SimpleNamespace(declares=[('inst', 'DecidableEq', ['Edge'])])
    asked = types.SimpleNamespace(inst_keys=['Fintype Edge', 'Fintype Sample'])
    other = types.SimpleNamespace(inst_keys=['Fintype Sample'])
    assert C._could_answer(inst, asked)
    # heads are not required to match (SharpRamsey, oaiq-045: `DecidableEq (Block w)` over an abbrev the
    # record shows unfolded, `Fintype Prod …`): a decidability instance was in force in its section
    assert C._could_answer(inst, other)
    assert not C._could_answer(inst, types.SimpleNamespace(inst_keys=[]))
    nonDecidable = types.SimpleNamespace(declares=[('inst', 'Fintype', ['Edge'])])
    assert not C._could_answer(nonDecidable, types.SimpleNamespace(inst_keys=['DecidableEq Sample', 'Foo Edge']))


def test_a_generic_decidability_instance_is_kept_for_any_proof_that_asked_something():
    # DilutedSpin (oaiq-041): `physicalOverlapLimsup_antitone` applies `DepthAverage.average_domain_bound`,
    # whose `[DecidableEq S.Vertex]` unification assigns; nothing records a `DecidableEq` problem (it asks
    # `Fintype`-family and arithmetic problems only). A fully generic `Decidable*` local instance was in
    # force for the whole section, so a proof (never a statement) keeps it whenever it asked anything.
    import types
    inst = types.SimpleNamespace(declares=[('inst', 'DecidableEq', [])])
    assert C._could_answer(inst, types.SimpleNamespace(inst_keys=['Add Nat', 'Fintype Vertex']))
    assert not C._could_answer(inst, types.SimpleNamespace(inst_keys=[]))
    generic_fintype = types.SimpleNamespace(declares=[('inst', 'Fintype', [])])
    assert not C._could_answer(generic_fintype, types.SimpleNamespace(inst_keys=['Add Nat']))


def test_reactivated_instance_uses_its_collision_rename():
    # Lech/Dutta (oaiq-032): ten modules declare `private local instance concreteRing`; the bundle
    # deprivatizes them as concreteRing_p0.., and a piece's `attribute [local instance]` named the
    # old public name, which no bundle has
    ik = '_private.M.0.OAI.Lech.ReesRoot.concreteRing'
    assert C.instance_ref(ik, {}, {ik: 'concreteRing_p3'}) == 'OAI.Lech.ReesRoot.concreteRing_p3'
    assert C.instance_ref(ik, {}, {}) == 'OAI.Lech.ReesRoot.concreteRing'
    assert C.instance_ref(ik, {ik: 'B.inst'}, {ik: 'concreteRing_p3'}) == 'B.inst'
    assert C.instance_ref('top', {}, {'top': 'top_p0'}) == 'top_p0'


def test_collided_instance_is_imported_only_under_its_renamed_name():
    # Lech/Dutta (oaiq-032): projectiveModule is private in ten modules, so one copy's bundle made
    # the public name `have` for all ten and a bundle imported a `projectiveModule_p7` nobody had
    ik = '_private.M.0.OAI.Lech.ReesRoot.projectiveModule'
    ren = {ik: 'projectiveModule_p7'}
    assert C.instance_imported(ik, {'OAI.Lech.ReesRoot.projectiveModule'}, {}) is True
    assert C.instance_imported(ik, {'OAI.Lech.ReesRoot.projectiveModule'}, ren) is False
    assert C.instance_imported(ik, {'OAI.Lech.ReesRoot.projectiveModule_p7'}, ren) is True
    assert C.instance_imported(ik, set(), {}) is False


# Collided private local instances (Lech multiplicity, oaiq-032, 2026-10-27): InstColA and InstColB
# each declare `private local instance zeroR` and `oneR`, renamed zeroR_p0/_p1 and oneR_p0/_p1;
# `oneR`'s statement needs `zeroR` in force.

IC_A, IC_B = '_private.CarveDev.InstColA.0.CD.IC.', '_private.CarveDev.InstColB.0.CD.IC.'
IC_DEFS = {'CD.IC.R', 'CD.IC.Zeroish', 'CD.IC.Oneish'}


def _section(txt, m):
    return txt[txt.index('-- module ' + m):].split('\nend\n\n', 1)[0]


def test_a_collided_local_instance_kept_from_another_module_still_comes_back(g):
    # the file keeps InstColA's zeroR (zeroR_p0) and InstColB's oneR, whose statement needs
    # InstColB's zeroR (zeroR_p1, imported): the public name `CD.IC.zeroR` of the kept copy made
    # InstColB's look declared by the file, so nothing put it back in force (Lech L026: the kept
    # scalarComm_p6 needed concreteRing of the same module, imported, and was cut by a repair)
    keep = IC_DEFS | {IC_A + 'zeroR', IC_B + 'oneR'}
    ren = C.collision_renames(g)
    have = g.have_names(keep | {IC_B + 'zeroR'})
    txt = C.Carver(g).carve(keep, have, deprivatize=True, rename=ren)
    sec = _section(txt, 'CarveDev.InstColB')
    assert 'attribute [local instance] CD.IC.zeroR_p1' in sec, sec
    assert sec.index('attribute [local instance] CD.IC.zeroR_p1') < sec.index('instance oneR_p1')


def test_a_library_name_a_project_declaration_shadows_is_pinned(g):
    # oaiq-096 (CubicMoment, 2026-10-29): the project lemma `norm_nonneg` (CubicGram_Coordinates) sat
    # in the same carved piece as modules that never imported it and meant Mathlib's: `norm_nonneg _`
    # inside `namespace CubicFirstMoment` read the project one ("Type mismatch", 20 pieces). A library
    # constant Lean resolved is written `_root_.` when the carved file would read the text as a
    # project declaration the module did not see.
    keep = {'CD.Sh.Nat.le_refl', 'CD.Sh.useRefl'}
    txt = C.Carver(g).carve(keep, g.have_names(keep))
    sec = _section(txt, 'CarveDev.ShadowB')
    assert 'Nat.le_refl n' in sec and '_root_.Nat.le_refl n' in sec, sec
    # alone, nothing shadows it: no pin
    keep = {'CD.Sh.useRefl'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep)), 'CarveDev.ShadowB')
    assert '_root_.Nat.le_refl' not in sec, sec


def test_a_name_a_dotted_declarations_namespace_shadows_is_pinned(g):
    # q135 (VertexCover, 2026-10-31): `def Poly.finite` reads its body with namespace `Poly` open, and
    # its bundle also held `Poly.some` from a module it never imported: `| some s =>` read
    # `Poly.some` ("Invalid pattern"), and so did `Stream.poly (some …)`. The pin looks names up
    # from the declaration's own namespace, takes a library constant written by a suffix of its
    # name (`some` is `Option.some` by export), and covers a `match` pattern, never a tactic
    # alternative (`cases q with | some n`, where only the constructor's short name parses).
    keep = {'CD.Sh.Pk.some', 'CD.Sh.Pk.fin', 'CD.Sh.Pk.mk', 'CD.Sh.Pk.fin_le'}
    txt = C.Carver(g).carve(keep, g.have_names(keep))
    sec = _section(txt, 'CarveDev.ShadowD')
    assert '| _root_.Option.some n => n' in sec, sec
    assert 'Option Nat := _root_.Option.some 3' in sec, sec
    assert '  | none => 0' in sec, sec                     # nothing captures `none`
    assert '  | some n => exact' in sec and '  | none => exact' in sec, sec
    # alone, nothing shadows them: no pin
    keep = {'CD.Sh.Pk.fin', 'CD.Sh.Pk.mk'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep)), 'CarveDev.ShadowD')
    assert '_root_.Option' not in sec, sec


def test_a_collided_instance_of_an_unimported_copy_is_not_hidden(g, monkeypatch):
    # oaiq-096 (CubicMoment, 2026-10-29): bundle A018 hid `instFinite…_p0` and `_p1`, copies of one
    # anonymous instance declared in the later bundles A019/A021: "Unknown constant". The check
    # `pubname(i) in have` took the base name, which another collided copy (the one the file keeps)
    # supplies; a collided copy counts as imported only under its own renamed name.
    keep = IC_DEFS | {IC_A + 'zeroR'}
    ren = C.collision_renames(g)
    cv = C.Carver(g)
    cv.keep = set(keep)
    monkeypatch.setattr(g, '_global_insts', [IC_B + 'zeroR'], raising=False)
    monkeypatch.setattr(C, '_could_match', lambda *a: True)
    have = g.have_names(keep)
    assert cv._unseen_instances('CarveDev.InstColA', have, set(), ren) == []
    have = have | {'CD.IC.zeroR_p1'}
    assert cv._unseen_instances('CarveDev.InstColA', have, set(), ren) == ['_root_.CD.IC.zeroR_p1']
    # q902 (WeakBSD, 2026-12-27): `instance : Countable qRat` in two sibling modules is one constant (a Prop),
    # recorded with the module of one of them; importers of the other had it hidden and lost it
    monkeypatch.setattr(g, 'instance_copies', {IC_B + 'zeroR': {'CarveDev.InstColA'}})
    assert cv._unseen_instances('CarveDev.InstColA', have, set(), ren) == []


def test_an_instance_two_modules_declare_is_recorded_with_both(g):
    # the record the test above relies on: a duplicated instance stays one node, its other modules kept
    h = copy.copy(g)
    h.consts, h.infos = dict(g.consts), g.infos
    nm = IC_A + 'zeroR'
    env_m = h.consts[nm]['m']
    other = next(m for m in sorted(h.infos) if m != env_m)
    h._split_duplicates([dict(h.consts[nm], m=other, dup=True)])
    assert h.instance_copies == {nm: {other}} and h.consts[nm]['m'] == env_m


def test_a_reemitted_local_instance_brings_back_the_earlier_ones_it_used_first(g):
    # one_b's record names only oneR (Lech: the declaration's term kept a defeq instance for
    # concreteRing); oneR, emitted again, needs zeroR before it, which one_b alone never asked for
    # (Def_OAIQ032L035: `baseAlgebra_r…` before `concreteRing_r…`, "typeclass instance problem is stuck")
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    user = g.nodes['CD.IC.one_b']
    c = g.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = [IC_B + 'oneR']
    c.inst_keys = [k for k in c.inst_keys if not k.startswith('CD.IC.Zeroish')]
    c.used_keys = c.sig_used_keys = []
    for n in user.names:
        for f in ('t', 'v'):
            g.consts[n][f] = [x for x in g.consts[n][f] if x != IC_B + 'zeroR']
    keep = IC_DEFS | {'CD.IC.one_b'}
    txt = C.Carver(g).carve(keep, g.have_names(keep), rename=C.collision_renames(g))
    sec = _section(txt, 'CarveDev.InstColB')
    z = re.search(r'^private local instance zeroR_r\w+', sec, re.M)
    o = re.search(r'^private local instance oneR_r\w+', sec, re.M)
    assert z and o and z.start() < o.start() < sec.index('theorem one_b'), sec


def test_a_local_instance_behind_an_in_prefix_is_one():
    # q895: `set_option maxHeartbeats 2000000 in / private local instance : Nonempty (c.Slot × Slice c)` in bundle
    # 1180 was not put back in force in 1224 ("failed to synthesize")
    import types
    for pre in (b'', b'set_option maxRecDepth 4000000 in\nset_option maxHeartbeats 2000000 in\n', b'omit [Foo X] in\n',
                b'open scoped Classical in\n'):
        t = pre + b'private local instance : Nonempty (c.Slot) := by\n  exact x'
        info = types.SimpleNamespace(text_bytes=t)
        c = types.SimpleNamespace(start=types.SimpleNamespace(byte=0), end=types.SimpleNamespace(byte=len(t)))
        is_inst, at = C._local_instance(info, c)
        assert is_inst and t[:at].endswith(b'local instance'), t
        t = pre + b'lemma a : b := by\n  let c := in_x; local instance'
        info.text_bytes, c.end.byte = t, len(t)
        assert C._local_instance(info, c) == (False, None)


def _ic_plan(nodes0, nodes1):
    return {'bundles': [{'name': 'IC0', 'nodes': sorted(nodes0), 'imports': []},
                        {'name': 'IC1', 'nodes': sorted(nodes1), 'imports': ['IC0']}],
            'stubs': {}, 'pieces': {}, 'nodes': []}


def test_a_local_instance_its_imported_bundle_text_lacks_is_emitted_again_not_activated(g, tmp_path):
    # a node can be in a bundle's plan `nodes` while that bundle's text lost the command (a repair
    # cut the local instance), and `attribute [local instance] scalarComm_p6` named a constant no
    # file declares (Def_OAIQ032L039:289): only what the imported text declares is activated
    P = _ic_plan(IC_DEFS | {IC_B + 'zeroR'}, {IC_B + 'oneR'})
    C.generate(g, P, str(tmp_path), what=('bundles',))
    b1 = open(tmp_path / 'lib' / 'Def_IC1.lean').read()
    assert 'attribute [local instance] CD.IC.zeroR_p1' in b1, b1
    cut = open(tmp_path / 'lib' / 'Def_IC0.lean').read()
    cut = re.search(r'^local instance zeroR_p1 .*$', cut, re.M).group(0)
    C.generate(g, P, str(tmp_path), what=('bundles',), repairs={'Def_IC0.lean': [cut]})
    assert 'zeroR_p1' not in open(tmp_path / 'lib' / 'Def_IC0.lean').read()
    b1 = open(tmp_path / 'lib' / 'Def_IC1.lean').read()
    assert 'attribute [local instance] CD.IC.zeroR_p1' not in b1, b1
    assert re.search(r'^(?:private )?local instance zeroR_r\w+', b1, re.M), b1
    # regenerating only IC1 reads IC0's text from the earlier run
    C.generate(g, P, str(tmp_path), what=('bundles',), names={'IC1'})
    assert 'attribute [local instance] CD.IC.zeroR_p1' not in open(tmp_path / 'lib' / 'Def_IC1.lean').read()


def test_a_kept_local_instance_brings_its_same_type_siblings():
    # Thomason (oaiq-043, 2026-10-27): `local instance : Fintype (OrdinalVertices n)` beside the
    # kept `LinearOrder` one on the same synonym; partialLastVertex needed it ("failed to synthesize
    # Fintype ↑(OrdinalVertices n)") though no record of the port shows a use. Here verts_zero uses
    # the Zeroish instance on Verts; the Inhabited sibling comes back with it.
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    keep = {'CD.IC.R', 'CD.IC.Zeroish', 'CD.IC.Verts', 'CD.IC.instZeroishVerts', 'CD.IC.verts_zero'}
    txt = C.Carver(g).carve(keep, g.have_names(keep))
    sec = _section(txt, 'CarveDev.InstColA')
    s = re.search(r'^local instance instInhabitedVerts_r\w+ \(n : Nat\) : Inhabited \(Verts n\)', sec, re.M)
    assert s and s.start() < sec.index('theorem verts_zero'), sec
    # a declaration that uses no instance on Verts does not bring it
    keep = {'CD.IC.R', 'CD.IC.Zeroish', 'CD.IC.Verts', 'CD.IC.instZeroishVerts'}
    assert 'Inhabited' not in C.Carver(g).carve(keep, g.have_names(keep))



def test_local_instances_are_recognised_and_never_owned_across_modules(g):
    # DeclGraph's `i` comes from Meta.isInstance on the compiled environment, where a `local instance`
    # is no longer one, so is_local_instance (which also required it) was False for every local
    # instance and the cross-module guard in inst_owners never fired (found in the oaiq-032 fix).
    for k in (IC_A + 'zeroR', IC_A + 'oneR', IC_B + 'zeroR', 'CD.IC.instInhabitedVerts'):
        assert g.is_local_instance(k), k
    for k in ('CD.Co.instCoeFunTstForallNat', 'CD.IC.R', 'CD.IC.one_a'):
        assert not g.is_local_instance(k), k
    # InstColB imports InstColA, but InstColA's local zeroR is out of force there: a command of
    # InstColB that used `zeroR` used its own (the carver re-emits that command instead)
    idx = len(g.infos['CarveDev.InstColB'].commands)
    assert IC_A + 'zeroR' not in g.inst_owners([IC_A + 'zeroR'], 'CD.IC.one_b', 'CarveDev.InstColB', idx)
    # a global instance of an imported module still counts
    co = g.nodes['CD.Co.instCoeFunTstForallNat'].module
    users = [m for m in g.infos if m != co and g.sees(m, co)]
    if users:
        assert 'CD.Co.instCoeFunTstForallNat' in g.inst_owners(
            ['CD.Co.instCoeFunTstForallNat'], 'x', users[0], len(g.infos[users[0]].commands))


# Local context a carved file must put back (Auslander–Reiten, oaiq-031, 2026-10-27): the
# LocalCtx module.

LC_DEFS = {'CD.LC.Wc', 'CD.LC.Act', 'CD.LC.Tower', 'CD.LC.needsTower'}


def test_a_local_notation_written_against_a_modifier_letter_is_kept_for_a_first_declaration(g):
    # `Cᵐᵒᵖ` (here `Cᵒᵖ`): Lean reads the token `C` then the postfix; the textual use test took the
    # modifier letters for identifier characters, so a bundle whose first kept declaration was
    # simpleRightAction lost `local notation "C"` ("Unknown identifier `C`"), while a neighbouring
    # bundle keeping rightSimpleDualEquiv (written `C`) had it. The postfix itself was lost the same way.
    keep = {'CD.LC.Opp', 'CD.LC.Wc', 'CD.LC.oppSelf'}
    sec = _section(carve(g, keep), 'CarveDev.LocalCtx')
    assert 'local notation "C" => Wc 3' in sec, sec
    assert 'local postfix:max "ᵒᵖ" => Opp' in sec, sec
    # a declaration written without them still drops them
    sec = _section(carve(g, {'CD.LC.Opp', 'CD.LC.Wc', 'CD.LC.needsTower', 'CD.LC.Act', 'CD.LC.Tower'}),
                   'CarveDev.LocalCtx')
    assert 'local notation "C" => Wc' not in sec and 'local postfix:max' not in sec, sec


def test_uses_token_reads_identifiers_as_lean_does():
    assert C._uses_token('(a : Cᵐᵒᵖ)', 'C')
    assert C._uses_token('(a : C⁻¹)', 'C')
    assert not C._uses_token('(a : Cat)', 'C')
    assert not C._uses_token('(a : C₁)', 'C')          # subscripts are identifier characters
    assert not C._uses_token("(a : C')", 'C')
    assert not C._uses_token('(a : C?)', 'C')
    assert not C._uses_token('(a : x.C)', 'C')
    assert not C._uses_token('(a : Cα)', 'C')          # Greek letters too



def test_a_reactivated_local_instance_keeps_its_priority(g):
    # oaiq-031: `local instance (priority := 3000) nativeSimpleScalar` came back as `attribute [local
    # instance] …` (priority 1000), and the module's `attribute [local instance 2000]
    # moduleCatBaseModule` won ("synthesized type class instance is not definitionally equal").
    keep = LC_DEFS | {'CD.LC.tower_use'}
    have = g.have_names(keep | {'CD.LC.actHi', 'CD.LC.towerHi', 'CD.LC.actLo'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.LocalCtx')
    assert 'attribute [local instance 3000] CD.LC.actHi\n' in sec, sec
    assert 'attribute [local instance] CD.LC.towerHi\n' in sec, sec
    assert C._instance_priority(b'local instance (priority := high) x : A := a') == 'high'
    assert C._instance_priority(b'local instance x : A := a') is None


def _lc_graph_tower_unseen():
    """The fixture graph with tower_use's record naming only actHi (Auslander–Reiten: the
    IsScalarTower partner of a Module local instance is a Prop instance no elaborated term names)."""
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    user = g.nodes['CD.LC.tower_use']
    c = g.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = ['CD.LC.actHi']
    c.inst_keys = [k for k in c.inst_keys or () if not k.startswith('CD.LC.Tower')]
    c.used_keys = c.sig_used_keys = [k for k in c.used_keys or () if not k.startswith('CD.LC.Tower')]
    for n in user.names:
        for f in ('t', 'v'):
            g.consts[n][f] = [x for x in g.consts[n][f] if x != 'CD.LC.towerHi']
    return g


def test_a_used_local_instance_brings_its_prop_partner_on_the_same_carrier():
    # oaiq-031: `local instance … : Module k (…).carrier` and `local instance … : IsScalarTower k A
    # (…).carrier`; only the Module one shows as used, and the carved file lacked the tower
    # ("failed to synthesize SMulCommClass k R …"). Here actHi (Act (Wc n)) and towerHi
    # (Tower Nat (Wc n)): different classes, argument heads sharing the carrier Wc.
    g = _lc_graph_tower_unseen()
    keep = LC_DEFS | {'CD.LC.tower_use'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep)), 'CarveDev.LocalCtx')
    a = re.search(r'^local instance \(priority := 3000\) actHi_r\w+', sec, re.M)
    t = re.search(r'^local instance towerHi_r\w+', sec, re.M)
    assert a and t and a.start() < t.start() < sec.index('theorem tower_use'), sec
    # imported from a bundle: both activated, the partner too (a kept constant there)
    have = g.have_names(keep | {'CD.LC.actHi', 'CD.LC.towerHi', 'CD.LC.actLo'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.LocalCtx')
    assert re.search(r'^attribute \[local instance(?: \d+)?\] CD\.LC\.towerHi$', sec, re.M), sec
    # the partner not in a bundle: emitted again, never activated as a constant no file declares
    have = g.have_names(keep | {'CD.LC.actHi', 'CD.LC.actLo'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.LocalCtx')
    assert 'attribute [local instance 3000] CD.LC.actHi\n' in sec, sec
    assert 'CD.LC.towerHi' not in sec and re.search(r'^local instance towerHi_r\w+', sec, re.M), sec


def test_a_used_local_instance_brings_a_partner_stated_over_it_on_a_variable_carrier():
    # oaiq-123 (NuclearUltrapower): `local instance normEntryOrder (i : ι) : PartialOrder (A i)` and
    # `local instance normEntryStarOrder (i : ι) : StarOrderedRing (A i)`; the carrier `A i` is a bound
    # variable, so neither has a type head and the shared-carrier rule never matched; the carved bundle
    # lacked the StarOrderedRing one ("failed to synthesize" at CStarMatrix). The partner's heads name
    # the used instance itself (its class takes it as an argument): that alone brings it back.
    # Here actHi (heads gone) is found only through its bare class key, as normEntryOrder was through
    # `key:PartialOrder`, and towerHi's heads are just actHi.
    g = _lc_graph_tower_unseen()
    user = g.nodes['CD.LC.tower_use']
    for c in g.infos[user.module].commands:
        for i, x in enumerate(c.declares or ()):
            if x[0] == 'CD.LC.actHi':
                c.declares[i] = [x[0], x[1], []]
            elif x[0] == 'CD.LC.towerHi':
                c.declares[i] = [x[0], x[1], ['CD.LC.actHi']]
    c = g.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = []
    c.inst_keys = c.used_keys = c.sig_used_keys = ['CD.LC.Act']
    for n in user.names:
        for f in ('t', 'v'):
            g.consts[n][f] = [x for x in g.consts[n][f] if x != 'CD.LC.actHi']
    keep = LC_DEFS | {'CD.LC.tower_use'}
    car = C.Carver(g)
    car._carrier_used = lambda *a: False      # `A i` is a bound variable: no carrier to mention
    sec = _section(car.carve(keep, g.have_names(keep)), 'CarveDev.LocalCtx')
    a = re.search(r'^local instance \(priority := 3000\) actHi_r\w+', sec, re.M)
    t = re.search(r'^local instance towerHi_r\w+', sec, re.M)
    assert a and t and a.start() < t.start() < sec.index('theorem tower_use'), sec


def test_extending_a_frozen_carve_keeps_its_external_definitions_external(g, ext_plan):
    # oaiq-057 (DimensionTen Channel extending oaiq-033's published carve): the first carve took
    # Mat, krausMap's types, … from Def_DimensionTenPair (its external_defs); the second carve's
    # targets import only Def_DimensionTenChannel, so those declarations became its own bundle
    # material, a frozen bundle "needed" them from a new bundle, and `plan` failed ("needs krausMap
    # from bundle OAIQ033D009, not imported", plus an import cycle). The frozen bundles import the
    # first carve's external bundle, so the second carve does too.
    names = [b['name'] for b in ext_plan['bundles']]
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    frozen=(ext_plan, names), bundle_prefix='NEW')
    assert p['external_defs'] == {'CD.double': 'Definitions.Def_Ext'}
    assert all('CD.double' not in b['nodes'] for b in p['bundles'])
    assert [b['name'] for b in p['bundles'][:len(names)]] == names
    assert C.check_plan(g, p) == []
    # this carve's own external_defs win over the frozen carve's
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    frozen=(ext_plan, names), bundle_prefix='NEW',
                    external_defs={'CD.double': 'Definitions.Def_Mine'})
    assert p['external_defs'] == {'CD.double': 'Definitions.Def_Mine'}


def test_frozen_carve_against_another_definitions_bundle_says_so(g, ext_plan):
    # w2/oaiq-113 (TorsionFreeBass extending the first BassTrace carve): the frozen bundles were
    # carved against Def_BassTrace, this carve's goal imports Def_BassTorsionFree, which declares
    # the same names. This carve's external_defs win (right when one bundle imports the other), but
    # here the frozen bundles then needed Def_BassTrace-only declarations from a new bundle and
    # check_plan said only "imports a later or unknown bundle". The plan records the disagreement
    # and check_plan names it, with the way out.
    names = [b['name'] for b in ext_plan['bundles']]
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    frozen=(ext_plan, names), bundle_prefix='NEW',
                    external_defs={'CD.double': 'Definitions.Def_Mine'})
    assert p['frozen_external_conflicts'] == {'Definitions.Def_Ext': ['Definitions.Def_Mine']}
    # a frozen bundle that now needs a new bundle
    q = json.loads(json.dumps(p))
    q['bundles'][0]['imports'] = [q['bundles'][-1]['name']]
    probs = C.check_plan(g, q)
    msg = [x for x in probs if 'later or unknown' in x]
    assert msg and q['bundles'][-1]['name'] in msg[0], probs
    assert 'Definitions.Def_Ext' in msg[0] and 'Definitions.Def_Mine' in msg[0], msg
    assert 'statement_suffix' in msg[0], msg
    # no disagreement: nothing recorded
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    frozen=(ext_plan, names), bundle_prefix='NEW')
    assert 'frozen_external_conflicts' not in p


def _dq_graph():
    """The fixture graph with dq_use's and dq_use_late's records naming only dqW (SharpRamsey
    oaiq-060: the statement's term kept a defeq instance in place of the BDE it used)."""
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    for t in ('CD.LC.dq_use', 'CD.LC.dq_use_late'):
        user = g.nodes[t]
        c = g.infos[user.module].commands[user.cmd]
        c.insts = [x for x in c.insts if x != 'CD.LC.dqPair']
        c.sig_insts = [x for x in c.sig_insts if x != 'CD.LC.dqPair']
        for f in ('inst_keys', 'used_keys', 'sig_used_keys'):
            setattr(c, f, [x for x in getattr(c, f) or () if x != 'CD.LC.Dq Prod'])
        for n in user.names:
            for f in ('t', 'v'):
                g.consts[n][f] = [x for x in g.consts[n][f] if x != 'CD.LC.dqPair']
    return g


def test_a_used_local_instance_brings_its_same_class_siblings_in_source_order():
    # oaiq-060: `local instance BDE : DecidableEq (Fin w × Bool)`, `TDE`, `IDE : DecidableEq (Slots
    # w n)`, all `Classical.decEq _`; the statements' records named IDE (and TDE), their stubs got
    # those and not BDE, and failed "synthesized type class instance is not definitionally equal".
    # Here dqPair (Dq (Nat × Bool)) and dqW (Dq (Wc n)); dq_use's record names only dqW. Both come
    # back, in source order, so the one that won in the port still wins.
    g = _dq_graph()
    keep = {'CD.LC.Wc', 'CD.LC.Dq', 'CD.LC.dq_use'}
    for sorry in ({'CD.LC.dq_use'}, set()):
        sec = _section(C.Carver(g).carve(keep, g.have_names(keep), sorry=sorry), 'CarveDev.LocalCtx')
        a = re.search(r'^local instance dqPair_r\w+ : Dq \(Nat × Bool\)', sec, re.M)
        w = re.search(r'^local instance dqW_r\w+ \(n : Nat\) : Dq \(Wc n\)', sec, re.M)
        assert a and w and a.start() < w.start() < sec.index('theorem dq_use'), sec
    # a kept instance of the class that the port declared after the sibling (dqNat): put back
    # before dq_use_late, the sibling would take priority over it, so it stays out
    keep = {'CD.LC.Wc', 'CD.LC.Dq', 'CD.LC.dqNat', 'CD.LC.dq_use_late'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep), sorry={'CD.LC.dq_use_late'}),
                   'CarveDev.LocalCtx')
    assert 'dqPair' not in sec and re.search(r'^local instance dqW_r', sec, re.M), sec


def test_a_local_instance_comes_back_when_the_record_names_a_foreign_one_of_its_class():
    # Finitistic (q128-finitistic-retry): `resolvedModelIso`'s module declared `local instance :
    # HasDerivedCategory (ModuleCat D)`, which answered its instance problem, but the record named
    # only another module's defeq local instance (reached by unification through an imported
    # abbrev), and the bundle dropped the module's own one ("failed to synthesize"). Here dq_for's
    # record is edited to name LocalCtx's dqPair instead of LocalFor's anonymous instance; the
    # carrier is a library type, so no project declaration of its type ties it to dq_for.
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    user = g.nodes['CD.LF.dq_for']
    c = g.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = []
    for f in ('inst_keys', 'used_keys', 'sig_used_keys'):
        setattr(c, f, [x for x in getattr(c, f) or () if not x.startswith('CD.LC.Dq')])
    for n in user.names:
        for f in ('t', 'v'):
            g.consts[n][f] = ['CD.LC.dqPair' if x == 'CD.LF.instDqProdNatBool' else x
                              for x in g.consts[n][f]]
    keep = {'CD.LC.Dq', 'CD.LF.dq_for'}
    for sorry in ({'CD.LF.dq_for'}, set()):
        sec = _section(C.Carver(g).carve(keep, g.have_names(keep), sorry=sorry), 'CarveDev.LocalFor')
        s = re.search(r'^local instance instDqProdNatBool_r\w+ : Dq \(Nat × Bool\)', sec, re.M)
        assert s and s.start() < sec.index('theorem dq_for'), sec


def _unrecorded_dq_for():
    """The fixture graph with no record of dq_for's use of its module's local `Dq (Nat × Bool)`: no `insts`,
    no class problem, no constant naming it (q221)."""
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    user = g.nodes['CD.LF.dq_for']
    c = g.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = []
    for f in ('inst_keys', 'used_keys', 'sig_used_keys'):
        setattr(c, f, [x for x in getattr(c, f) or () if not x.startswith('CD.LC.Dq')])
    for n in user.names:
        for f in ('t', 'v'):
            g.consts[n][f] = [x for x in g.consts[n][f] if x != 'CD.LF.instDqProdNatBool']
    return g


def test_a_local_instance_comes_back_for_a_declaration_naming_its_class_though_nothing_records_its_use():
    # q221-finitistic-asymmetry (2026-11-10): Rickard/Orthogonal.lean's `local instance
    # orthogonalHasDerivedCategory : HasDerivedCategory (ModuleCat R) := HasDerivedCategory.standard _`, and
    # OrthogonalStalks, ReducedProducts and NonGeneration each an identical one under another name.
    # `not_generate_of_orthogonal` states `X : @DerivedCategory … (HasDerivedCategory.standard _)` and uses
    # `(DerivedCategory.singleFunctor _ 0).obj M ⟶ X⟦n⟧`: unification assigned the instance, instance search
    # only checked it, and nothing recorded a use (no `insts`, no HasDerivedCategory problem, no constant). The
    # goal piece kept the three siblings and dropped Orthogonal's: "failed to synthesize". A local instance
    # comes back for a kept declaration in its scope whose source names its class or a constant of the class's
    # namespace (`HasDerivedCategory.standard`; here `Dq.d`, with LocalCtx's dqPair as the sibling module's).
    g = _unrecorded_dq_for()
    keep = {'CD.LC.Dq', 'CD.LF.dq_for'}
    for sorry in ({'CD.LF.dq_for'}, set()):
        sec = _section(C.Carver(g).carve(keep, g.have_names(keep), sorry=sorry), 'CarveDev.LocalFor')
        s = re.search(r'^local instance instDqProdNatBool_r\w+ : Dq \(Nat × Bool\)', sec, re.M)
        assert s and s.start() < sec.index('theorem dq_for'), sec
    # carried by a bundle: activated
    have = g.have_names(keep | {'CD.LF.instDqProdNatBool'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.LocalFor')
    assert re.search(r'^attribute \[local instance\] CD\.LF\.instDqProdNatBool$', sec, re.M), sec


def test_a_local_instance_on_a_type_a_declaration_uses_comes_back_though_nothing_records_its_use(g):
    # oaiq-066 (and oaiq-043): a `local instance : CoeFun (FunctionalTree.diagonalRep A) …` is
    # unfolded by coercion elaboration, so no constant, `insts` or `inst_keys` entry of its users
    # names it; the bundles lost it ("Function expected at ↑(diagonalRep A)"). Same for
    # `Primcodable (Symbols k i)` on an abbrev. A local instance whose type mentions a project
    # declaration the kept one uses comes back. Here the CoeFun on WcFn and wcfn_apply (`w 3`).
    nd = g.nodes['CD.LC.wcfn_apply']
    c = g.infos[nd.module].commands[nd.cmd]
    assert not c.insts and not [x for x in c.inst_keys or () if x.startswith('CoeFun')]
    keep = {'CD.LC.Wc', 'CD.LC.WcFn', 'CD.LC.wcfn_apply'}
    for sorry in ({'CD.LC.wcfn_apply'}, set()):
        sec = _section(C.Carver(g).carve(keep, g.have_names(keep), sorry=sorry), 'CarveDev.LocalCtx')
        s = re.search(r'^local instance instCoeFunWcFnForallNat_r\w+ \(n : Nat\) : CoeFun', sec, re.M)
        assert s and s.start() < sec.index('theorem wcfn_apply'), sec
    # carried by a bundle: activated
    have = g.have_names(keep | {'CD.LC.instCoeFunWcFnForallNat'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.LocalCtx')
    assert re.search(r'^attribute \[local instance\] CD\.LC\.instCoeFunWcFnForallNat$', sec, re.M), sec


def _opt_plan():
    p = _leak_plan()
    p['bundles'][0]['nodes'] += ['CD.LI.NatOpt', 'CD.LI.natOptInhabited']
    for t in ('CD.LI.late_default',):            # the unhidable leak (test_hidden_instances_compile)
        p['nodes'].remove(t)
        del p['stubs'][t], p['pieces'][t]
    t = 'CD.LI.opt_default'
    p['nodes'].append(t)
    p['stubs'][t] = {'bundles': ['L0']}
    p['pieces'][t] = {'keep': [t], 'imports': [], 'bundles': ['L0']}
    return p


def test_an_unseen_instance_on_an_abbrev_is_hidden_where_its_class_was_asked(g):
    # CoulombAtom (oaiq-071): `spatialRotationMeasurable : MeasurableSpace SpatialRotation` reached
    # radialAverage_integrable's module through a bundle; the lemma mentions no project declaration
    # of the instance's type (SpatialRotation sits inside radialAverage's definition), so it was not
    # hidden, and the proof took it over `Subtype.instMeasurableSpace`. It solved `MeasurableSpace
    # (Subtype …)` problems (inst_keys), and an abbrev head matches anything. Here InstLate's
    # natOptInhabited on `abbrev NatOpt := Option Nat` and InstBase's opt_default.
    assert C._could_match(g, 'CD.LI.opt_default', 'CD.LI.natOptInhabited')
    assert not C._could_match(g, 'CD.LI.box_get', 'CD.LI.natOptInhabited')     # no Inhabited problem
    p = _opt_plan()
    for txt in (C.gen_piece(g, p, 'CD.LI.opt_default'), C.gen_stub(g, p, 'CD.LI.opt_default')):
        m = re.search(r'^attribute \[-instance\] (.*)$', txt, re.M)
        assert m and '_root_.CD.LI.natOptInhabited' in m.group(1).split(), txt
    assert 'natOptInhabited' not in C.gen_piece(g, p, 'CD.LI.box_get')


def test_an_abbrev_headed_instance_matches_a_problem_missing_its_other_heads(g, monkeypatch):
    # q249: SphereEversion's `Membership (E × F × (E →L[ℝ] F)) (RelLoc E F)`, RelLoc an abbrev of
    # `Set`, has heads {Prod, RelLoc}; `x ∈ univ` in inductive_construction_of_loc' was recorded as
    # `Membership {Set}` (the element type, an outParam, still a metavariable), so requiring Prod
    # left it unhidden and the bundle's `x ∈ univ` stuck. Faked on InstLate's natOptInhabited.
    cls, probs = g.instance_class, g.inst_problems
    ci = cls('CD.LI.natOptInhabited')
    monkeypatch.setattr(g, 'instance_class', lambda k: (ci[0], list(ci[1]) + ['Prod'])
                        if k == 'CD.LI.natOptInhabited' else cls(k))
    monkeypatch.setattr(g, 'inst_problems', lambda k: [(ci[0], {'Option'})]
                        if k == 'CD.LI.box_get' else probs(k))
    assert C._could_match(g, 'CD.LI.box_get', 'CD.LI.natOptInhabited')
    monkeypatch.setattr(g, 'inst_problems', lambda k: [('Membership', {'Option'})]
                        if k == 'CD.LI.box_get' else probs(k))
    assert not C._could_match(g, 'CD.LI.box_get', 'CD.LI.natOptInhabited')    # another class


@pytest.mark.lean
def test_hidden_abbrev_instances_compile(g, tmp_path):
    _compile_in_publish_order(g, _opt_plan(), tmp_path)


def _lcm_plan(g):
    return C.make_plan(g, ['CD.uses_lcm23', 'CD.uses_lcm23_only'], budget=0.05, piece_size=10**6,
                       bundle_budget=0.005, bundle_size=10**6,
                       cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='SL')


def test_a_default_simp_call_depends_on_its_modules_earlier_rfl_simp_lemmas(g):
    # PeriodicLattice (oaiq-067): `@[simp] theorem encode_int_ofNat … := rfl` (library constants
    # only) and later `simp [Nat.bodd]` proofs; simp used it by definitional rewriting, so nothing
    # recorded the use, and the carved proofs' bundle did not import the lemmas ("unsolved goals").
    # Here lcm23 and uses_lcm23 (`by simp`); `simp only [...]` uses no default lemma.
    assert 'CD.lcm23' not in g.nodes['CD.uses_lcm23'].term
    assert 'CD.lcm23' in g.nodes['CD.uses_lcm23'].deps
    assert 'CD.lcm23' not in g.nodes['CD.uses_lcm23_only'].deps
    assert 'CD.uses_lcm23' not in g.nodes['CD.lcm23'].deps
    p = _lcm_plan(g)
    assert C.check_plan(g, p) == []
    pc = p['pieces']['CD.uses_lcm23']
    # an attributed declaration of the bundle material: the piece imports its bundle
    b = next(b['name'] for b in p['bundles'] if 'CD.lcm23' in b['nodes'])
    assert b in pc['bundles'], pc


def test_a_default_simp_call_depends_on_imported_rfl_simp_lemmas_about_what_it_mentions(g):
    # q135 (VertexCover, 2026-10-31): `@[simp] tableGraph_tail … := rfl` of an imported module closed
    # `queryName_correct`'s `simp [...]`, by definitional rewriting, so no constant recorded it, and
    # its carved bundle lacked the lemma ("unsolved goals"). An imported rfl simp lemma counts when
    # its statement mentions a project definition the calling declaration mentions (f_eq: `f`), not
    # otherwise (other_eq: `g`), and never for `simp only`.
    deps = g.nodes['CD.SR.useF'].deps
    assert 'CD.SR.f_eq' not in g.nodes['CD.SR.useF'].term
    assert 'CD.SR.f_eq' in deps, deps
    assert 'CD.SR.other_eq' not in deps, deps
    assert 'CD.SR.f_eq' not in g.nodes['CD.SR.useF_only'].deps


@pytest.mark.lean
def test_default_simp_lemmas_compile(g, tmp_path):
    _compile_in_publish_order(g, _lcm_plan(g), tmp_path)


def test_an_attribute_that_declares_constants_is_applied_once_where_its_target_is(g):
    # SimpleAmenable (oaiq-065): `attribute [reassoc] Data.s₀_comp_δ₁` was kept in a bundle importing
    # the bundle that declares Data (and so already has `…_assoc`): "`…s₀_comp_δ₁_assoc` has already
    # been declared". Such an attribute (reassoc, simps, to_additive, ext, …) on a target of its own
    # module stays only in the file declaring the target; the generated constants are the target
    # node's. Here `attribute [ext] Pt` (Pt.ext, Pt.ext_iff).
    assert g.owner['CD.Co.Pt.ext'] == 'CD.Co.Pt'
    out = C.Carver(g).carve({'CD.Co.pt_eq'}, g.have_names({'CD.Co.pt_eq', 'CD.Co.Pt'}))
    assert 'theorem pt_eq' in out and not re.search(r'^attribute \[ext\]', out, re.M), out
    out = C.Carver(g).carve({'CD.Co.Pt'}, g.have_names({'CD.Co.Pt'}))
    assert re.search(r'^attribute \[ext\] Pt$', out, re.M), out
    assert C.generating_attribute('attribute [reassoc (attr := simp)] foo')
    assert not C.generating_attribute('attribute [simp] foo')
    assert C._attribute_list_end(b'attribute [reassoc (attr:=simp)] a b', 0, 36) == 32


@pytest.mark.lean
def test_declaring_attributes_compile(g, tmp_path):
    p = C.make_plan(g, ['CD.Co.pt_eq'], budget=100, bundle_budget=100, cost=C.size_costs(g),
                    bundle_prefix='GA', chunker='schedule', pinned=[['CD.Co.Pt']])
    assert any('CD.Co.Pt' in b['nodes'] for b in p['bundles'])
    _compile_in_publish_order(g, p, tmp_path)


# ---------------------------------------------------------------- folding statements into their importers

def test_fold_statements_merges_a_statement_into_every_importer(g, plan):
    # oaiq-039 (2026-10-28): 13 universe-polymorphic statements could never be proved on prove2.me (the
    # verifier's CoeT fallback timed out on their types). Folding each into the pieces that import it
    # leaves the importers' live statements as they are and makes their new pieces self-contained.
    f = C.fold_statements(plan, ['CD.double_succ'])
    assert 'CD.double_succ' not in f['nodes'] and 'CD.double_succ' not in f['pieces']
    assert 'CD.double_succ' not in f['stubs'] and f['folded'] == ['CD.double_succ']
    main = f['pieces']['CD.main']
    assert set(plan['pieces']['CD.double_succ']['keep']) <= set(main['keep'])
    assert main['imports'] == ['CD.size_via_coord']
    assert main['bundles'] == ['CDB001', 'CDB002']          # CDB000 comes in through CDB002
    assert plan['pieces']['CD.main']['imports'] == ['CD.double_succ', 'CD.size_via_coord']   # input untouched
    assert C.check_plan(g, f) == []
    txt = C.gen_piece(g, f, 'CD.main')
    assert 'Thm_CD_double_succ' not in txt and re.search(r'^theorem double_succ\b', txt, re.M)
    # the other pieces are generated exactly as before
    assert C.gen_piece(g, f, 'CD.top_aux') == C.gen_piece(g, plan, 'CD.top_aux')
    assert 'statement:CD.double_succ' not in [x for w in C.publish_order(f)['waves'] for x in w]


def test_fold_statements_refuses_a_target_or_an_unknown_node(plan):
    with pytest.raises(C.CarveError):
        C.fold_statements(plan, ['CD.main'])
    with pytest.raises(C.CarveError):
        C.fold_statements(plan, ['CD.no_such_statement'])


def test_folded_config_key_is_applied_by_plan_and_the_fold_command(tmp_path):
    # a re-plan keeps a fold: `carve.py plan` applies config `folded` after planning, and
    # `carve.py fold CONFIG NODE...` folds the current plan in place and records the nodes in the config
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    base = {'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'], 'targets': TARGETS,
            'work': str(work), 'out': str(tmp_path / 'out'), 'bundle_prefix': 'CDB',
            'budget': 0.05, 'bundle_budget': 0.005, 'bytes_per_second': 10000}
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')

    def run(*a):
        r = subprocess.run([sys.executable, script] + list(a), capture_output=True, text=True)
        assert r.returncode == 0, r.stdout + r.stderr
        return r.stdout
    cfg.write_text(json.dumps(dict(base, folded=['CD.double_succ'])))
    run('plan', str(cfg))
    P = json.loads((work / 'plan.json').read_text())
    assert 'CD.double_succ' not in P['nodes'] and P['folded'] == ['CD.double_succ']
    cfg.write_text(json.dumps(base))
    run('plan', str(cfg))
    assert 'CD.double_succ' in json.loads((work / 'plan.json').read_text())['nodes']
    out = run('fold', str(cfg), 'CD.double_succ')
    assert 'CD.main' in out                                   # the importers whose pieces change
    assert 'CD.double_succ' not in json.loads((work / 'plan.json').read_text())['nodes']
    assert json.loads(cfg.read_text())['folded'] == ['CD.double_succ']
    assert 'plan OK' in run('check', str(cfg))


def test_fold_problems_are_only_the_ones_the_fold_adds(g, plan):
    # oaiq-039's published plan already carried 37 check_plan reports (source-text dependencies the
    # bundles never needed); `carve.py fold` must refuse a fold for what it breaks, not for those
    bad = json.loads(json.dumps(plan))
    for b in bad['bundles']:
        if 'CD.Space' in b['nodes']:
            b['nodes'].remove('CD.Space')
    assert C.check_plan(g, bad)
    assert C.fold_problems(g, bad, C.fold_statements(bad, ['CD.double_succ'])) == []
    broken = C.fold_statements(plan, ['CD.double_succ'])
    broken['pieces']['CD.main']['bundles'] = []
    assert C.fold_problems(g, plan, broken)


def test_frozen_bundle_members_get_no_implicit_dependencies(g):
    # oaiq-088 (Falconer all dimensions extending oaiq-038's published carve): a frozen member
    # (`PolicyBranch.exponentSum`) "implicitly used" an attributed lemma that this carve put in a
    # NEW bundle, which in turn needs the frozen bundle: an import cycle, so `_reduce` emptied
    # every import and the check said "needs X from the frozen bundle, not imported". A published
    # bundle's imports are fixed; implicit dependencies apply to new material only.
    old = {'bundles': [{'name': 'F0', 'nodes': ['CD.Space', 'CD.Space.size', 'CD.Space.coord']}],
           'external_defs': {}}
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.01,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='N', chunker='schedule', frozen=(old, ['F0']))
    new = {k: b for b in p['bundles'] for k in b['nodes']}
    assert new['CD.Space.size_eq']['imports'] == ['F0']
    assert C.check_plan(g, p) == []


def test_a_frozen_bundles_inferred_needs_are_not_problems():
    # oaiq-120 (BallPacking, a carve published on an old skill, re-planned frozen after --upgrade):
    # the new graph rules (simp-set and implicit edges) made the published B000 "need" 37
    # declarations the new plan put in new bundles, and two import cycles. B000 compiled and was
    # published without them: a frozen bundle keeps its published imports, and its members' needs
    # are not reported.
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    first = C.make_plan(g, ['CD.top_pick'], budget=0.05, piece_size=10**6, bundle_budget=0.005,
                        bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                        bundle_prefix='F')
    names = [b['name'] for b in first['bundles']]
    fz = {k for b in first['bundles'] for k in b['nodes']}
    k = first['bundles'][0]['nodes'][0]
    # a declaration the first carve never bundled, which needs the frozen bundle in turn
    d = next(x for x in ('CD.Space.size', 'CD.Space', 'CD.double') if x not in fz)
    g.nodes[k].deps.add(d)
    g.nodes[d].deps.add(k)
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    frozen=(first, names), bundle_prefix='NEW')
    assert p['frozen'] == names
    assert p['bundles'][0]['imports'] == first['bundles'][0]['imports']
    assert C.check_plan(g, p) == [], C.check_plan(g, p)
    # without `frozen` in the plan (an old plan file), the same need is a problem
    q = dict(p)
    q.pop('frozen')
    assert any(d in x for x in C.check_plan(g, q))


def test_graph_load_warns_and_counts_the_modules_leaninfo_must_elaborate(tmp_path, monkeypatch, capsys):
    # oaiq-047: after an upgrade across a LeanInfo.lean change, `plan` loaded the graph and re-ran
    # LeanInfo on 1259 modules one at a time for ~3 h with no output
    import shutil
    src = tmp_path / 'carve'
    shutil.copytree(FIX, src)
    recs = sorted(str(p) for p in src.rglob('*.info.json'))
    gone = recs[:2]
    saved = {p: json.load(open(p)) for p in gone}
    for p in gone:
        os.remove(p)
    by_module = {}
    for p in gone:
        rel = os.path.relpath(p, src)[:-len('.info.json')]
        by_module[rel.replace(os.sep, '.')] = saved[p]

    def fake_info(src_root, m, ws=None, use_cache=True):
        from p2mlib import leaninfo
        return leaninfo.parse(by_module[m], open(C.module_path(src_root, m), 'rb').read())
    monkeypatch.setattr(C, 'module_info', fake_info)
    monkeypatch.setattr(C, 'module_info_cached', lambda src_root, m, ws=None: False)
    g = C.Graph.load(str(src / 'decl_graph.jsonl'), str(src))
    err = capsys.readouterr().err
    assert g.nodes and '2 of' in err and 'not in the LeanInfo cache' in err
    assert 'LeanInfo 1/2' in err and 'LeanInfo 2/2' in err
    # all cached: silent
    monkeypatch.setattr(C, 'module_info_cached', lambda src_root, m, ws=None: True)
    C.Graph.load(str(src / 'decl_graph.jsonl'), str(src))
    assert 'LeanInfo' not in capsys.readouterr().err


def _carve_script():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        'carve_cli_t', os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts', 'carve.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def test_cost_factors_scale_the_declarations_a_slow_piece_kept(g):
    # carve_pipeline overlap mode: a piece measured far over its plan after its statements were
    # published is split by a frozen re-plan in which only that piece's declarations cost more
    # (its measured / planned ratio), so the planner promotes lemmas inside it and nowhere else
    cli = _carve_script()
    base = cli.costs({}, g)
    k = sorted(base)[0]
    scaled = cli.costs({'cost_factors': {k: 4.0, 'not.a.node': 9.0}}, g)
    assert scaled[k] == pytest.approx(base[k] * 4.0)
    assert all(scaled[x] == base[x] for x in base if x != k)


def test_costs_from_build_logs_weigh_kernel_decided_declarations(g, tmp_path):
    cli = _carve_script()
    log = tmp_path / 'build.log'
    log.write_text('✔ [1/1] Built CarveDev.Coer (10.0s)\n')
    cost = cli.costs({'build_logs': [str(log)], 'time_scale': 1.0}, g)
    nd, dep = g.nodes['CD.Co.rdef_pos'], g.nodes['CD.Co.rdef']
    tot = sum(g.nodes[k].size for k in g.by_module['CarveDev.Coer']) + sum(C.kernel_weights(g).get(k, 0)
                                                                         for k in g.by_module['CarveDev.Coer'])
    assert cost['CD.Co.rdef_pos'] == pytest.approx(9.5 * (nd.size + dep.size) / tot)


def test_split_only_names_the_bundles_to_cut():
    # a late slow bundle is split alone (carve_pipeline): the target is the budget, but only the
    # bundles calibrate named are cut, not every bundle measured over the budget
    cli = _carve_script()
    bundles = [{'name': 'X0', 'nodes': []}, {'name': 'X1', 'nodes': []}, {'name': 'X2', 'nodes': []}]
    times = {'bundle:X0': {'secs': 70.0, 'ok': True}, 'bundle:X1': {'secs': 150.0, 'ok': True},
             'bundle:X2': {'secs': 20.0, 'ok': True}}
    assert cli.bundles_to_split(bundles, times, 55.0, None) == ['X0', 'X1']
    assert cli.bundles_to_split(bundles, times, 55.0, ['X1']) == ['X1']


def test_splitting_one_bundle_leaves_every_file_that_does_not_import_it_unchanged(g):
    # carve_pipeline (dbenbenn 2026-10-29): a late slow bundle is split alone; every other bundle keeps
    # its declarations, name and imports, so gen writes it byte for byte and its measured time stays
    # valid; only the bundles, statements and pieces importing it change
    cost = C.size_costs(g, bytes_per_second=10000)
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.05, bundle_size=10**6,
                    cost=cost, bundle_prefix='S', chunker='schedule')
    big = max(p['bundles'], key=lambda b: len(b['nodes']))
    times = {'bundle:' + b['name']: {'secs': 100.0 if b is big else 10.0, 'ok': True} for b in p['bundles']}
    q = C.split_bundles(g, p, [big['name']], C.calibrate_costs(cost, p['bundles'], times, 1.5, 5.0), 60.0, 'S')
    old = {b['name']: b for b in p['bundles']}
    new = {b['name']: b for b in q['bundles']}
    assert len(q['bundles']) > len(p['bundles'])

    def reaches(names, seen=()):
        return any(i == big['name'] or (i not in seen and reaches(old[i]['imports'], seen + (i,))) for i in names)
    kept = [n for n in old if n != big['name'] and not reaches(old[n]['imports'])]
    importers = [n for n in old if n != big['name'] and reaches(old[n]['imports'])]
    assert kept and importers
    assert all(new[n]['imports'] == old[n]['imports'] and new[n]['nodes'] == old[n]['nodes'] for n in kept)
    for kind in ('pieces', 'stubs'):
        for n, x in p[kind].items():
            if big['name'] not in x['bundles'] and not reaches(x['bundles']):
                assert q[kind][n]['bundles'] == x['bundles']
    assert C.check_plan(g, q) == []


def test_stub_and_piece_imports_restore_a_bundle_edge_the_real_text_lacks():
    # oaiq-010/oaiq-120: the plan had B008 -> B004, so the statements needing `holderShift` (in B004) imported
    # B008 alone; the published B008 had that import cut (an unused definitions import), and the three
    # statements failed to publish with "Unknown identifier `holderShift`". Imports follow the real texts.
    plan = {'bundles': [{'name': 'B004', 'imports': []}, {'name': 'B005', 'imports': []},
                        {'name': 'B008', 'imports': ['B004', 'B005']}],
            'stubs': {'s': {'bundles': ['B008']}, 't': {'bundles': ['B004']}},
            'pieces': {'s': {'bundles': ['B008'], 'keep': []}}}
    real = {'B004': [], 'B005': [], 'B008': ['B005']}
    new = C.restore_cut_bundle_imports(plan, real)
    assert new['stubs']['s']['bundles'] == ['B004', 'B008']
    assert new['pieces']['s']['bundles'] == ['B004', 'B008']
    assert new['stubs']['t']['bundles'] == ['B004']
    assert [b['imports'] for b in new['bundles']] == [[], [], ['B005']]
    assert plan['stubs']['s']['bundles'] == ['B008']          # the input is not changed
    assert C.restore_cut_bundle_imports(plan, {'B004': [], 'B005': [], 'B008': ['B004', 'B005']}) is plan
    # only what the file needs: a published piece that never used B004 keeps its text (frozen)
    need = lambda kind, n: {'B008'} if kind == 'pieces' else {'B004', 'B008'}
    new = C.restore_cut_bundle_imports(plan, real, need)
    assert new['stubs']['s']['bundles'] == ['B004', 'B008'] and new['pieces']['s']['bundles'] == ['B008']


def test_make_plan_builds_the_available_name_set_once():
    # oaiq-098 (PlanarPacking, 564k declarations): `ok_node` rebuilt `B | set(ext)` on every call, an O(|B|)
    # union inside the promotion loop, and `plan` ran for over 5 hours. The set is built once, outside it.
    import inspect
    src = inspect.getsource(C._plan_round)
    inner = src[src.index('def ok_node'):src.index('def fresh')]
    assert 'B | set(ext)' not in inner and '| set(' not in inner


# ---------------------------------------------------------------- oaiq-081..124 (2026-10-30)

def _tiny_plan(g, targets, prefix, **kw):
    """A plan of small bundles; `budget` large keeps each target's chain in one piece."""
    args = dict(budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6,
                cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix=prefix)
    args.update(kw)
    return C.make_plan(g, targets, **args)


DUP, DUP1 = 'CD.Dup.bound', 'CD.Dup.bound_dup1'


def test_a_theorem_two_modules_declare_is_one_node_per_copy(g):
    # oaiq-088/090/095/096: Lean imports DupA's and DupZ's `CD.Dup.bound` together (same type) and
    # keeps one constant (DupZ's: imported first); the name-keyed graph had one node, and a piece
    # holding DupUseZ and DupA used DupA's copy before it was declared ("Unknown identifier").
    # DeclGraph records the other module's copy (`dup`); DupA has more importers, so it keeps the
    # name and DupZ's copy is renamed, with the references that mean it.
    dups = []
    consts, _, _ = C.load_decl_graph(os.path.join(FIX, 'decl_graph.jsonl'), dups)
    assert consts[DUP]['m'] == 'CarveDev.DupZ'
    # (InstB's anonymous `Prop` instance, identical to InstA's, is a `dup` record too; it stays one
    # node, as before: Carver._reactivate emits another module's copy again where it is used)
    assert sorted((x['n'], x['m']) for x in dups) == [(DUP, 'CarveDev.DupA'),
                                                      ('CD.LI.instPropCOfNatNat', 'CarveDev.InstB')]
    assert g.duplicates == [(DUP, 'CarveDev.DupA', [('CarveDev.DupZ', DUP1)], [])]
    assert g.nodes[DUP].module == 'CarveDev.DupA' and g.nodes[DUP1].module == 'CarveDev.DupZ'
    for user in ('CD.Dup.useZ', "CD.Dup.useZ'"):
        assert DUP1 in g.nodes[user].deps and DUP not in g.nodes[user].deps
    for user in ('CD.Dup.useA', 'CD.Dup.useA2'):
        assert DUP in g.nodes[user].deps and DUP1 not in g.nodes[user].deps
    assert C.collision_renames(g)[DUP1] == 'bound_dup1'
    assert g.dup_alias == {'CarveDev.DupZ': {DUP: DUP1}, 'CarveDev.DupUseZ': {DUP: DUP1}}


def test_a_piece_holding_both_copies_declares_each_under_its_own_name(g):
    p = _tiny_plan(g, ['CD.Dup.dupMain'], 'DUP', budget=1000)
    assert C.check_plan(g, p) == []
    assert p['nodes'] == ['CD.Dup.dupMain']
    txt = C.gen_piece(g, p, 'CD.Dup.dupMain')
    z = _section(txt, 'CarveDev.DupZ')
    assert 'theorem bound_dup1 (n : Nat)' in z, txt
    assert 'CD.Dup.bound_dup1 (n + 1)' in _section(txt, 'CarveDev.DupUseZ'), txt
    keep = {'CD.Dup.useZ', DUP1}
    uz = _section(C.Carver(g).carve(keep, g.have_names(keep), rename=C.collision_renames(g)),
                  'CarveDev.DupUseZ')
    assert 'theorem useZ (n : Nat) : n ≤ n + 1 := bound_dup1 n' in uz, uz
    # DupA's copy and its users keep the name, wherever they are carved
    assert 'theorem bound (n : Nat) : n ≤ n + 1 := Nat.le_succ n' in _section(txt, 'CarveDev.DupA')
    assert 'useA (n : Nat) : n ≤ n + 1 := bound n' in _section(txt, 'CarveDev.DupUseA')
    # the topological order alone put DupUseA before DupZ, the environment's copy: the old failure
    assert txt.index('-- module CarveDev.DupA') < txt.index('-- module CarveDev.DupUseA')


def test_duplicates_without_dup_records_are_read_from_the_commands(tmp_path):
    # a decl graph recorded before DeclGraph wrote `dup` records: the copy is found by its command
    # (DupA's declares a name the environment puts in DupZ), its value's dependencies unknown
    lines = [l for l in open(os.path.join(FIX, 'decl_graph.jsonl'), encoding='utf-8') if '"dup":true' not in l]
    old = tmp_path / 'decl_graph.jsonl'
    old.write_text(''.join(lines), encoding='utf-8')
    g2 = C.Graph.load(str(old), FIX)
    assert g2.duplicates == [(DUP, 'CarveDev.DupA', [('CarveDev.DupZ', DUP1)], ['CarveDev.DupA'])]
    assert DUP1 in g2.nodes["CD.Dup.useZ'"].deps and DUP in g2.nodes['CD.Dup.useA2'].deps


def test_a_simp_lemma_a_module_never_saw_is_hidden_in_its_section(g):
    # oaiq-081 (SubexponentialSAT, ~40 hand patches): SimpLate's `@[simp] h_eq`, bundle material
    # (attributed), closed SimpUse's `simp` early in a piece holding both; SimpUse never imported it
    p = _tiny_plan(g, ['CD.Sp.simpTop'], 'SP', budget=1000)
    files = [C.gen_piece(g, p, n) for n in p['nodes']] + [C.gen_bundle(g, p, b['name']) for b in p['bundles']]
    use = [f for f in files if '-- module CarveDev.SimpUse' in f]
    assert use
    for f in use:
        sec = _section(f, 'CarveDev.SimpUse')
        assert 'attribute [-simp] _root_.CD.Sp.h_eq' in sec, f
    for f in files:
        if '-- module CarveDev.SimpLate' in f:
            assert '[-simp]' not in _section(f, 'CarveDev.SimpLate')
    # never a library lemma, and only where a kept declaration calls the default simp set
    assert all(re.findall(r'\[-simp\] (.*)', f) in ([], ['_root_.CD.Sp.h_eq']) for f in files)
    # imported (from a bundle) rather than kept earlier: hidden all the same
    txt = C.Carver(g).carve({'CD.Sp.use'}, g.have_names({'CD.Sp.use', 'CD.Sp.h', 'CD.Sp.h_eq'}))
    assert 'attribute [-simp] _root_.CD.Sp.h_eq' in _section(txt, 'CarveDev.SimpUse')
    # not imported: nothing to hide (and naming it would be an unknown constant)
    txt = C.Carver(g).carve({'CD.Sp.use'}, g.have_names({'CD.Sp.use', 'CD.Sp.h'}))
    assert '[-simp]' not in txt


def test_a_notation_written_with_a_section_variable_reads_it_as_the_variable(g):
    # oaiq-081: `local notation "seeded" => … run.output`, `run` a section variable, recorded by
    # LeanInfo as the theorem `run` of the namespace: the stub dropped `seeded` (and `both`, written
    # with it), and the target `run` renamed `run_oai` turned the field into `run.run_oai`
    assert 'CD.NV.run' not in g.nodes['CD.NV.uses'].deps
    p = _tiny_plan(g, ['CD.NV.uses', 'CD.NV.both_run'], 'NV')
    stub = C.gen_stub(g, p, 'CD.NV.uses')
    assert 'local notation "seeded"' in stub and 'local notation "both"' in stub, stub
    keep = set(p['pieces']['CD.NV.uses']['keep']) | {'CD.NV.run'}
    txt = C.Carver(g).carve(keep, g.have_names(keep | {k for b in p['bundles'] for k in b['nodes']}),
                            rename={'CD.NV.run': 'run_oai'})
    from p2mlib.leantext import strip
    body = strip(txt)
    assert 'theorem run_oai' in body and 'run.run_oai' not in body and 'run.output' in body, txt


def test_an_export_in_a_block_without_declarations_stays(g):
    # oaiq-081: `namespace PA / export PolynomialAlgorithm (denote) / end PA` went with its block,
    # which holds no declaration, and the piece's `PA.denote` was unknown
    p = _tiny_plan(g, ['CD.NV.denote_zero'], 'EX')
    for txt in (C.gen_piece(g, p, 'CD.NV.denote_zero'), C.gen_stub(g, p, 'CD.NV.denote_zero')):
        assert 'export PolyAlg (denote)' in txt, txt


def test_a_library_coercion_local_instance_comes_back(g):
    # oaiq-096 (`Wiener`): `local instance : Coe (E → ℝ) (E → ℂ)` leaves no constant and no instance
    # problem, so nothing brought it back; it was in force for every declaration of its section
    p = _tiny_plan(g, ['CD.CL.coerced'], 'CO')
    for txt in (C.gen_piece(g, p, 'CD.CL.coerced'), C.gen_stub(g, p, 'CD.CL.coerced')):
        sec = _section(txt, 'CarveDev.CoeLocal') if '-- module' in txt else txt
        m = re.search(r'local instance \S+ : Coe \(Nat → Nat\) \(Nat → Int\)', sec)
        assert m and m.start() < sec.index('theorem coerced'), sec


def test_a_local_attribute_of_an_imported_declaration_is_applied_again(g):
    # oaiq-096: `@[local gcongr] theorem norm_lt_norm_of_nonneg` kept in a bundle; the attribute ends
    # with the bundle's section, so `gcongr` in the piece "did not make progress". Here `@[local
    # simp] k_eq` (attributed, so bundle material) and `uses_k := by simp`.
    p = _tiny_plan(g, ['CD.CL.uses_k'], 'LA')
    assert any('CD.CL.k_eq' in b['nodes'] for b in p['bundles'])
    sec = _section(C.gen_piece(g, p, 'CD.CL.uses_k'), 'CarveDev.CoeLocal')
    assert 'attribute [local simp] _root_.CD.CL.k_eq\ntheorem uses_k' in sec, sec
    # the statement does not call simp: nothing to apply there
    assert 'attribute [local simp]' not in C.gen_stub(g, p, 'CD.CL.uses_k')


def test_a_local_attribute_with_modifiers_is_wanted_by_its_tactic():
    # GRHLean top-down level 1: `@[local grind! .] instance instHeegD` went into a bundle, and the piece's
    # `by grind [PrimeSevenModEight]` failed: the token looked for was `grind!`, which no proof writes
    w = C.local_attr_wanted
    assert w('grind! .', 'by grind [PrimeSevenModEight]', 'instHeegD')
    assert w('grind =', 'by grind', 'foo')
    assert not w('grind! .', 'by simp', 'instHeegD')
    assert w('grind! .', 'exact (instHeegD P).2', 'instHeegD')
    assert w('gcongr', 'by gcongr', 'x') and not w('gcongr', 'by simp', 'x')
    assert w('simp', 'by simp', 'k_eq') and not w('simp', 'by rfl', 'k_eq')
    assert w('instance 100', 'by rfl', 'i')


def test_a_theorem_with_universes_only_under_max_is_not_made_a_statement(g):
    # oaiq-124: `{σ : Type (max us v)}` (`us` nowhere bare): WA "stuck at solving universe
    # constraint"; the carver keeps such a theorem inside its importers' pieces
    assert g.consts['CD.UM.maxOnly']['mu'] == ['u', 'v']
    assert 'mu' not in g.consts['CD.UM.bare']
    assert C.max_only_universes(g, 'CD.UM.umTop') == ['v']
    p = C.make_plan(g, ['CD.UM.umTop'], budget=0.0001, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='UM')
    assert 'CD.UM.bare' in p['nodes'] and 'CD.UM.maxOnly' not in p['nodes']
    assert p['max_only_universes'] == {'CD.UM.umTop': ['v']}


@pytest.mark.lean
def test_duplicates_simp_leaks_notations_coercions_and_local_attributes_compile(g, tmp_path):
    for i, (targets, prefix) in enumerate([
            (['CD.Dup.dupMain'], 'DUP'), (['CD.Sp.simpTop'], 'SP'),
            (['CD.NV.uses', 'CD.NV.both_run'], 'NV'), (['CD.CL.coerced', 'CD.CL.uses_k'], 'CO')]):
        d = tmp_path / str(i)
        d.mkdir()
        _compile_in_publish_order(g, _tiny_plan(g, targets, prefix), d)
    # the max-only universes: every file compiles, and only the target umTop (its `v` only under
    # `max`, which make_plan warns about) fails the verifier's check, as oaiq-124's statement did;
    # maxOnly, never made a statement, does not
    d = tmp_path / 'um'
    d.mkdir()
    p = _tiny_plan(g, ['CD.UM.umTop'], 'UM', budget=0.0001)
    assert 'CD.UM.maxOnly' not in p['nodes']
    with pytest.raises(C.CarveError, match=r'(?s)Chk_CD_UM_umTop.*oaiq-124'):
        _compile_in_publish_order(g, p, d)


def test_make_plan_computes_each_pieces_bundle_closure_once():
    # oaiq-098: `{k for k in B if bidx[k] in _bundle_closure(bimp, bks)}` ran the closure once per element of B
    # (564k) for every statement; `plan` then ran for hours. The closure is computed once per piece.
    import inspect
    src = inspect.getsource(C._plan_round)
    assert 'in _bundle_closure(' not in src


def test_file_generators_reuse_the_graphs_collision_renames():
    # oaiq-098: `gen` on 564k declarations spent hours in collision_renames(g), recomputed for every bundle,
    # statement and piece; the graph caches it (g.collision_renames()), the callers copy it before updating.
    import inspect
    for fn in (C.gen_bundle, C.gen_stub, C.gen_piece, C.absent_instances):
        assert ' collision_renames(g)' not in inspect.getsource(fn), fn.__name__


def test_omit_losing_a_gone_class_drops_its_whole_instance_binder():
    # q139 (KMedian Def_OAIQ053K053): `omit [Coding T] [Fintype D] [Coding D] [Hardcoded D]` with the class
    # `Hardcoded` gone came out as `omit … [Coding D] [D]`; the measure repair then deleted the whole
    # line, so `RawWalk.at_correct` took `[Coding T]` again and `row_correct` (omitting it) failed
    src = b'omit [Coding T] [Fintype D] [Coding D] [Hardcoded D]\n'
    h = src.index(b'Hardcoded')
    edits, empty = C._binder_cut_edits(src, 0, len(src), [{'start': h, 'end': h + len(b'Hardcoded')}])
    parts, cur = C._apply(src, 0, edits)
    assert (b''.join(parts) + src[cur:]).decode() == 'omit [Coding T] [Fintype D] [Coding D] \n'
    assert not empty
    # a plain identifier goes alone; nothing left (an `in` head too) means the command goes
    src = b'omit hx in\n'
    edits, empty = C._binder_cut_edits(src, 0, len(src), [{'start': 5, 'end': 7}])
    assert empty
    src = b'omit [Hardcoded D] hp\n'
    edits, empty = C._binder_cut_edits(src, 0, len(src), [{'start': 6, 'end': 15}])
    parts, cur = C._apply(src, 0, edits)
    assert (b''.join(parts) + src[cur:]).decode() == 'omit hp\n' and not empty


def test_a_named_local_notation_loses_its_name_in_generated_files(g):
    # q142 (JointDickman `Erdos970_PNT5_Strong`): `local notation (name := mellintransform2) "𝓜" => …` is
    # a private declaration; the piece and its statement stub both declared it, and the server-shape check
    # (solution, then statement, in one file) failed "private declaration … has already been declared".
    # Generated files drop the `(name := …)`: an anonymous local notation repeats without trouble.
    p = _tiny_plan(g, ['CD.NN.tw_top'], 'NN')
    for txt in (C.gen_piece(g, p, 'CD.NN.tw_top'), C.gen_stub(g, p, 'CD.NN.tw_top')):
        assert 'local notation "𝓣" => twice\n' in txt, txt
        assert 'local infixl:65 " ⊞ " => Nat.add\n' in txt, txt
        assert '(name :=' not in C.strip(txt), txt


def _declarations_of_the_notation_seen(g, p, txt, bundles):
    return _with_bundles(g, p, txt, bundles).count('infixr:80 " ⋈ " => glue')


def test_a_global_notation_an_imported_bundle_carries_is_not_declared_again(g):
    # q888 (Yamabe Def_OAIQ888YS011, 2026-12-23): `infixr:80 " |>+ " => concatPath` was in bundle 002 and,
    # its module being split, again in 011, which imports 002: "Ambiguous term p |>+ q, Possible
    # interpretations" twice the same. A file sees each global notation once.
    p = _tiny_plan(g, ['CD.GN.far_eq', 'CD.GN.glued_top'], 'GN', bundle_budget=0.0001, chunker='schedule')
    mine = [b for b in p['bundles'] if any(g.nodes[k].module == 'CarveDev.GlobNotaA' for k in b['nodes'])]
    assert len(mine) > 1                                       # the module is split
    for b in p['bundles']:
        txt = C.gen_bundle(g, p, b['name'])
        assert _declarations_of_the_notation_seen(g, p, txt, b['imports']) <= 1, txt
    for n in p['pieces']:
        txt = C.gen_piece(g, p, n)
        bs = set(p['pieces'][n]['bundles'])
        for i in p['pieces'][n]['imports']:
            bs |= set(p['stubs'][i]['bundles'])
        assert _declarations_of_the_notation_seen(g, p, txt, bs) == 1, txt


@pytest.mark.lean
def test_a_split_modules_global_notation_compiles(g, tmp_path):
    _compile_in_publish_order(
        g, _tiny_plan(g, ['CD.GN.far_eq', 'CD.GN.glued_top'], 'GN', bundle_budget=0.0001, chunker='schedule'), tmp_path)


def _with_bundles(g, p, txt, names):
    """A generated file's text and that of every bundle it imports, directly or not."""
    pos, bimp, _ = C._plan_index(p)
    cl = C._bundle_closure(bimp, [pos[n] for n in names])
    return txt + ''.join(C.gen_bundle(g, p, p['bundles'][i]['name']) for i in sorted(cl))


def test_a_module_made_only_of_an_export_block_comes_with_its_aliases(g):
    # q142 (JointDickman_Counting_BilinearEnergy): a module holding only `namespace … / export
    # Problem337.VaughanBilinear (energy_identity …) / end` was never carried: the pieces calling
    # `BilinearEnergy.energy_identity` had the theorem's module, not the alias ("Unknown identifier").
    # The export command is a node, and a declaration naming one of its aliases depends on it.
    ex = g.cmd_node[('CarveDev.ExpOnly', next(c.index for c in g.infos['CarveDev.ExpOnly'].commands
                                              if c.short_kind == 'export'))]
    assert g.nodes[ex].deps == {'CD.EX.Impl.val', 'CD.EX.Impl.val_eq'}
    assert ex in g.nodes['CD.EX.uses_alias'].sig and ex in g.nodes['CD.EX.uses_alias_top'].sig
    # the original names are no use of the alias
    assert ex not in g.nodes['CD.EX.Impl.val_eq'].deps
    p = _tiny_plan(g, ['CD.EX.uses_alias_top'], 'EX')
    pc = p['pieces']['CD.EX.uses_alias_top']
    for txt in (_with_bundles(g, p, C.gen_piece(g, p, 'CD.EX.uses_alias_top'), pc['bundles']),
                _with_bundles(g, p, C.gen_stub(g, p, 'CD.EX.uses_alias_top'),
                              p['stubs']['CD.EX.uses_alias_top']['bundles'])):
        assert 'namespace CD.EX.Alias\nexport CD.EX.Impl (val val_eq)\nend CD.EX.Alias' in txt, txt


def test_a_standalone_attribute_its_targets_bundle_already_ran_is_not_repeated(g):
    # q141: `attribute [aesop …] X Y` after shim lemmas came back in every file keeping a declaration of
    # its section, so a piece importing the bundle that declared X and ran the command ran it again, and
    # aesop refuses a rule registered twice (17 of 47 pieces). A global attribute command drops the
    # targets this file imports from their own module's bundle: the command ran there.
    p = _tiny_plan(g, ['CD.AR.useRS'], 'AR')
    b = next(x for x in p['bundles'] if 'CD.AR.R.flip' in x['nodes'])
    assert 'CD.AR.S.flip' in b['nodes']
    assert 'attribute [symm] R.flip S.flip\n' in C.gen_bundle(g, p, b['name'])
    sec = _section(C.gen_piece(g, p, 'CD.AR.useRS'), 'CarveDev.AttrReg')
    assert 'attribute [symm]' not in sec, sec
    # a local one ends with its section: it stays
    assert 'attribute [local symm] R.flip\n' in sec, sec
    # targets split across files: the one this file declares keeps the attribute
    keep = {'CD.AR.S.flip', 'CD.AR.useS'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep | {'CD.AR.R', 'CD.AR.S', 'CD.AR.R.flip'})),
                   'CarveDev.AttrReg')
    assert 'attribute [symm] S.flip\n' in sec, sec
    # left without targets, a list with brackets inside goes too (it stayed, unparsable)
    assert C._no_attribute_targets('attribute [aesop safe apply (rule_sets := [Foo])] ')
    assert C._no_attribute_targets('attribute [-simp]\n') and not C._no_attribute_targets('attribute [-simp] x')
    assert not C._no_attribute_targets('attribute [aesop safe (rule_sets := [Foo])] X')


@pytest.mark.lean
def test_named_notations_export_modules_and_registered_attributes_compile(g, tmp_path):
    # each solution compiles before its own statement in one file (the server-shape check)
    for i, (targets, prefix) in enumerate([(['CD.NN.tw_top'], 'NN'), (['CD.EX.uses_alias_top'], 'EX'),
                                           (['CD.AR.useRS'], 'AR')]):
        d = tmp_path / str(i)
        d.mkdir()
        _compile_in_publish_order(g, _tiny_plan(g, targets, prefix), d)


def test_print_sorries_is_a_diagnostic_command():
    # q145 (Gromov package): `#print sorries foo` (Mathlib's `printSorriesStx`) was kept in a carved bundle, where
    # `foo` had gone to another item: "Unknown constant"; like `#print axioms` it never belongs in a published file
    from p2mlib import carve, prune
    assert 'printSorriesStx' in carve.DIAGNOSTIC and 'printSorriesStx' in prune.DIAGNOSTIC


def test_run_cmd_is_dropped_like_a_diagnostic_command():
    # q151 (2026-11-02): OpenAI's `run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry
    # env "polar_offset_nonpos"` was kept in five statements; the platform refused them ("`run_cmd` — arbitrary
    # elaboration-time code execution", "`modifyEnv` — mutates the elaboration environment")
    from p2mlib import carve, prune
    from p2mlib import leantext as L
    for k in ('runCmd', 'runElab', 'runMeta'):
        assert k in carve.DIAGNOSTIC and k in prune.DIAGNOSTIC
    text = 'theorem t : True := trivial\nrun_cmd Lean.modifyEnv fun env => env\n  run_elab pure ()\n'
    assert [(n, k) for n, k, _ in L.guard_problems(text)] == [(2, 'run_cmd'), (2, 'modifyEnv'), (3, 'run_elab')]


# ---- the closure chunker (q149/q153, 2026-11-03): bundles grouped by what their members depend on ----

def _ns_graph(deps, cost):
    from types import SimpleNamespace as NS
    nodes = {k: NS(deps=set(v), size=100, module='M') for k, v in deps.items()}
    return NS(nodes=nodes), dict(cost)


def _chunk_closures(g, chunks):
    where = {k: i for i, ch in enumerate(chunks) for k in ch}
    imps = [{where[d] for k in ch for d in g.nodes[k].deps if d in where and where[d] != i} for i, ch in enumerate(chunks)]
    clos = []
    for i in range(len(chunks)):                       # chunks come imports-first
        assert all(j < i for j in imps[i]), 'chunk %d imports a later one' % i
        c = {i}
        for j in imps[i]:
            c |= clos[j]
        clos.append(c)
    return where, clos


def _tables_and_uses():
    # 40 heavy tables, one aggregate over all of them, and light declarations each using two light bases
    deps, cost = {}, {}
    for i in range(40):
        deps['T%02d' % i], cost['T%02d' % i] = [], 10.0
        deps['L%02d' % i], cost['L%02d' % i] = [], 0.5
    for i in range(40):
        deps['use%02d' % i], cost['use%02d' % i] = ['L%02d' % i, 'L%02d' % ((i + 1) % 40)], 0.5
    deps['agg'], cost['agg'] = ['T%02d' % i for i in range(40)], 1.0
    deps['top'], cost['top'] = ['agg', 'use00'], 1.0
    return deps, cost


def test_closure_chunker_never_makes_a_light_declaration_pay_for_a_heavy_chain():
    # q149: MutuallyUnbiased bundle D228 imported a 1.64 GB chain while its own declarations needed 0.05 GB:
    # the schedule chunker put declarations with unrelated dependencies together, and every importer
    # paid for all of them
    deps, cost = _tables_and_uses()
    g, cost = _ns_graph(deps, cost)
    B = set(deps)

    def worst_light(chunks):
        where, clos = _chunk_closures(g, chunks)
        return max(sum(cost[k] for i in clos[where['use%02d' % j]] for k in chunks[i]) for j in range(40))
    sched = C.chunk_bundles_schedule(g, B, cost, 30.0, 10**6)
    clo = C.chunk_bundles_closure(g, B, cost, 30.0, 10**6)
    assert worst_light(sched) > 300                     # some light use sits on the aggregate's chain
    # what remains is co-membership (a bundle's own other members), bounded by the budget per bundle
    assert worst_light(clo) <= 2 * 30.0
    assert sorted(k for ch in clo for k in ch) == sorted(B)
    assert all(sum(cost[k] for k in ch) <= 30.0 for ch in clo)


def test_closure_chunker_keeps_fixed_chunks_first_and_unchanged():
    deps, cost = _tables_and_uses()
    g, cost = _ns_graph(deps, cost)
    fixed = [['T00', 'T01'], ['L00']]
    clo = C.chunk_bundles_closure(g, set(deps), cost, 30.0, 10**6, frozen=fixed)
    assert clo[:2] == fixed
    assert sorted(k for ch in clo for k in ch) == sorted(deps)
    _chunk_closures(g, clo)                              # acyclic, imports first


def test_closure_chunker_through_make_plan(g):
    p = C.make_plan(g, ['CD.uses_sized'], budget=0.05, piece_size=10**6, bundle_budget=0.0001,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='S', chunker='closure')
    assert C.check_plan(g, p) == []
    where = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    assert 'CD.sizedZero' in where and 'CD.Space.size_eq' in where   # silent simp lemmas stay visible


def test_chain_report_names_the_heaviest_bundle_chains_and_their_mixing():
    # q149/q153: a bundle's chain (everything importing it brings) against what its own members need
    deps, cost = _tables_and_uses()
    g, cost = _ns_graph(deps, cost)
    chunks = C.chunk_bundles_schedule(g, set(deps), cost, 30.0, 10**6)
    bundles = [{'name': 'X%d' % i, 'nodes': ch, 'cost': sum(cost[k] for k in ch),
                'imports': sorted({'X%d' % j for k in ch for d in g.nodes[k].deps
                                   for j, c2 in enumerate(chunks) if d in c2 and j != i})}
               for i, ch in enumerate(chunks)]
    rows = C.chain_report(g, {'bundles': bundles}, top=3)
    assert len(rows) == 3 and rows[0]['chain'] >= rows[1]['chain'] >= rows[2]['chain']
    assert rows[0]['chain'] > 300 and all(r['needs'] <= r['chain'] for r in rows)
    assert set(rows[0]) == {'bundle', 'chain', 'needs', 'bundles'}


def _split_graph(deps):
    from types import SimpleNamespace as NS
    nodes = {k: NS(deps=set(v), sig=set(v), size=100, module='M', attributed=False, instance=False)
             for k, v in deps.items()}
    return NS(nodes=nodes, closure_mask={'M': 0}, quiet_private=set)


def _split_plan(xdeps):
    # P0 <- X (four declarations) <- C1 (needs x1 only), C2 (needs x4); statement s needs x1
    deps = {'base': [], 'c1': ['x1'], 'c2': ['x4'], 's': ['x1']}
    deps.update(xdeps)
    g = _split_graph(deps)
    plan = {'bundles': [{'name': 'B000', 'nodes': ['base'], 'imports': []},
                        {'name': 'B001', 'nodes': ['x1', 'x2', 'x3', 'x4'], 'imports': ['B000']},
                        {'name': 'B002', 'nodes': ['c1'], 'imports': ['B001']},
                        {'name': 'B003', 'nodes': ['c2'], 'imports': ['B001']}],
            'stubs': {'s': {'bundles': ['B001']}},
            'pieces': {'s': {'keep': ['s'], 'bundles': ['B001'], 'imports': []}}}
    return g, plan, {k: 10.0 for k in deps}


def test_split_only_leaves_the_old_name_on_the_top_of_a_chain_and_importers_unchanged():
    # q172: OAIQ106E011 split after publish_early into E011 + E196 (E196 importing E011); seven importers
    # changed to import E196 and stayed locked as frozen. Given the old name, the top part is what they
    # import, and they get the lower part through it: no importer's text changes
    g, plan, cost = _split_plan({'x1': ['base'], 'x2': ['x1'], 'x3': ['x2'], 'x4': ['x3']})
    q = C.split_bundles(g, plan, ['B001'], cost, 25.0, 'B', top_keeps_name=True)
    new = {b['name']: b for b in q['bundles']}
    assert len(new) == 5 and sorted(new['B001']['nodes']) == ['x3', 'x4']
    low = next(n for n in new if n not in {'B000', 'B001', 'B002', 'B003'})
    assert sorted(new[low]['nodes']) == ['x1', 'x2'] and new[low]['imports'] == ['B000']
    assert new['B001']['imports'] == [low]
    for n in ('B002', 'B003'):
        assert new[n]['imports'] == ['B001']              # unchanged, though B002 needs only the low part
    assert q['stubs']['s']['bundles'] == ['B001'] and q['pieces']['s']['bundles'] == ['B001']
    pos = {b['name']: i for i, b in enumerate(q['bundles'])}
    assert all(pos[i] < pos[b['name']] for b in q['bundles'] for i in b['imports'])
    # without the flag the first part keeps the name, and B003 (needing x4) imports the new part
    q0 = C.split_bundles(g, plan, ['B001'], cost, 25.0, 'B')
    assert sorted({b['name']: b for b in q0['bundles']}['B001']['nodes']) == ['x1', 'x2']


def test_split_only_of_independent_parts_keeps_the_name_on_the_first_part():
    # parts that do not form a chain: no part reaches all the others, so the importers must change
    g, plan, cost = _split_plan({'x1': ['base'], 'x2': ['base'], 'x3': ['base'], 'x4': ['base']})
    q = C.split_bundles(g, plan, ['B001'], cost, 25.0, 'B', top_keeps_name=True)
    new = {b['name']: b for b in q['bundles']}
    assert sorted(new['B001']['nodes']) == ['x1', 'x2']
    assert new['B003']['imports'] != ['B001']
    cli = _carve_script()
    assert cli.changed_importer_files(plan, q, ['B001']) == ['Def_B003.lean']


def test_chain_verdict_against_the_servers_cold_build():
    # q154: plan 369 s, measured up to 576 s; cold-worker retries cleared ~340 s (q172): a warning, never a stop
    assert C.chain_verdict(120) == 'fits'
    assert C.chain_verdict(200).startswith('WARN over %d s' % C.CHAIN_WARN)
    assert 'cold build' in C.chain_verdict(369) and 'publish_early' in C.chain_verdict(369)
    plan = {'bundles': [{'name': 'A', 'imports': []}, {'name': 'B', 'imports': ['A']},
                        {'name': 'C', 'imports': ['B']}, {'name': 'D', 'imports': []}]}
    ch = C.bundle_chains(plan)
    assert ch['C'] == {'A', 'B', 'C'} and ch['D'] == {'D'}


def test_split_only_thaws_changed_importers_once_published_and_keeps_every_old_plan(tmp_path):
    # q172: after publish_early the importers a split changes are frozen and never posted: gen keeps their
    # old imports unless pipeline.json `thaw` lists them; and a second split overwrote plan.pre_split.json
    cli = _carve_script()
    g, plan, cost = _split_plan({'x1': ['base'], 'x2': ['base'], 'x3': ['base'], 'x4': ['base']})
    cfgp = tmp_path / 'config.json'
    cfgp.write_text('{}')
    assert cli.thaw_importers(str(cfgp), ['Def_B003.lean']) is False        # not a published carve
    (tmp_path / 'pipeline.json').write_text(json.dumps({'thaw': ['Def_Z.lean'], 'folder': 'F'}))
    assert cli.thaw_importers(str(cfgp), ['Def_B003.lean']) is False        # nothing frozen yet
    (tmp_path / 'published').mkdir()
    (tmp_path / 'published' / 'plan.json').write_text('{}')
    assert cli.thaw_importers(str(cfgp), ['Def_B003.lean', 'Thm_s.lean']) is True
    p = json.loads((tmp_path / 'pipeline.json').read_text())
    assert p['thaw'] == ['Def_B003.lean', 'Def_Z.lean', 'Thm_s.lean'] and p['folder'] == 'F'
    plan_p = str(tmp_path / 'plan.json')
    assert cli.keep_backup(plan_p, '.pre_split') == str(tmp_path / 'plan.pre_split.json')
    (tmp_path / 'plan.pre_split.json').write_text('first')
    assert cli.keep_backup(plan_p, '.pre_split') == str(tmp_path / 'plan.pre_split.json')
    assert (tmp_path / 'plan.pre_split.1.json').read_text() == 'first'
    (tmp_path / 'plan.pre_split.json').write_text('second')
    cli.keep_backup(plan_p, '.pre_split')
    assert (tmp_path / 'plan.pre_split.2.json').read_text() == 'second'


def test_command_line_split_only_keeps_a_consistent_plan(tmp_path):
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    cfg.write_text(json.dumps({'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'],
                               'targets': TARGETS, 'external': ['CD.main'], 'work': str(work),
                               'out': str(tmp_path / 'out'), 'bundle_prefix': 'CDB', 'chunker': 'schedule',
                               'budget': 0.05, 'bundle_budget': 0.05, 'bytes_per_second': 10000}))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')

    def run(*a):
        r = subprocess.run([sys.executable, script] + list(a), capture_output=True, text=True)
        assert r.returncode == 0, r.stdout + r.stderr
        return r.stdout
    run('plan', str(cfg))
    P = json.loads((work / 'plan.json').read_text())
    big = max(P['bundles'], key=lambda b: len(b['nodes']))
    assert len(big['nodes']) > 1
    times = {b['name']: {'secs': 99.0 if b is big else 1.0, 'ok': True} for b in P['bundles']}
    (tmp_path / 'times.json').write_text(json.dumps(times))
    out = run('split', str(cfg), str(tmp_path / 'times.json'), '--limit', '60', '--only', big['name'])
    assert 'split %s' % big['name'] in out
    Q = json.loads((work / 'plan.json').read_text())
    assert len(Q['bundles']) > len(P['bundles']) and big['name'] in {b['name'] for b in Q['bundles']}
    assert 'plan OK' in run('check', str(cfg))
    assert not (tmp_path / 'pipeline.json').exists()


def test_a_global_notation_of_an_imported_module_is_a_dependency_of_its_users(monkeypatch):
    # q249: Sphere Eversion's `Notations` module holds only global notations; the declarations of
    # later modules that use `⬝` or `𝒞` left it behind and the bundle failed at the first use.
    # Lean's kinds_used knows only a file's own notations, so the use is read from the text.
    from types import SimpleNamespace as NS
    texts = {('N', 0): 'notation "𝒞" => ContDiff ℝ', ('N', 1): 'local notation "LOC" => 1',
             ('N', 2): 'theorem anchor : True := trivial'}
    cmd = lambda i, k: NS(index=i, short_kind=k)
    class Info:
        def __init__(self, mod, commands, bodies):
            self.mod, self.commands, self.bodies = mod, commands, bodies
        def command_span(self, i):
            return (i, i)
        def slice(self, a, b):
            return self.bodies[a]
    infos = {'N': Info('N', [cmd(0, 'notation'), cmd(1, 'notation'), cmd(2, 'theorem')], {2: texts[('N', 2)]}),
             'U': Info('U', [cmd(0, 'def'), cmd(1, 'def')], {0: 'def f := 𝒞 ∞ g + LOC', 1: 'def h := 1'}),
             'X': Info('X', [cmd(0, 'def')], {0: 'def k := 𝒞 ∞ g'})}
    monkeypatch.setattr(C.leanedit, 'text', lambda info, i: texts[(info.mod, i)])
    nodes = {k: NS(ndeps=set(), module=m, cmd=i) for k, m, i in
             (('anchor', 'N', 2), ('f', 'U', 0), ('h', 'U', 1), ('k', 'X', 0))}
    fake = NS(infos=infos, _scoped_cmds=set(), scoped={}, exports={}, nodes=nodes, cmd_node={},
              by_module={'N': ['anchor'], 'U': ['f', 'h'], 'X': ['k']},
              sees=lambda m, d: (m, d) in {('U', 'N')})
    C.Graph._cross_module_notation_deps(fake)
    assert nodes['f'].ndeps == {'anchor'}      # uses 𝒞; the local notation LOC never crosses a module
    assert nodes['h'].ndeps == set()           # does not use it
    assert nodes['k'].ndeps == set()           # a module that does not import it


def test_a_module_of_notations_alone_gets_a_node_its_users_depend_on(monkeypatch):
    # q249: Sphere Eversion's `Notations` has no declaration at all
    from types import SimpleNamespace as NS
    cmd = lambda i, k: NS(index=i, short_kind=k)
    class Info:
        def __init__(self, commands, bodies):
            self.commands, self.bodies = commands, bodies
        def command_span(self, i):
            return (i, i + 1)
        def slice(self, a, b):
            return self.bodies[a]
    infos = {'N': Info([cmd(0, 'notation'), cmd(1, 'notation3')], {}),
             'U': Info([cmd(0, 'def')], {0: 'def f := hull s'})}
    texts = {0: 'notation "hull" => convexHull ℝ', 1: 'notation3 "∀ᶠ " (...) " near " s => s'}
    monkeypatch.setattr(C.leanedit, 'text', lambda info, i: texts[i] if info is infos['N'] else '')
    nodes = {'f': NS(ndeps=set(), module='U', cmd=0)}
    fake = NS(infos=infos, _scoped_cmds=set(), scoped={}, exports={}, nodes=nodes, cmd_node={},
              by_module={'U': ['f']}, sees=lambda m, d: (m, d) == ('U', 'N'))
    fake.by_module = __import__('collections').defaultdict(list, fake.by_module)
    C.Graph._cross_module_notation_deps(fake)
    assert nodes['f'].ndeps == {'«gnotation»:N:0'}
    assert nodes['«gnotation»:N:0'].module == 'N' and fake.cmd_node[('N', 0)] == '«gnotation»:N:0'


# ---- definitions that pull the development into bundles (q257 lesson, 2026-11-11) ----------------------
# q250 `tr`: `largeGaussianPair` is a structure-valued def whose fields are proofs, and the operator defs use
# kernel-bound theorems: 184 bundles, 0 statements; 5,420 s of bundled theorems against 300 s of definitions.

def _entries_graph():
    from types import SimpleNamespace as NS
    D = lambda *deps: NS(theorem=False, deps=set(deps), sig=set())
    T = lambda *deps: NS(theorem=True, deps=set(deps), sig=set())
    nodes = {'pair': D('fourier', 'radial'), 'op': D('kbound'), 'fourier': T('f1', 'f2'), 'f1': T('f2'),
             'f2': T(), 'radial': T(), 'kbound': T('f2'), 'lonely': T(), 'goal': T('pair')}
    nodes['goal'].sig = {'pair', 'radial'}
    plan = {'bundles': [{'name': 'X0', 'nodes': ['pair', 'op', 'fourier', 'f1', 'f2', 'radial', 'kbound', 'lonely']}],
            'stubs': {'goal': {'bundles': ['X0']}}}
    cost = {'pair': 2, 'op': 3, 'fourier': 100, 'f1': 200, 'f2': 50, 'radial': 10, 'kbound': 40, 'lonely': 7}
    return NS(nodes=nodes), plan, cost


def test_definition_entries_list_the_theorems_definitions_pull_in_with_their_chains():
    g, plan, cost = _entries_graph()
    r = C.definition_entries(g, plan, cost)
    assert (r['theorems'], r['theorem_cost'], r['definitions'], r['definition_cost']) == (6, 407, 2, 5)
    rows = {e['entry']: e for e in r['entries']}
    assert sorted(rows) == ['fourier', 'kbound', 'radial']          # `lonely` is no definition's
    assert rows['fourier']['chain'] == 350 and rows['fourier']['theorems'] == 3 and rows['fourier']['users'] == ['pair']
    assert rows['kbound']['chain'] == 90 and rows['radial']['users'] == ['pair', 'sig:goal']
    assert [e['entry'] for e in r['entries']] == ['fourier', 'kbound', 'radial']   # heaviest chain first
    assert r['warn']


def test_definition_entries_stay_quiet_when_definitions_carry_the_bundles():
    g, plan, cost = _entries_graph()
    cost.update({'pair': 500, 'op': 500})
    assert not C.definition_entries(g, plan, cost)['warn']
    small = {k: v / 100 for k, v in _entries_graph()[2].items()}     # theorems far over, but cheap in all
    assert not C.definition_entries(g, plan, small)['warn']
    # frozen (published) bundles are past re-planning: left out
    assert C.definition_entries(g, dict(plan, frozen=['X0']), cost)['entries'] == []


def test_plan_prints_the_entry_table_and_warns(capsys):
    cli = _carve_script()
    g, plan, cost = _entries_graph()
    cli.print_entries(g, plan, cost)
    out = capsys.readouterr().out
    assert 'bundles hold 6 theorem(s) (407 s planned) and 2 definition(s) (5 s)' in out
    assert 'WARNING: definitions pull theorems into bundles' in out and '`forced`' in out
    assert '    350.0 s  fourier (3 theorems; used by pair)' in out


# ---------------------------------------------------------------- `private noncomputable` instances (q359)

PI = '_private.CarveDev.InstPriv.0.CD.PI.'


def test_a_private_noncomputable_anonymous_instance_gets_the_ports_name(g):
    # Duke MainUnconditional (q359): `private noncomputable instance : ∀ E, SMul …`, kept deprivatized in a
    # bundle, stayed anonymous (the instance pattern read the modifiers as `noncomputable private`); Lean
    # named it differently there, and a later section's `attribute [-instance]` under the port's name was
    # "Unknown constant"
    from types import SimpleNamespace as N
    for head in ('private noncomputable instance', 'noncomputable private instance',
                 'protected noncomputable instance', '@[simp] private unsafe instance (priority := 5)'):
        b = (head + ' : ∀ n : Nat, Tag (Fld n) := x').encode()
        assert C._anonymous_instance(N(text_bytes=b), N(start=N(byte=0), end=N(byte=len(b)))) == \
            len(head.encode()), head
    keep = {'CD.PI.Fld', 'CD.PI.Tag', PI + 'instTagFld'}
    txt = C.Carver(g).carve(keep, g.have_names(keep), deprivatize=True)
    assert re.search(r'^noncomputable instance instTagFld\s*:', txt, re.M), txt


def test_a_private_local_instance_of_an_earlier_bundle_comes_back_with_its_priority(g):
    # Duke MainUnconditional (q359): a module's four `private noncomputable local instance`s (a UniformSpace
    # at priority 50, …) were declared in the bundle holding its first part; the bundle holding the rest
    # did not put them back in force ("failed to synthesize TopologicalSpace"): the local-instance pattern
    # read the modifiers only as `noncomputable private`
    from types import SimpleNamespace as N
    head = b'private noncomputable local instance (priority := 50)'
    b = head + b'\n    fldUnif (n : Nat) : Unif (Fld n) := x'
    assert C._local_instance(N(text_bytes=b), N(start=N(byte=0), end=N(byte=len(b)))) == (True, None)
    b = head + b' : Unif Nat := x'
    assert C._local_instance(N(text_bytes=b), N(start=N(byte=0), end=N(byte=len(b)))) == (True, len(head))
    assert C._instance_priority(b) == '50'
    assert g.is_local_instance(PI + 'fldUnif') and g.is_local_instance(PI + 'fldInh')
    keep = {'CD.PI.Fld', 'CD.PI.Unif', 'CD.PI.fld_later'}
    have = g.have_names(keep | {'CD.PI.fldDefault', PI + 'fldUnif', PI + 'fldInh'})
    sec = _section(C.Carver(g).carve(keep, have), 'CarveDev.InstPriv')
    assert 'attribute [local instance 50] CD.PI.fldUnif\n' in sec, sec
    assert 'attribute [local instance] CD.PI.fldInh\n' in sec, sec
    assert sec.index('CD.PI.fldInh\n') < sec.index('theorem fld_later')


# ---------------------------------------------------------------- re-declared local instances (q362)

def test_a_local_instance_is_not_redeclared_without_the_instances_it_is_built_from(g):
    # Duke MainUnconditional (q362): a bundle re-declared `local instance …_r10b556_1 := FiniteDimensional.trans
    # ℚ A B` but not the section's two local instances whose `FiniteDimensional` instance synthesis found in
    # its body (they name a theorem of a later bundle): "failed to synthesize". Here `pair_default` uses
    # fdPairInh, which brings back fdPairFin1 (same carrier) and fdFin1; fdPairFin1 is `Fin1.up (Fd n) Nat`,
    # whose `[Fin1 (Fd n)]` is fdFin1, which names fin1_fd: the elaborated value names fdFin1, the text does not
    keep = {'CD.IP.Fd', 'CD.IP.Fin1', 'CD.IP.pair_default'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep | {'CD.IP.Fin1.up'})), 'CarveDev.InstPre')
    assert re.search(r'^local instance fdPairInh_r\w+', sec, re.M), sec
    assert not re.search(r'^local instance fd(?:Pair)?Fin1', sec, re.M), sec
    # with fin1_fd at hand both come back, fdFin1 first
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep | {'CD.IP.Fin1.up', 'CD.IP.fin1_fd'})),
                   'CarveDev.InstPre')
    a = re.search(r'^local instance fdFin1_r\w+', sec, re.M)
    b = re.search(r'^local instance fdPairFin1_r\w+', sec, re.M)
    assert a and b and a.start() < b.start(), sec
    # fdFin1 imported from a bundle: put back in force, and fdPairFin1 re-declared after it
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep | {'CD.IP.Fin1.up', 'CD.IP.fdFin1'})),
                   'CarveDev.InstPre')
    a = sec.find('attribute [local instance] CD.IP.fdFin1\n')
    b = re.search(r'^local instance fdPairFin1_r\w+', sec, re.M)
    assert a >= 0 and b and a < b.start(), sec


def test_a_used_local_instance_left_out_for_lack_of_its_prerequisites_is_reported(g):
    # when the kept declaration itself used it, the plan should have kept what it needs: say so (plan/gen
    # list g.lost_instances)
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    user = g2.nodes['CD.IP.pair_default']
    c = g2.infos[user.module].commands[user.cmd]
    c.insts = c.sig_insts = list(c.insts) + ['CD.IP.fdPairFin1']
    keep = {'CD.IP.Fd', 'CD.IP.Fin1', 'CD.IP.pair_default'}
    sec = _section(C.Carver(g2).carve(keep, g2.have_names(keep | {'CD.IP.Fin1.up'})), 'CarveDev.InstPre')
    assert not re.search(r'^local instance fdPairFin1', sec, re.M), sec
    info = g2.infos['CarveDev.InstPre']
    vc = info.commands[g2.nodes['CD.IP.fdPairFin1'].cmd]
    assert ('CarveDev.InstPre', vc.start.line, c.start.line) in g2.lost_instances, g2.lost_instances


# ---------------------------------------------------------------- an empty project namespace (q255)

def test_an_open_keeps_the_library_namespace_an_empty_project_one_shadows(g):
    # Jacobsthal (q255): `open … Asymptotics` inside `namespace Erdos970`, in a module that never saw the
    # vendored empty `namespace Erdos970.Asymptotics`, meant Mathlib's. DeclGraph listed Mathlib's
    # `Asymptotics` only if some project *constant* lay in a namespace ending in `Asymptotics`; none did, so
    # the carver took the token for the dead project namespace alone and dropped it ("Unknown identifier
    # `isBigO_iff`"). Here NsDeadA's empty CD.Dead.Array and core's Array.
    assert 'Array' in g.ext_ns
    keep = {'CD.Dead.range_zero'}
    sec = _section(C.Carver(g).carve(keep, g.have_names(keep)), 'CarveDev.NsDead')
    assert re.search(r'^open _root_\.Array$', sec, re.M), sec


def _one_piece_plan(t, bundle_nodes, name):
    bs = [{'name': name, 'nodes': bundle_nodes, 'imports': []}] if bundle_nodes else []
    return {'bundles': bs, 'nodes': [t], 'external_defs': {}, 'external': [],
            'stubs': {t: {'bundles': [b['name'] for b in bs]}},
            'pieces': {t: {'keep': [t], 'imports': [], 'bundles': [b['name'] for b in bs]}}}


@pytest.mark.lean
def test_private_redeclared_and_shadowed_context_compiles(g, tmp_path):
    # q359: fld_later's piece puts its bundle's deprivatized local instances back in force, fldUnif at
    # priority 50; q362: pair_default's piece re-declares fdPairInh and leaves out fdPairFin1, whose
    # fdFin1 it cannot have; q255: range_zero's piece keeps `open _root_.Array`
    plans = [_one_piece_plan('CD.PI.fld_later', ['CD.PI.Fld', 'CD.PI.Unif', 'CD.PI.Tag', PI + 'instTagFld',
                                                 PI + 'fldUnif', PI + 'fldInh', 'CD.PI.fldDefault'], 'PI0'),
             _one_piece_plan('CD.IP.pair_default', ['CD.IP.Fd', 'CD.IP.Fin1', 'CD.IP.Fin1.up'], 'IP0'),
             _one_piece_plan('CD.Dead.range_zero', [], None)]
    for i, p in enumerate(plans):
        d = tmp_path / str(i)
        d.mkdir()
        _compile_in_publish_order(g, p, d)


def test_gen_line_breaks_long_lines_but_not_frozen_copies(tmp_path):
    # q259 (2026-11-15): one-line data terms of 72k-163k characters timed out prove2.me's token scanner
    # 31 times each; line-broken, the same bundle went live first try. gen breaks such lines itself.
    from p2mlib.leantext import LONG_LINE
    long_def = 'def auxOnly : Nat := ' + 'Nat.add 0 (' * 3000 + '1' + ')' * 3000
    assert len(long_def) > LONG_LINE
    patches = tmp_path / 'patches.json'
    patches.write_text(json.dumps([{'literal_old': 'def auxOnly : Nat := 1', 'literal_new': long_def, 'why': 'test'}]))
    cfg, work, out, run = _carve_cli(tmp_path, 'first', patches=str(patches))
    run('plan', str(cfg))
    msg = run('gen', str(cfg))
    hit = [p for p in (out / 'lib').glob('Def_*.lean') if 'auxOnly' in p.read_text()]
    assert hit and 'LONG LINE' not in msg
    txt = hit[0].read_text()
    assert 'def auxOnly : Nat := Nat.add 0' in txt and max(len(x) for x in txt.split('\n')) < LONG_LINE
    assert re.sub(r'\s+', ' ', txt).count(re.sub(r'\s+', ' ', long_def)) == 1          # whitespace only
    # a published (frozen) copy keeps its long line as published (bundles published before this, q259's
    # OAIQ259US018), and is not reported as drift: undo the line breaks in it
    pub = tmp_path / 'published'
    pub.mkdir()
    for p in (out / 'lib').glob('Def_*.lean'):
        (pub / p.name).write_text(p.read_text())
    a = txt.index('def auxOnly')
    b = txt.index('\n', txt.index('1' + ')' * 100, a))
    flat = txt[:a] + txt[a:b].replace('\n    ', ' ') + txt[b:]
    assert long_def in flat
    (pub / hit[0].name).write_text(flat)
    names = sorted(p.name[4:-5] for p in (out / 'lib').glob('Def_*.lean'))
    cfg2, work2, out2, run2 = _carve_cli(tmp_path, 'second', patches=str(patches),
                                         frozen={'plan': str(work / 'plan.json'), 'bundles': names, 'lib': str(pub)})
    run2('plan', str(cfg2))
    msg2 = run2('gen', str(cfg2))
    assert (out2 / 'lib' / hit[0].name).read_text() == flat
    assert 'FROZEN %s' % hit[0].name not in msg2, msg2[-600:]


# ---------------------------------------------------------------- native trees (carve_pipeline --native)

def _with_stub(carry):
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    m = 'CarveDev.Base'
    g2.infos['Theorems.Thm_X'] = g2.infos[m]
    g2.imports['Theorems.Thm_X'] = ['Init', 'Mathlib', 'Definitions.Def_Other', 'Definitions.Def_More']
    g2.imports[m] = list(g2.imports.get(m, [])) + ['Theorems.Thm_X']
    g2.stub_definitions = carry
    return g2


def test_stub_definitions_are_carried_for_a_native_tree():
    # Artin KP (2026-11-16): `C0ZA` reaches the M4aHerbrand bundles only through the `Thm_*` stubs it
    # imports and opens their namespaces; a bundle carved from it kept the `open` line and one stub,
    # and failed "unknown namespace `M4aHerbrand`" (the trial patched seven imports in by hand). With
    # `stub_definitions` a file walking a module carries the Definitions imports of that module's
    # theorem stubs, also when the module is reached through a project import; the stub itself is
    # still imported only where its theorem is used.
    g2 = _with_stub(True)
    out = g2.ext_imports(['CarveDev.Base'])
    assert 'Definitions.Def_Other' in out and 'Definitions.Def_More' in out
    assert 'Theorems.Thm_X' not in out and 'Mathlib' not in out
    assert 'Definitions.Def_Other' in g2.ext_imports(['CarveDev.Mid'])     # Mid imports Base
    hdr = C.header(g2, {'CarveDev.Mid'}, ['B0'], ['CD.x'])
    assert hdr.index('import Definitions.Def_Other') < hdr.index('import Definitions.Def_B0') \
        < hdr.index('import Theorems.Thm_CD_x')
    # off unless asked for (an OpenAI port: CrouzeixHilbert, the test above)
    assert 'Definitions.Def_Other' not in _with_stub(False).ext_imports(['CarveDev.Base'])


def test_cli_sets_stub_definitions_from_the_config(tmp_path):
    CLI = _cli()
    cfg = {'work': FIX, 'src': FIX}
    assert CLI.load_graph(cfg).stub_definitions is False
    assert CLI.load_graph(dict(cfg, carry_stub_definitions=True)).stub_definitions is True


def test_cli_extra_deps_adds_the_instance_no_record_shows(tmp_path):
    # q895: `gaugeLike (z.fuel v).toQGauge …` synthesized a `Light` instance by `marks_light`, but unification
    # had filled the argument with `Input.instLightGMarks`, which the term and LeanInfo's record keep: the
    # bundle neither held nor imported marks_light, "failed to synthesize instance of type class"
    CLI = _cli()
    cfg = {'work': FIX, 'src': FIX}
    plain = CLI.load_graph(cfg)
    k = plain.nodes['CD.IC.one_b']
    need = next(n for n in sorted(plain.nodes) if n not in k.deps and n != 'CD.IC.one_b'
                and plain.nodes[n].module != k.module and plain.sees(k.module, plain.nodes[n].module))
    g2 = CLI.load_graph(dict(cfg, extra_deps={'CD.IC.one_b': [need]}))
    nd = g2.nodes['CD.IC.one_b']
    assert nd.deps == k.deps | {need} and need in nd.ideps
    assert need in g2.infos[nd.module].commands[nd.cmd].insts          # so its file does not hide it
    # an instance reaches the statement's own file only if the statement asked for its class
    inst = next(n for n in sorted(plain.nodes) if n.startswith(IC_B) and n.endswith('zeroR'))
    cls = plain.instance_class(inst)[0]
    for keys, stated in (([cls + ' Nat'], True), (['Other Nat'], False), (None, True)):
        g3 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
        nd = g3.nodes['CD.IC.one_b']
        c = g3.infos[nd.module].commands[nd.cmd]
        nd.sig, nd.deps, c.sig_used_keys, c.sig_insts = nd.sig - {inst}, nd.deps - {inst}, keys, []
        CLI.add_extra_deps(g3, {'CD.IC.one_b': [inst]})
        assert inst in nd.deps and (inst in nd.sig) == stated and (inst in c.sig_insts) == stated
    with pytest.raises(C.CarveError, match='unknown declaration CD.nope'):
        CLI.load_graph(dict(cfg, extra_deps={'CD.IC.one_b': ['CD.nope']}))
    with pytest.raises(C.CarveError, match='not in force'):
        CLI.load_graph(dict(cfg, extra_deps={need: ['CD.IC.one_b']}))


def test_cli_lent_deps_leaves_out_a_declaration_used_only_by_its_lifted_proof(tmp_path):
    # q685: eoArgsD's term named one `eoPz1._proof_N` and nothing else of eoPz1, 125 CPU s planned for it
    CLI = _cli()
    cfg = {'work': FIX, 'src': FIX}
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    named = lambda nd: nd.sdeps | nd.ndeps | nd.ideps
    n, x = next((n, x) for n in sorted(g.nodes) for x in sorted(g.nodes[n].sdeps & g.nodes[n].term) if x != n)
    other = next(k for k in sorted(g.nodes) if k not in g.nodes[n].deps and k != n)
    with pytest.raises(C.CarveError, match='names .* itself'):
        CLI.load_graph(dict(cfg, lent_deps={n: [x]}))
    with pytest.raises(C.CarveError, match='does not need'):
        CLI.load_graph(dict(cfg, lent_deps={n: [other]}))
    with pytest.raises(C.CarveError, match='unknown declaration CD.nope'):
        CLI.load_graph(dict(cfg, lent_deps={n: ['CD.nope']}))
    nd = g.nodes[n]
    before = set(nd.deps)
    nd.sdeps, nd.ndeps, nd.ideps, nd.sig = nd.sdeps - {x}, nd.ndeps - {x}, nd.ideps - {x}, nd.sig | {x}
    assert x in g.closure([n]) and x not in named(nd)
    CLI.remove_lent_deps(g, {n: [x]})
    assert nd.deps == before - {x} and x not in nd.term | nd.tdeps | nd.sig


def _written(d):
    return {os.path.relpath(os.path.join(r, f), d): open(os.path.join(r, f), encoding='utf-8').read()
            for r, _, fs in os.walk(d) for f in fs}


def test_cli_generate_in_several_processes_writes_the_same_files(g, plan, tmp_path, monkeypatch):
    # q895: 12,500 files took 2.5 hours in one process, and every repair of the plan paid them again
    CLI = _cli()
    a, b = str(tmp_path / 'a'), str(tmp_path / 'b')
    pat = [{'literal_old': 'theorem', 'literal_new': 'theorem'}, {'literal_old': 'NO SUCH TEXT', 'literal_new': 'x'}]
    kinds = ('bundles', 'stubs', 'pieces')
    one = C.generate(g, plan, a, kinds, None, (), True, pat)
    many = CLI.generate(g, plan, b, kinds, None, (), True, pat, workers=3)
    assert _written(a) == _written(b) and len(_written(a)) > 3
    rel = lambda r, d: {k: sorted(map(str, ((x.replace(d, '') if isinstance(x, str) else x) for x in r[k]))) for k in r
                        if k != 'sizes'}
    assert rel(one, a) == rel(many, b) and many['patches_unused'] == ['NO SUCH TEXT']
    assert {f.replace(a, ''): n for f, n in one['sizes'].items()} == {f.replace(b, ''): n for f, n in many['sizes'].items()}
    # an error in a worker is the parent's
    bad = [{'literal_old': 'theorem', 'literal_new': 'sorry theorem'}]
    with pytest.raises(C.CarveError):
        CLI.generate(g, plan, b, kinds, None, (), True, bad, workers=3)
    # few files stay in this process; memory bounds the workers
    monkeypatch.setattr(C, 'mem_available', lambda: 9 << 30)
    monkeypatch.setattr(os, 'cpu_count', lambda: 32)
    assert CLI.gen_workers(10) == 1 and CLI.gen_workers(5000) == 2


def test_cli_generate_in_several_processes_sees_what_an_earlier_bundle_lost(g, tmp_path):
    # each worker writes its bundles without the others' texts, so a bundle above one whose repair cut a local
    # instance is written again: IC1 must emit zeroR itself, not activate a constant IC0 no longer declares
    CLI = _cli()
    P = _ic_plan(IC_DEFS | {IC_B + 'zeroR'}, {IC_B + 'oneR'})
    P['bundles'] += [dict(P['bundles'][0], name='X%d' % i, nodes=[], imports=[]) for i in range(20)]   # IC0 and IC1 apart
    P['bundles'].append(P['bundles'].pop(1))
    a, b = str(tmp_path / 'a'), str(tmp_path / 'b')
    C.generate(g, P, a, ('bundles',))
    cut = re.search(r'^local instance zeroR_p1 .*$', open(a + '/lib/Def_IC0.lean').read(), re.M).group(0)
    rep = {'Def_IC0.lean': [cut]}
    C.generate(g, P, a, ('bundles',), repairs=rep)
    CLI.generate(g, P, b, ('bundles',), None, repairs=rep, workers=3)
    assert _written(a) == _written(b)
    assert re.search(r'local instance zeroR_r\w+', open(b + '/lib/Def_IC1.lean').read())


def test_cli_generate_writes_the_bundles_above_a_loss_in_several_processes_and_once_if_it_is_known(g, tmp_path, monkeypatch):
    # q904 2026-12-27: 1,285 bundles took 75 minutes in four processes, and the second writing, in one, was to take 5 hours
    CLI = _cli()
    P = _ic_plan(IC_DEFS | {IC_B + 'zeroR'}, {IC_B + 'oneR'})
    P['bundles'] += [dict(P['bundles'][0], name='X%d' % i, nodes=[], imports=['IC1']) for i in range(20)]
    a, b, log = str(tmp_path / 'a'), str(tmp_path / 'b'), tmp_path / 'calls'
    C.generate(g, P, a, ('bundles',))
    rep = {'Def_IC0.lean': [re.search(r'^local instance zeroR_p1 .*$', open(a + '/lib/Def_IC0.lean').read(), re.M).group(0)]}
    C.generate(g, P, a, ('bundles',), repairs=rep)
    real = C.generate

    def spy(g, plan, out, what, names, *args, **kw):
        with open(log, 'a') as f:
            f.write('%d %d\n' % (os.getpid(), len(names)))
        return real(g, plan, out, what, names, *args, **kw)
    monkeypatch.setattr(C, 'generate', spy)

    def written(**kw):
        log.write_text('')
        r = CLI.generate(g, P, b, ('bundles',), None, repairs=rep, workers=3, **kw)
        assert _written(a) == _written(b) and len(r['files']) == len(set(r['files'])) == len(P['bundles'])
        calls = [x.split() for x in log.read_text().splitlines()]
        assert str(os.getpid()) not in {p for p, _ in calls}
        return sum(int(n) for _, n in calls)
    first = written()
    assert first > len(P['bundles'])
    # the loss is read off the files of the last run, or off the published text: nothing is written twice
    assert written() == len(P['bundles'])
    text = open(a + '/lib/Def_IC0.lean').read()
    shutil.rmtree(b)
    assert written(frozen_text={'IC0': text}) == len(P['bundles'])


def test_cli_generate_of_many_files_makes_the_graphs_indexes_before_the_workers_start(g, plan, tmp_path, monkeypatch):
    # q904 2026-12-27: every worker made them again, 8 GB each beside a graph of 31
    CLI = _cli()
    a, b, log = str(tmp_path / 'a'), str(tmp_path / 'b'), tmp_path / 'calls'
    kinds = ('bundles', 'stubs', 'pieces')
    one = C.generate(g, plan, a, kinds)
    real = C.generate

    def spy(g, plan, out, what, names, *args, **kw):
        with open(log, 'a') as f:
            f.write('%s %s\n' % (os.getpid(), what[0]))
        g.fallbacks.append('x')
        return real(g, plan, out, what, names, *args, **kw)
    monkeypatch.setattr(C, 'generate', spy)
    monkeypatch.setattr(CLI, 'GEN_PARALLEL', 1)
    before = len(g.fallbacks)
    r = CLI.generate(g, plan, b, kinds, None, workers=2)
    calls = [x.split() for x in log.read_text().splitlines()]
    assert calls[0] == [str(os.getpid()), 'bundles'] and [w for p, w in calls if p == str(os.getpid())] == ['bundles', 'stubs']
    assert _written(a) == _written(b) and len(r['files']) == len(one['files'])
    assert len(g.fallbacks) - before == len(calls) - 2           # the workers' reports, not the first writing's
    del g.fallbacks[before:]


def test_cli_generate_survives_a_killed_worker_and_takes_up_an_interrupted_run(g, plan, tmp_path, monkeypatch, capsys):
    # q904 2026-12-27: six workers held 110 GB, the system killed one an hour in, and nothing of the hour was kept
    CLI = _cli()
    a, b, log = str(tmp_path / 'a'), str(tmp_path / 'b'), tmp_path / 'calls'
    kinds = ('bundles', 'stubs', 'pieces')
    one = C.generate(g, plan, a, kinds)
    real, mode = C.generate, {}
    monkeypatch.setattr(C, 'mem_available', lambda: 0)           # one worker at a time, whatever the memory

    def flaky(g, plan, out, what, names, *args, **kw):
        before = log.read_text().splitlines()
        with open(log, 'a') as f:
            f.write(' '.join([what[0]] + sorted(names)) + '\n')
        if len(before) in mode['kill']:
            os.kill(os.getpid(), 9)
        # one block of these files is written, and the next stops the run
        if what[0] == mode['stop'] and any(x.startswith(what[0]) for x in before):
            raise C.CarveError('stopped')
        return real(g, plan, out, what, names, *args, **kw)
    monkeypatch.setattr(C, 'generate', flaky)

    def run(stop=None, kill=(), key='k'):
        mode.update(stop=stop, kill=kill)
        log.write_text('')
        r = CLI.generate(g, plan, b, kinds, None, workers=2, key=key)
        assert _written(a) == _written(b)
        assert {f.replace(b, ''): n for f, n in r['sizes'].items()} == {f.replace(a, ''): n for f, n in one['sizes'].items()}
        return [x.split() for x in log.read_text().splitlines()]
    run(kill=(1,))
    assert 'a worker died (exit code -9); its files are written again, with 1 workers' in capsys.readouterr().out
    monkeypatch.setattr(CLI, 'GEN_KILLED', 2)
    with pytest.raises(C.CarveError, match='out of memory'):
        run(kill=range(100))
    shutil.rmtree(b)
    # stopped in the bundles, then in the pieces: what was written is not written again
    everything = [x['name'] for x in plan['bundles']] + list(plan['nodes'])
    for stop in ('bundles', 'stubs'):
        with pytest.raises(C.CarveError, match='stopped'):
            run(stop=stop)
    rest = [x for r in run() for x in r[1:]]
    assert 0 < len(rest) < len(plan['nodes']) and set(rest) < set(plan['nodes'])
    whole = [x for r in run() for x in r[1:]]                    # a finished run leaves nothing to take up
    assert sorted(whole) == sorted(everything)
    # other inputs, or a file changed since: written again
    for key, change in (('other', False), ('k', True)):
        with pytest.raises(C.CarveError, match='stopped'):
            run(stop='stubs')
        if change:
            open(b + '/lib/Def_%s.lean' % plan['bundles'][0]['name'], 'w').write('x')
        again = [x for r in run(key=key) for x in r[1:]]
        assert plan['bundles'][0]['name'] in again


def _proves_plan(g, node='CD.main', name='Pub.main_theorem', **kw):
    P = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005,
                    bundle_size=10**6, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='CDB', external=[node], **kw)
    P['proves'] = {node: name}
    return P


def test_proves_names_the_piece_by_the_published_statement(g, tmp_path):
    # a native development's theorem (CD.main) proves a statement published under another name: no
    # stub for it, the piece is Sol_<published slug>.lean, and the node keeps its own name (it cannot
    # clash with the verifier's copy of the target)
    P = _proves_plan(g)
    assert C.statement_name(P, 'CD.main') == 'Pub.main_theorem'
    assert C.statement_name(P, 'CD.top_aux') == 'CD.top_aux'
    assert C.piece_target(P, 'CD.main') == 'CD.main' and C.piece_target(P, 'CD.top_aux') == 'CD.top_aux_oai'
    piece = C.gen_piece(g, P, 'CD.main')
    assert piece.rstrip().endswith('theorem solution : type_of% @CD.main := @CD.main')
    assert 'main_oai' not in piece and 'main_theorem_oai' not in piece
    r = C.generate(g, P, str(tmp_path))
    names = {os.path.basename(f) for f in r['files']}
    assert 'Sol_Pub_main_theorem.lean' in names
    assert 'Thm_Pub_main_theorem.lean' not in names and 'Thm_CD_main.lean' not in names
    assert 'Sol_CD_main.lean' not in names
    order = C.publish_order(P, P['external'])
    assert 'statement:CD.main' not in order['deps'] and 'piece:CD.main' in order['deps']
    assert C.proves_problems(g, P) == []


STUB = '''import Mathlib
import Definitions.Def_A

namespace Pub

open Foo Bar

open Classical in
theorem target (n : ℕ) (hn : 0 < n)
    (F : Type*) [Field F] (ι : F →+* ℂ) :
  ∃ N₀ : ℕ, ∀ x : F, (fun y : F => (y, [n])) x = (x, [n])
  := by
  sorry

end Pub
'''
PIECE = '''import Mathlib
import Definitions.Def_B
import Theorems.Thm_Pub_target
import Theorems.Thm_Other

section
namespace Loc
open Pub
/-- proves `target` -/
theorem pre (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] (ι : F →+* ℂ) (h : n = n) :
    type_of% (target n hn F ι) := sorry
theorem goal (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] (ι : F →+* ℂ) :
    type_of% (Pub.target
      n hn F ι) := pre n hn F ι rfl
end Loc
end

theorem solution : type_of% @Loc.goal := @Loc.goal
'''


def test_target_statement_block_turns_the_stub_into_a_definition():
    imports, block = C.target_statement_block(STUB, 'Pub.target')
    assert imports == ['Mathlib', 'Definitions.Def_A']
    assert 'import' not in block and 'sorry' not in block and 'theorem' not in block
    assert ('open Classical in\nabbrev target_Statement (n : ℕ) (hn : 0 < n)\n'
            '    (F : Type*) [Field F] (ι : F →+* ℂ) : Prop :=\n'
            '  ∃ N₀ : ℕ, ∀ x : F, (fun y : F => (y, [n])) x = (x, [n])\n') in block
    assert block.startswith('namespace Pub\n\nopen Foo Bar\n') and block.rstrip().endswith('end Pub')
    with pytest.raises(C.CarveError):
        C.target_statement_block(STUB, 'Pub.other')
    with pytest.raises(C.CarveError):                # a proved statement module is no stub
        C.target_statement_block(STUB.replace('by\n  sorry', 'by\n  trivial'), 'Pub.target')


def test_a_piece_never_imports_the_statement_it_proves():
    # PACKAGING.md 3.2 and risk 10 (Artin KP): `GR.goal` is stated `type_of% (target …)`, so its piece
    # imported the published statement it proves; the verifier compiles a solution without its target
    # in scope. The import goes, the statement comes in as a reducible definition with the bundle
    # imports it needs, and each `type_of% (target args)` reads it.
    out = C.inline_target_statement(PIECE, 'Pub.target', STUB)
    heads = [l for l in out.split('\n') if l.startswith('import ')]
    assert heads == ['import Mathlib', 'import Definitions.Def_B', 'import Theorems.Thm_Other',
                     'import Definitions.Def_A']
    assert 'type_of% (target' not in out and 'type_of% (Pub.target' not in out
    assert '    (target_Statement n hn F ι) := sorry' in out
    assert '    (Pub.target_Statement\n      n hn F ι) := pre n hn F ι rfl' in out
    assert out.index('abbrev target_Statement') < out.index('theorem pre')
    assert out.index('import Definitions.Def_A') < out.index('namespace Pub')
    assert out.rstrip().endswith('theorem solution : type_of% @Loc.goal := @Loc.goal')
    # a piece that does not import the target is left alone
    plain = PIECE.replace('import Theorems.Thm_Pub_target\n', '')
    assert C.inline_target_statement(plain, 'Pub.target', STUB) == plain


def test_a_piece_calling_its_own_target_is_refused():
    bad = PIECE.replace('pre n hn F ι rfl', 'target n hn F ι')
    with pytest.raises(C.CarveError, match='other than as `type_of%'):
        C.inline_target_statement(bad, 'Pub.target', STUB)
    with pytest.raises(C.CarveError, match='already names'):
        C.inline_target_statement(PIECE + '\ndef target_Statement := 1\n', 'Pub.target', STUB)


def test_gen_piece_inlines_the_published_target(g):
    # CD.Aux.aux_eq stands in for the published statement the development names (an external theorem,
    # as in test_external_theorems_are_imported_not_carved); CD.top_aux, which calls it, for the theorem
    # that proves it. A real use of the target is refused; without the stub text gen says what it lacks.
    ext = {'CD.Aux.aux_eq': 'Theorems.Thm_CD_Aux_aux_eq'}
    P = _proves_plan(g, 'CD.top_aux', 'CD.Aux.aux_eq', external_defs=ext)
    with pytest.raises(C.CarveError, match='no published'):
        C.gen_piece(g, P, 'CD.top_aux')
    stub = 'namespace CD.Aux\ntheorem aux_eq : auxOnly = 1 := by\n  sorry\nend CD.Aux\n'
    with pytest.raises(C.CarveError, match='other than as `type_of%'):
        C.gen_piece(g, P, 'CD.top_aux', target_stub=stub)


def test_proves_problems_keep_the_target_inside_its_piece(g):
    ext = {'CD.Aux.aux_eq': 'Theorems.Thm_CD_Aux_aux_eq'}
    P = _proves_plan(g, 'CD.top_aux', 'CD.Aux.aux_eq', external_defs=ext)
    users = C.target_users(g, 'CD.Aux.aux_eq')
    assert 'CD.top_aux' in users and 'CD.Aux.aux_eq' not in users
    others = sorted(n for n, p in P['pieces'].items()
                    if n != 'CD.top_aux' and any('CD.Aux.aux_eq' in g.nodes[k].deps for k in p['keep']))
    probs = C.proves_problems(g, P)
    assert len([p for p in probs if 'the piece of' in p]) == len(others)
    # a node that is no external target, or mapped to its own name
    P2 = dict(P, external=[], proves={'CD.top_aux': 'CD.Aux.aux_eq'})
    assert any('must be a target listed in `external`' in p for p in C.proves_problems(g, P2))
    P3 = dict(P, proves={'CD.top_aux': 'CD.top_aux'})
    assert any('published name itself' in p for p in C.proves_problems(g, P3))


def test_signature_view_is_the_definitions_a_statement_is_written_with(g):
    # PACKAGING.md section 4 (Artin KP): the bundles a statement imports are megabytes of proofs, so a
    # blind reader gets the definitions of its signature closure alone: those its `sig` names and what
    # they are built from (`deps` of definitions), no theorem, in import order with their context.
    text, defs, thms = C.signature_view(g, 'CD.uses_sized')
    assert defs == ['CD.Space', 'CD.Space.size', 'CD.sizedZero']
    assert thms == ['CD.Space.size_eq']                       # a proof inside sizedZero uses it
    assert text.startswith('import CarveDev.Base\nimport CarveDev.Mid\n\n')
    assert text.index('structure Space where') < text.index('def Space.size') < text.index('def sizedZero')
    assert 'namespace CD' in text
    assert not re.search(r'^\s*(theorem|lemma)\s', C.strip(text), re.M)
    assert 'uses_sized' not in text
    # published definitions are someone else's: neither listed nor walked
    _, defs2, _ = C.signature_view(g, 'CD.uses_sized', external={'CD.Space': 'Definitions.Def_X'})
    assert 'CD.Space' not in defs2 and 'CD.sizedZero' in defs2
    assert C.signature_view(g, 'CD.double_eq')[1] == ['CD.double']


def test_an_open_of_a_dead_own_namespace_is_known_to_the_carver():
    # GRHLean (2026-11-27): `open _root_.GRHLean.Filter`, a namespace only an unreached alias made, was
    # read as a library namespace and kept in bundle GRHLean005 ("unknown namespace")
    from types import SimpleNamespace as NS
    g = NS(proj_ns={'GRHLean', 'GRHLean.Data'}, own_namespaces=['GRHLean'])
    assert C.own_dead_ns(g, 'GRHLean.Filter')
    assert not C.own_dead_ns(g, 'GRHLean.Data')          # a live project namespace: the usual rules
    assert not C.own_dead_ns(g, 'Filter')                # the library's
    assert not C.own_dead_ns(NS(proj_ns=set()), 'GRHLean.Filter')   # no own roots configured


def test_an_open_of_a_namespace_the_library_also_owns_is_kept():
    # q848 (2026-12-17): `open scoped Matrix Matrix.Norms.Operator Kronecker` lost its middle token in
    # bundles lacking the project's one scoped instance in that namespace; config `library_namespaces`
    from types import SimpleNamespace as NS
    g = NS(library_namespaces={'Matrix.Norms.Operator'})
    assert C.library_ns(g, 'Matrix.Norms.Operator')
    assert not C.library_ns(g, 'Matrix')
    assert not C.library_ns(NS(), 'Matrix.Norms.Operator')


def test_a_prelude_module_is_bundled_first_and_everything_imports_it(g):
    # GRHLean (2026-11-27): Base's global `attribute [instance low] Classical.propDecidable` names no
    # declaration of the carve, so bundle GRHLean006, which needed none of Base's declarations, lost it
    # ("failed to synthesize DecidableEq n"). A prelude module's declarations, theorems included, are
    # bundled first, and every bundle, statement and piece reaches those bundles.
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.005, bundle_size=10**6,
                    cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='CDB',
                    prelude=['CarveDev.Base'])
    pre = set(p['prelude'])
    assert pre and not any(g.nodes[k].sorry for k in pre)
    pos, bimp, bidx = C._plan_index(p)
    P = {bidx[k] for k in pre}
    assert all(k in bidx for k in pre)
    for i, b in enumerate(p['bundles']):
        assert i in P or P <= C._bundle_closure(bimp, [i]) or 'CD.sorried' in b['nodes'], b['name']
    for d in list(p['stubs'].values()) + list(p['pieces'].values()):
        assert P <= C._bundle_closure(bimp, [pos[x] for x in d['bundles']])
    assert [x for x in C.check_plan(g, p) if 'sorry' not in x] == []
    C.publish_order(p)


@pytest.mark.parametrize('flag', [True, False])     # False: DeclGraph's of a `scoped instance`, read where its scope is closed
def test_a_library_coercion_instance_is_taken_as_used_where_it_is_visible(tmp_path, flag):
    # GRHLean (2026-11-27): `instance : Coe Type (Φ → Type) := ⟨fun n _ ↦ n⟩` elaborates away and wraps
    # no project function, so nothing recorded its uses and bundle GRHLean002 lacked it
    from types import SimpleNamespace as NS
    g = C.Graph.__new__(C.Graph)
    cmd = lambda: NS(insts=[], sig_insts=[], declares=None)
    g.infos = {'M': NS(commands=[cmd(), cmd(), cmd()]), 'N': NS(commands=[cmd()])}
    g.nodes = {'inst': NS(instance=flag, names=['inst'], module='M', cmd=1),
               'early': NS(instance=False, names=['early'], module='M', cmd=0),
               'late': NS(instance=False, names=['late'], module='M', cmd=2),
               'other': NS(instance=False, names=['other'], module='N', cmd=0)}
    g.infos['M'].commands[1].declares = [('inst', 'Coe', [])]
    g.consts = {'inst': {'t': ['Coe'], 'v': ['Coe.mk']}, 'early': {}, 'late': {}, 'other': {}}
    g.owner = {k: k for k in g.nodes}
    g.sees = lambda m, d: m == d or (m, d) == ('N', 'M')
    g.is_local_instance = lambda k: False
    g._add_coercion_instances()
    assert 'inst' in g.infos['M'].commands[2].insts and 'inst' in g.infos['N'].commands[0].insts
    assert 'inst' not in g.infos['M'].commands[0].insts


def test_a_deriving_command_under_variable_in_declares_its_instances():
    from types import SimpleNamespace as NS
    c = NS(decl_kind=None, short_kind='in', inner_kind='Lean.Parser.Command.deriving', names=[])
    assert C._is_decl_command(c)
    assert not C._is_decl_command(NS(decl_kind=None, short_kind='in', inner_kind='Lean.Parser.Command.open', names=[]))


# The GRHLean port opens `_root_.GRHLean.PeriodPair` near the top of a module and creates that
# namespace just before with an empty `namespace PeriodPair end PeriodPair`; its first declaration
# comes later. The carver dropped the empty block, so the `open` came before the namespace existed
# and lost the token (level-2 bundle T003, 2026-11-27: "Unknown identifier `area`").

def test_an_empty_namespace_block_is_kept_for_a_later_open():
    from p2mlib.leaninfo import Command, Pos
    p = Pos(1, 0, 0)
    def cmd(i, kind, ns, ctx, decl_kind=None, names=()):
        return Command(index=i, kind='Lean.Parser.Command.' + kind, start=p, end=p, namespace=ns,
                       opens=[], attrs=[], names=list(names), decl_kind=decl_kind,
                       context=[(o, []) for o in ctx])
    cmds = [cmd(0, 'namespace', '', [None]),
            cmd(1, 'namespace', 'A', [None, 0]),
            cmd(2, 'end', 'A.B', [None, 0, 1]),
            cmd(3, 'open', 'A', [None, 0]),
            cmd(4, 'declaration', 'A', [None, 0], 'definition', ['B.f']),
            cmd(5, 'namespace', 'A', [None, 0]),
            cmd(6, 'declaration', 'A.C', [None, 0, 5], 'definition', ['g']),
            cmd(7, 'end', 'A.C', [None, 0, 5]),
            cmd(8, 'end', 'A', [None, 0])]
    info = type('I', (), {'commands': cmds})()
    g = type('G', (), {'infos': {'M': info}, '_scoped_cmds': set()})()
    carver = C.Carver.__new__(C.Carver)
    carver.g = g
    drop = carver._drops('M', {4}, set())
    assert 1 not in drop and 2 not in drop            # the empty block stays
    assert {5, 6, 7} <= drop                           # a block whose declaration went goes whole
    assert 0 not in drop and 4 not in drop


# `unseal compactMean` copied into a bundle that does not hold compactMean: "Unknown constant"
# (GRHLean level-2 bundle T010, 2026-11-27). It goes with its targets, like an attribute.

def test_an_unseal_of_a_gone_declaration_is_dropped():
    from p2mlib.leaninfo import Command, Pos
    p = Pos(1, 0, 0)
    def cmd(i, kind, ns, ctx, decl_kind=None, names=(), idents=None):
        return Command(index=i, kind=kind, start=p, end=p, namespace=ns, opens=[], attrs=[],
                       names=list(names), decl_kind=decl_kind, context=[(o, []) for o in ctx],
                       idents=idents)
    ref = lambda n: [{'role': 'ref', 'name': n, 'start': 0, 'end': 1}]
    cmds = [cmd(0, 'Lean.Parser.Command.declaration', '', [None], 'definition', ['keep']),
            cmd(1, 'Lean.Parser.commandUnseal__', '', [None], idents=ref('gone')),
            cmd(2, 'Lean.Parser.commandUnseal__', '', [None], idents=ref('keep'))]
    info = type('I', (), {'commands': cmds})()
    g = type('G', (), {'infos': {'M': info}, '_scoped_cmds': set(),
                       'scope_opens': staticmethod(lambda *a: [])})()
    carver = C.Carver.__new__(C.Carver)
    carver.g = g
    carver._gone = lambda tok, *a, **k: tok == 'gone'
    drop = carver._drops('M', {0}, {'keep'})
    assert 1 in drop and 2 not in drop


def test_namespace_prefixes_skips_realized_equation_lemmas():
    # GRHLean 2026-11-27: `def Sat` owns `Sat.eq_1`; a carved file without any `Sat.*` declaration
    # has no namespace Sat, so `open Sat` must go ("unknown namespace `_root_.GRHLean.Sat`")
    assert C.namespace_prefixes('GRHLean.Sat.eq_1') == ['GRHLean']
    assert C.namespace_prefixes('GRHLean.Sat.eq_def') == ['GRHLean']
    assert C.namespace_prefixes('GRHLean.Sat.eq_unfold') == ['GRHLean']
    assert C.namespace_prefixes('GRHLean.Sat.of_mem') == ['GRHLean', 'GRHLean.Sat']
    assert C.namespace_prefixes('GRHLean.Sat.exists.match_1') == ['GRHLean', 'GRHLean.Sat', 'GRHLean.Sat.exists']
    assert C.namespace_prefixes('GRHLean.Sat.equiv_1') == ['GRHLean', 'GRHLean.Sat']


# `grind_pattern twoRho_lt_twoRho => …` copied into a bundle without that theorem: "Unknown
# constant" (GRHLean level-2b bundle T006, 2026-11-27). It goes with its theorem.

def test_a_grind_pattern_of_a_gone_theorem_is_dropped():
    from p2mlib.leaninfo import Command, Pos
    p = Pos(1, 0, 0)
    def cmd(i, kind, ns, ctx, decl_kind=None, names=(), idents=None):
        return Command(index=i, kind=kind, start=p, end=p, namespace=ns, opens=[], attrs=[],
                       names=list(names), decl_kind=decl_kind, context=[(o, []) for o in ctx],
                       idents=idents)
    refs = lambda *ns: [{'role': 'ref', 'name': n, 'start': 0, 'end': 1} for n in ns]
    cmds = [cmd(0, 'Lean.Parser.Command.declaration', '', [None], 'theorem', ['keep']),
            cmd(1, 'Lean.Parser.Command.grindPattern', '', [None], idents=refs('gone', 'f', 'x')),
            cmd(2, 'Lean.Parser.Command.grindPattern', '', [None], idents=refs('keep', 'f', 'x'))]
    info = type('I', (), {'commands': cmds})()
    g = type('G', (), {'infos': {'M': info}, '_scoped_cmds': set(),
                       'scope_opens': staticmethod(lambda *a: [])})()
    carver = C.Carver.__new__(C.Carver)
    carver.g = g
    carver._gone = lambda tok, *a, **k: tok in ('gone', 'x')   # a pattern variable reads as gone too
    drop = carver._drops('M', {0}, {'keep'})
    assert 1 in drop and 2 not in drop


def test_stated_declarations_leave_their_proofs_uncarved():
    # a top-down cut publishes a forced source lemma as an Open leaf: its proof (here top_aux := aux_eq)
    # must put nothing in a bundle or a piece, while its statement's needs (auxOnly) stay bundle material
    # (GRH level 3, 2026-11-27: four forced lemmas planned 380 bundles)
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    full = C.make_plan(g2, ['CD.top_aux'], cost=C.size_costs(g2), bundle_prefix='X')
    inb = lambda p: {k for b in p['bundles'] for k in b['nodes']}
    assert 'CD.Aux.aux_eq' in inb(full) | set(full['pieces']['CD.top_aux']['keep'])
    C.mark_stated(g2, ['CD.top_aux'])
    p = C.make_plan(g2, ['CD.top_aux'], cost=C.size_costs(g2), bundle_prefix='X')
    assert 'CD.Aux.aux_eq' not in inb(p) | set(p['pieces'].get('CD.top_aux', {}).get('keep', ()))
    assert 'CD.Aux.auxOnly' in inb(p)
    assert C.check_plan(g2, p) == []
    with pytest.raises(C.CarveError, match='not a theorem'):
        C.mark_stated(g2, ['CD.Aux.auxOnly'])


def test_a_stated_leaf_gets_a_statement_and_no_piece(tmp_path):
    # q552 (sunflower, 2026-12-01): the cut leaf's port proof is `sorry` (its 7,000-module proof is not
    # ported), so planning a piece for it stopped the plan ("piece …: … uses sorry"). A stated node is
    # published Open: a stub, no piece, and nothing refuses its sorry.
    g2 = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    C.mark_stated(g2, ['CD.top_aux'])
    k = g2.owner.get('CD.top_aux', 'CD.top_aux')
    g2.nodes[k].sorry = True
    p = C.make_plan(g2, ['CD.top_aux'], cost=C.size_costs(g2), bundle_prefix='X')
    assert 'CD.top_aux' in p['nodes'] and 'CD.top_aux' in p['stubs']
    assert 'CD.top_aux' not in p['pieces']
    assert p['stated'] == ['CD.top_aux']
    assert C.check_plan(g2, p) == []
    C.generate(g2, p, str(tmp_path))
    assert os.listdir(os.path.join(tmp_path, 'lib'))
    assert not os.path.exists(os.path.join(tmp_path, 'solutions')) or \
        not [f for f in os.listdir(os.path.join(tmp_path, 'solutions')) if 'top_aux' in f]


# GRHLean bottom-up (2026-11-27): Lib/Analytic/PolyaVinogradov declares a global
# `attribute [simp] Real.log_mul …` on library lemmas. No carved declaration names them, so a carved
# file whose sections come from modules importing it, holding no section of its own module, lost it,
# and simp, grind and bound steps failed in seven proofs of four carves.

def _lib_simp_graph():
    from p2mlib.leaninfo import Command, Pos
    src = ('attribute [simp] Real.log_mul ne\n'
           'attribute [-simp] Nat.add_zero\n'
           'attribute [local simp] Real.log_div\n'
           'attribute [simp, norm_cast] Real.log_pow\n'
           'attribute [simp] mine\n')
    tb = src.encode()
    cmds, at = [], 0
    for i, line in enumerate(src.splitlines(keepends=True)):
        a, b = at, at + len(line.encode()) - 1
        lend = tb.index(b']', a) + 1
        idents, resolved, j = [], [], lend
        for tok in tb[lend:b].decode().split():
            s = tb.index(tok.encode(), j)
            idents.append({'role': 'ref', 'name': tok, 'start': s, 'end': s + len(tok)})
            resolved.append([s, s + len(tok), {'ne': 'NeZero.ne', 'mine': 'P.mine'}.get(tok, tok)])
            j = s + len(tok)
        cmds.append(Command(index=i, kind='Lean.Parser.Command.attribute', start=Pos(i + 1, 0, a),
                            end=Pos(i + 1, 0, b), namespace='', opens=[], attrs=[], names=[],
                            idents=idents, resolved=resolved))
        at = b + 1
    info = type('I', (), {'commands': cmds, 'text_bytes': tb,
                          'slice': lambda self, a, b: tb[a:b].decode()})()
    other = type('I', (), {'commands': [], 'text_bytes': b''})()
    nd = lambda m, names: type('N', (), {'module': m, 'names': names})()
    g = type('G', (), {'infos': {'Lib.PV': info, 'Use': other, 'Far': other},
                       'consts': {'P.mine': {}},
                       'nodes': {'P.mine': nd('Lib.PV', ['P.mine']), 'u': nd('Use', ['u'])},
                       'sees': staticmethod(lambda m, d: m == 'Use' and d == 'Lib.PV')})()
    return g


def test_global_simp_attributes_on_library_lemmas_are_collected_with_resolved_names():
    g = _lib_simp_graph()
    # only the all-simp global command, its library targets by their resolved names; not `-simp`
    # (an erasure ends with its scope), not `local`, not one with another attribute, not ours
    assert C.library_simp_commands(g) == {'Lib.PV': [(['simp'], ['Real.log_mul', 'NeZero.ne'])]}


def test_a_module_importing_a_library_simp_attribute_gets_it_back_locally():
    g = _lib_simp_graph()
    carver = C.Carver.__new__(C.Carver)
    carver.g, carver.keep = g, {'u'}
    want = ['attribute [local simp] _root_.Real.log_mul _root_.NeZero.ne\n']
    assert carver._seen_library_simps('Use', set()) == want
    assert carver._seen_library_simps('Far', set()) == []          # never imported it
    assert carver._seen_library_simps('Lib.PV', set()) == []       # its own section keeps it
    # the declaring module's section is in an imported bundle, or in this file: already in force
    assert carver._seen_library_simps('Use', {'P.mine'}) == []
    carver.keep = {'u', 'P.mine'}
    assert carver._seen_library_simps('Use', set()) == []


def test_split_ifs_with_names_are_binders_not_references():
    # q535 FourierLLogL (2026-12-01): `split_ifs with H` under `open Law` (a project `Law.H`) was
    # pinned to `split_ifs with _root_.OAI.FourierLLogL.Law.H`, "invalid binder name"
    class Info:
        def __init__(self, text):
            self.text_bytes = text.encode('utf-8')

    def at(text, tok, occurrence=0):
        info = Info(text)
        a = -1
        for _ in range(occurrence + 1):
            a = info.text_bytes.index(tok.encode('utf-8'), a + 1)
        return info, {'start': a, 'end': a + len(tok.encode('utf-8')), 'name': tok}

    assert C._tactic_binder_name(*at('  split_ifs with H\n  · rw [H]\n', 'H'))
    assert C._tactic_binder_name(*at('  split_ifs at h ⊢ with h₁ H _ H2\n', 'H2'))
    assert C._tactic_binder_name(*at('  by_cases a <;> split_ifs with H\n', 'H'))
    assert not C._tactic_binder_name(*at('  split_ifs with H\n  · rw [H]\n', 'H', 1))
    assert not C._tactic_binder_name(*at('  split_ifs\n  exact H\n', 'H'))
    assert not C._tactic_binder_name(*at('  split_ifs with a <;> exact H\n', 'H'))


def test_a_modules_commands_are_scanned_once_not_per_kept_declaration(monkeypatch):
    # 2026-12-23: gen took 6.5 h on q855: for each kept declaration it asked every dropped command of the module
    # whether it was a `local instance`, and for each identifier it decoded its line up to there (900 KB terms)
    class Info:
        text_bytes = b'x' * 3000 + b' split_ifs with H y'
        commands = [type('C', (), {'index': i})() for i in range(50)]

    asked = []
    monkeypatch.setattr(C, '_local_instance', lambda info, c: (asked.append(c.index) or c.index % 7 == 3, None))
    info = Info()
    assert C._local_instances(info) == C._local_instances(info) == [3, 10, 17, 24, 31, 38, 45] and len(asked) == 50
    assert C._split_ifs_at(info) is C._split_ifs_at(info) and C._split_ifs_at(info) == [3001]
    info.text_bytes = b'other text'                      # a changed module is read again
    assert C._split_ifs_at(info) == [] and len(C._local_instances(info)) == 7 and len(asked) == 100
    at = {'start': 100, 'end': 101, 'name': 'x'}
    assert not C._tactic_binder_name(Info(), at)


# Batteries' `open private x from Solutions.F.M` copied into a carved file names a port module
# ("unknown module Solutions.OAIQ684.…", q684 2026-12-03). A carved file holds the declaration
# itself (deprivatized), so the command goes.

def test_an_open_private_command_is_dropped():
    from p2mlib.leaninfo import Command, Pos
    p = Pos(1, 0, 0)
    def cmd(i, kind, decl_kind=None, names=()):
        return Command(index=i, kind=kind, start=p, end=p, namespace='', opens=[], attrs=[],
                       names=list(names), decl_kind=decl_kind, context=[(None, [])], idents=[])
    cmds = [cmd(0, 'Lean.Parser.Command.declaration', 'definition', ['keep']),
            cmd(1, 'Batteries.Tactic.openPrivate')]
    info = type('I', (), {'commands': cmds})()
    g = type('G', (), {'infos': {'M': info}, '_scoped_cmds': set(),
                       'scope_opens': staticmethod(lambda *a: [])})()
    carver = C.Carver.__new__(C.Carver)
    carver.g = g
    drop = carver._drops('M', {0}, {'keep'})
    assert 1 in drop and 0 not in drop


def test_scope_opens_reads_a_token_through_the_namespaces_already_open():
    # q684: `open VPVNP CompressorRecords` then `open ShrinkBlockInputs` in a bundle without
    # CompressorRecords.ShrinkBlockInputs. The two later tokens read through earlier opens; missed,
    # the dead one passed for a Mathlib namespace and stayed ("unknown namespace `ShrinkBlockInputs`")
    from types import SimpleNamespace as NS
    g = C.Graph.__new__(C.Graph)
    g.ns_existed = lambda x, m, before=None: x in ('A.V', 'A.V.CR', 'A.V.CR.SB')
    op = lambda *toks: NS(short_kind='open', namespace='A.W', idents=[{'role': 'open', 'name': t} for t in toks])
    info = NS(commands=[op('V', 'CR'), op('SB')])
    c = NS(context=[(None, [0, 1])], heads=[], idents=[], namespace='A.W')
    assert g.scope_opens(info, c, 'M') == ['A.V', 'A.V.CR', 'A.V.CR.SB']


def test_a_dropped_open_private_leaves_aliases_for_the_short_names_it_gave():
    # q684: `open private prefixWitnesses from …MonomialHistory` in another namespace; the command
    # was dropped and the bundle failed "Unknown identifier `prefixWitnesses`"
    from types import SimpleNamespace as NS
    M = 'Solutions.F.History'
    carver = C.Carver.__new__(C.Carver)
    carver.g = NS(consts={'_private.%s.0.A.B.prefixW' % M: {}, '_private.%s.0.A.C.Phase.emit' % M: {},
                          '_private.%s.0.A.B.gone' % M: {}, '_private.Solutions.F.Other.0.A.D.prefixW': {}})
    out = carver._private_aliases('open private prefixW Phase.emit gone from\n  %s' % M,
                                  {'A.B.prefixW', 'A.C.Phase.emit', 'A.D.prefixW'})
    assert out == 'open _root_.A.B (prefixW)\nopen _root_.A.C (Phase.emit)'
    assert carver._private_aliases('open private gone from %s' % M, set()) == ''


def _open_list_fixture(text, names):
    """A fake graph and command for the `open NS (…)` / `hiding` / `renaming` list edits: every name
    in `names` is a public declaration `NS.<name>` the file still has."""
    from types import SimpleNamespace as NS
    idents, pos = [], 0
    o = text.index(b'NS')
    idents.append({'role': 'open', 'name': 'NS', 'start': o, 'end': o + 2})
    pos = o + 2
    for n in names:
        a = text.index(n.encode(), pos)
        idents.append({'role': 'hiding', 'name': n, 'start': a, 'end': a + len(n)})
        pos = a + len(n)
    g = NS(open_targets=lambda tok, ns, m, opened=(): ['NS'], scope_opens=lambda info, c, m: [],
           pub={'NS.' + n: ['NS.' + n] for n in names})
    cv = C.Carver.__new__(C.Carver)
    cv.g = g
    info = NS(text_bytes=text)
    c = NS(idents=idents, namespace='', heads=[], private=None, doc=None, value_start=None,
           end=NS(byte=len(text)))
    return cv, info, c


def _apply_edits(text, edits):
    for a, b, s in sorted(edits, reverse=True):
        text = text[:a] + s.encode() + text[b:]
    return text.decode()


def test_open_lists_take_the_rename_of_a_promoted_name():
    # q837 carve-l (2026-12-15): `Q812CF4.sSt` was promoted to the statement `sSt_q837l`; the carver
    # renamed its uses but left `open Q812CF4 (Ag sLd sSt)` as it was: "Unknown constant
    # `Q812CF4.sSt`" in 16 pieces. The open list (and `hiding`, and a `renaming` source) must name the
    # declaration by its new name.
    have = {'NS.a', 'NS.b', 'NS.sSt'}
    rename = {'NS.sSt': 'sSt_q837l'}
    text = b'open NS (a sSt b)\n'
    cv, info, c = _open_list_fixture(text, ['a', 'sSt', 'b'])
    assert _apply_edits(text, cv._hiding_edits(info, c, 'M', have, rename)) == 'open NS (a sSt_q837l b)\n'
    text = b'open NS hiding sSt a\n'
    cv, info, c = _open_list_fixture(text, ['sSt', 'a'])
    assert _apply_edits(text, cv._hiding_edits(info, c, 'M', have, rename)) == 'open NS hiding sSt_q837l a\n'
    # `renaming x → y`: only the source names the declaration
    text = b'open NS renaming sSt \xe2\x86\x92 sSt, a -> b\n'
    cv, info, c = _open_list_fixture(text, ['sSt', 'sSt', 'a', 'b'])
    assert _apply_edits(text, cv._hiding_edits(info, c, 'M', have, rename)) == \
        'open NS renaming sSt_q837l → sSt, a -> b\n'


def test_a_renaming_open_keeps_its_aliases_when_the_declaration_is_renamed():
    # q897 (2026-12-25): generated text under `open NS renaming A.x → xₒ in`. The promoted `NS.A.x` lost its
    # prefix in the open list (`x_q → xₒ`), and its uses, written by the alias, became `x_q`, which nothing opens.
    from types import SimpleNamespace as S
    text = 'open NS renaming A.x → xₒ in\ntheorem t : xₒ = NS.A.x := rfl\n'.encode()
    cv, info, c = _open_list_fixture(text, ['A.x'])
    rename, have = {'NS.A.x': 'x_q'}, {'NS.A.x'}
    al = text.index('xₒ in'.encode())
    c.idents.append({'role': 'hiding', 'name': 'xₒ', 'start': al, 'end': al + len('xₒ'.encode())})
    c.heads = [{'kind': 'Lean.Parser.Command.open', 'start': 0, 'end': text.index(b'in\n') + 2}]
    u, w = text.index('xₒ ='.encode()), text.index(b'NS.A.x :=')
    c.idents += [{'role': 'ref', 'name': 'xₒ', 'start': u, 'end': u + len('xₒ'.encode())},
                 {'role': 'ref', 'name': 'NS.A.x', 'start': w, 'end': w + 6}]
    cv.g.reading = lambda info, c, i: S(entries=[(i['start'], i['end'], 'NS.A.x')], binder=True)
    cv._rename_text = lambda *a: []
    cv._open = lambda *args: []
    cv._pin_edits = lambda *args: []
    edits = cv._decl_edits(info, c, 'M', have, set(), [], set(), False, False, rename)
    edits += [] if any(e[0] >= u for e in edits) else cv._rename_edits(info, c, 'M', [], rename)
    assert _apply_edits(text, edits) == 'open NS renaming A.x_q → xₒ in\ntheorem t : xₒ = NS.A.x_q := rfl\n'


def test_open_in_head_lists_take_the_rename_of_a_promoted_name():
    # the same for an `open NS (…) in` head of a kept declaration
    have = {'NS.a', 'NS.sSt'}
    rename = {'NS.sSt': 'sSt_q837l'}
    text = b'open NS (a sSt) in\ntheorem t : True := trivial\n'
    cv, info, c = _open_list_fixture(text, ['a', 'sSt'])
    c.heads = [{'kind': 'Lean.Parser.Command.open', 'start': 0, 'end': text.index(b'in\n') + 2}]
    cv._open = lambda *args: []
    cv._rename_edits = lambda *args: []
    cv._pin_edits = lambda *args: []
    edits = cv._decl_edits(info, c, 'M', have, set(), [], set(), False, False, rename)
    assert _apply_edits(text, edits) == 'open NS (a sSt_q837l) in\ntheorem t : True := trivial\n'


# ---------------------------------------------------------------- context misses of the family 382-383 carves (2026-12)

def test_open_hiding_resolves_through_the_namespaces_already_open():
    # q845: `open A.B` … `open Gauge hiding height` with A.B.Gauge.height not carved kept `height`
    text = b'open NS hiding height\n'
    cv, info, c = _open_list_fixture(text, ['height'])
    cv.g.scope_opens = lambda info, c, m: ['A.B']
    cv.g.open_targets = lambda tok, ns, m, opened=(): [o + '.' + tok for o in opened]
    cv.g.pub = {'A.B.NS.height': ['A.B.NS.height']}
    assert _apply_edits(text, cv._hiding_edits(info, c, 'M', set())).strip() == 'open NS hiding'


def test_an_anonymous_instance_behind_an_in_head_is_named():
    # q848, q857: `attribute [local simp] x in instance : C` stayed anonymous in the carved file
    from types import SimpleNamespace as N
    head, inst = b'attribute [local simp] x in\n', b'noncomputable instance'
    b = head + inst + b' : C := y'
    c = N(start=N(byte=0), end=N(byte=len(b)), heads=[{'kind': 'attribute', 'start': 0, 'end': len(head) - 1}])
    assert C._anonymous_instance(N(text_bytes=b), c) == len(head + inst)


def test_scoped_attribute_commands_are_told_from_local_ones():
    assert C._scoped_attribute('attribute [scoped instance low] HahnSeries.powerSeriesAlgebra\n')
    assert not C._scoped_attribute('attribute [local instance] X\n')
    assert not C._scoped_attribute('attribute [local instance] X in\nlemma y : True := trivial')


def test_an_omit_head_loses_the_whole_binder_of_a_dropped_variable():
    # q857: `omit [CommRing R] [IsOpenImmersion i] in` with `i` gone became `[IsOpenImmersion ]`
    from types import SimpleNamespace as N
    head = b'omit [CommRing R] [IsOpenImmersion i] in'
    t = head + b'\nlemma x : True := trivial'
    ids = [{'role': 'ref', 'name': n.decode(), 'start': head.index(n), 'end': head.index(n) + len(n)}
           for n in (b'CommRing', b'R', b'IsOpenImmersion', b'i]')]
    ids[-1].update(name='i', end=ids[-1]['start'] + 1)
    cv = C.Carver.__new__(C.Carver)
    cv.g = N()
    cv._gone = lambda *a, **k: False
    cv._rename_edits = cv._pin_edits = lambda *a, **k: []
    c = N(heads=[{'kind': 'Lean.Parser.Command.omit', 'start': 0, 'end': len(head)}], idents=ids, namespace='',
          private=None, doc=None, value_start=None, end=N(byte=len(t)))
    try:
        edits = cv._decl_edits(N(text_bytes=t), c, 'M', set(), set(), [], {'i'}, False, False, {})
    except AttributeError as e:
        pytest.fail(str(e))
    assert _apply_edits(t, edits).startswith('omit [CommRing R] in')


def test_an_omit_head_goes_with_the_variable_its_dotted_class_is_on():
    # q901: `omit [A.BoxCompact] in` stayed on a lifted helper proof whose file has no variable `A`
    from types import SimpleNamespace as N
    head = b'omit [A.BoxCompact] in'
    t = head + b'\nlemma x : True := trivial'
    ids = [{'role': 'ref', 'name': 'A.BoxCompact', 'start': 6, 'end': 18}]
    cv = C.Carver.__new__(C.Carver)
    cv.g = N()
    cv._gone = lambda *a, **k: False
    cv._rename_edits = cv._pin_edits = lambda *a, **k: []
    c = N(heads=[{'kind': 'Lean.Parser.Command.omit', 'start': 0, 'end': len(head)}], idents=ids, namespace='',
          private=None, doc=None, value_start=None, end=N(byte=len(t)))
    edits = cv._decl_edits(N(text_bytes=t), c, 'M', set(), set(), [], {'A'}, False, False, {})
    assert _apply_edits(t, edits).strip() == 'lemma x : True := trivial'


def test_a_scoped_attribute_on_a_library_constant_stays_with_its_namespace(g):
    keep = {'CD.AS.K', 'CD.AS.kNat'}
    txt = C.Carver(g).carve(keep, g.have_names(keep))
    assert re.search(r'namespace CD\.ASc\s+attribute \[scoped instance low\] instInhabitedNat\s+end CD\.ASc', txt), txt


def test_an_in_heads_local_attribute_is_not_the_declarations_own(g):
    # a file that declares `later` and imports the rest
    keep = {'CD.AS.later'}
    txt = C.Carver(g).carve(keep, g.have_names(g.closure(keep)))
    assert 'theorem later' in txt and 'useHead\n' not in txt.replace('useHead.symm', ''), txt


def test_long_attribute_commands_are_broken_between_names():
    # q876: one `attribute [-instance]` line reached 69k characters, over the scanner's 65k line limit
    names = ['_root_.A.very.long.instance_name_%d' % i for i in range(400)]
    cmd = C._attribute_command('-instance', names)
    assert cmd.startswith('attribute [-instance] _root_.A.very.long.instance_name_0 ')
    assert cmd.endswith('\n') and max(map(len, cmd.split('\n'))) <= 1100
    assert all(l.startswith('  _root_') for l in cmd.rstrip('\n').split('\n')[1:])
    assert cmd.split()[2:] == names
    assert C._attribute_command('-simp', ['a', 'b']) == 'attribute [-simp] a b\n'


def test_shared_hiding_nests_what_neighbors_hide_alike():
    """q888 (2026-12-23): three quarters of a 1.24 MB bundle were `attribute [-instance]` lists repeated section after section."""
    x, y, z = ['_root_.P.%s%d' % (c, i) for i in range(20) for c in 'x'], ['_root_.P.y'], ['_root_.P.z']
    heads = ['section\n-- module %s\n' % m for m in 'ABCD']
    parts = [(heads[0], [], [], 'a\nend\n'), (heads[1], x + y, ['_root_.P.s'], 'b\nend\n'),
             (heads[2], x, ['_root_.P.s'] + z, 'c\nend\n'), (heads[3], y, [], 'd\nend\n')]
    flat = C.join_sections(parts, share=False)
    assert flat == ''.join(h + (C._attribute_command('-instance', i) if i else '') + (C._attribute_command('-simp', s) if s else '') + r
                           for h, i, s, r in parts)
    shared = C.join_sections(parts, share=True)
    assert len(shared) < len(flat) and shared.count('P.x7') == 1 and shared.count('P.s') == 1

    def hidden(text):                   # per module: what is hidden where its body stands
        stack, out = [], {}
        for ln in text.split('\n'):
            if ln == 'section':
                stack.append(set())
            elif ln == 'end':
                stack.pop()
            elif ln.startswith('attribute [-') or ln.startswith('  _root_.'):
                kind = ln[10:].split(']')[0] if ln.startswith('attribute') else kind
                stack[-1] |= {(kind, n) for n in ln.split(']')[-1].split()}
            elif ln in ('a', 'b', 'c', 'd'):
                out[ln] = set().union(*stack)
        assert not stack
        return out
    assert hidden(shared) == hidden(flat)


def _hidden_at(text, line):
    """The names hidden where `line` of a join_sections text stands."""
    stack = []
    for ln in text.split('\n'):
        if ln == 'section':
            stack.append(set())
        elif ln == 'end':
            stack.pop()
        elif ln.startswith('attribute [-') or ln.startswith('  _root_.'):
            stack[-1] |= set(ln.split(']')[-1].split())
        elif ln.startswith(line):
            return set().union(*stack)


def test_join_sections_hides_a_name_around_sections_that_need_not_hide_it():
    # q902 2026-12-27: 464 files of the BSD carve over 1 MiB, 87% of their bytes hiding lists: a name one section in the middle
    # has no use for (so does not hide) broke every shared list, though its module never saw the name either
    A = [('i', '_root_.N.inst%02d' % k) for k in range(30)]
    parts = [('section\n-- module M%d\n' % i, [n for _, n in (A[:15] if i == 1 else A)], ['_root_.N.own%d' % i], 'theorem t%d : True := trivial\nend\n' % i)
             for i in range(3)]
    may = [set(A) | {('s', '_root_.N.own%d' % i)} for i in range(3)]
    old = C.join_sections(parts, share=True)
    new = C.join_sections(parts, share=True, may=lambda: may)
    assert old.count('_root_.N.inst27') == 2 and new.count('_root_.N.inst27') == 1
    assert _hidden_at(new, 'theorem t0') == {n for _, n in A} | {'_root_.N.own0'}
    assert _hidden_at(new, 'theorem t1') == {n for _, n in A} | {'_root_.N.own1'}
    # a section whose module sees the names (`may` lacks them) is never put under them
    may[1] = set(A[:15]) | {('s', '_root_.N.own1')}
    kept = C.join_sections(parts, share=True, may=lambda: may)
    assert _hidden_at(kept, 'theorem t1') == {n for _, n in A[:15]} | {'_root_.N.own1'}
    assert _hidden_at(kept, 'theorem t0') == {n for _, n in A} | {'_root_.N.own0'}
    # by itself only where sharing what all neighbors hide leaves the file near the 1 MiB cap: other files keep their text
    assert C.join_sections(parts, may=lambda: may) == C.join_sections(parts, share=False)


def test_a_name_an_unseen_export_would_capture_is_written_in_full():
    # q902 (BSD, 2026-12-27): `export GetsRules (rows hub …)` in namespace Gen.Gets, in a module the lemma's own
    # module never saw, took `unfold rows` (Gen.rows) in the carved file: "failed to unfold `rows`"
    from types import SimpleNamespace as NS
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    cv = C.Carver(g)
    cv.rename = {}
    found = None
    for m, info in sorted(g.infos.items()):
        for c in info.commands:
            for i in (c.idents or []) if c.names and c.namespace else []:
                r = g.reading(info, c, i) if i['role'] == 'ref' else None
                if r and len(r.head) == 1 and g.is_project(r.head[0]) and not r.field and not r.binder and \
                        r.head[0].endswith('.' + i['name']) and not r.head[0].startswith('_private.'):
                    found = found or (m, info, c, i, r.head[0])
    m, info, c, i, orig = found
    have, end = {C.pubname(n) for n in g.consts}, c.end.byte
    pins = lambda have: {e[2] for e in cv._pin_edits(info, c, m, have, g.scope_opens(info, c, m), end, set()) if e[0] == i['start']}
    assert pins(have) == set()
    g.nodes['«export»:Later:3'] = NS(module='Later')
    g.sees = lambda a, b: b != 'Later' and type(g).sees(g, a, b)
    g.export_alias = {c.namespace + '.' + i['name']: [('«export»:Later:3', {'Rules.' + i['name']})]}
    assert pins(have) == set()                                       # what it exports is not in the file
    have.add('Rules.' + i['name'])
    assert pins(have) == {'_root_.' + C.pubname(orig)}
    g.sees = lambda a, b: True                                       # the port's module saw the alias too
    assert pins(have) == set()


def test_a_name_a_newly_imported_library_constant_would_capture_is_written_in_full():
    # q902 (BSD, 2026-12-27): `translate` under `open Space` meant Space.translate; the carved bundle also held a
    # module that imports Mathlib's root `translate`: "Ambiguous term"
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)   # private copy: mutated
    cv = C.Carver(g)
    cv.rename = {}
    found = None
    for m, info in sorted(g.infos.items()):
        for c in info.commands:
            for i in (c.idents or []) if c.names else []:
                r = g.reading(info, c, i) if i['role'] == 'ref' else None
                if r and len(r.head) == 1 and g.is_project(r.head[0]) and not r.field and not r.binder and \
                        not r.head[0].startswith('_private.') and '.' not in i['name'] and \
                        any(r.head[0] == o + '.' + i['name'] for o in g.scope_opens(info, c, m)):
                    found = found or (m, info, c, i, r.head[0])
    m, info, c, i, orig = found
    have, end = {C.pubname(n) for n in g.consts}, c.end.byte
    pins = lambda: {e[2] for e in cv._pin_edits(info, c, m, have, g.scope_opens(info, c, m), end, set()) if e[0] == i['start']}
    assert pins() == set()
    g.library_names = {'Elsewhere.' + i['name'], orig}
    assert pins() == set()
    g.library_names = {i['name']}
    assert pins() == {'_root_.' + C.pubname(orig)}


def test_an_innermost_namespace_beats_a_library_name():
    from types import SimpleNamespace as NS
    cv, c = C.Carver(NS(library_names={'x', 'A.y'})), NS(context=[], idents=[])
    assert not cv._library_captures('x', 'A.B.x', 'A.B', [], None, c)      # found in A.B before the root is read
    assert cv._library_captures('y', 'O.y', 'A.B', ['O'], None, c)
    assert cv._library_captures('x', 'O.x', 'A.B', ['O'], None, c)


def test_a_local_instance_emitted_again_takes_the_carves_names(g):
    # q902 (BSD, 2026-12-27): `private local instance : r.F.StrictMul := r.strictData.strictMul`, with
    # Route.strictData published as `strictData_q895`: "Invalid field `strictData`"
    t, plan = _local_inst_plan()
    out = C.Carver(g).carve({t}, g.have_names({'CD.Wide', 'CD.Aux.auxOnly'}), rename={'CD.Wide': 'Wide_v2'})
    again = re.search(r'local instance cdLocalInst_r.*', str(out)).group(0)
    assert 'Wide_v2' in again, again


def test_small_files_keep_their_hiding_lists_per_section():
    parts = [('section\n-- module %s\n' % m, ['_root_.P.%s' % ('x' * 50)], [], 'b\nend\n') for m in 'AB']
    assert C.join_sections(parts) == C.join_sections(parts, share=False) != C.join_sections(parts, share=True)


def test_piece_modules_splits_a_piece_that_spans_too_many_modules(g):
    # every source module of a piece is a section with its own `attribute [-instance]`/`[-simp]`
    # lists, which the byte estimate does not count: q876's pieces of 150 modules came out at 2.3 MB
    # though planned at 190 kB, over the verifier's 1 MiB cap
    kw = dict(budget=10**6, piece_size=10**6, bundle_budget=10**6, bundle_size=10**7,
              cost=C.size_costs(g, bytes_per_second=10**9), bundle_prefix='PM')

    def span(P, n):
        return len({g.nodes[k].module for k in P['pieces'][n]['keep']})
    before = C.make_plan(g, ['CD.main'], **kw)
    after = C.make_plan(g, ['CD.main'], piece_modules=1, **kw)
    assert span(before, 'CD.main') > 1
    assert len(after['nodes']) > len(before['nodes'])
    assert span(after, 'CD.main') < span(before, 'CD.main')
    assert 'CD.main' not in after['over']


# `end OAI.X.Base.V` closes `namespace Base.V` and the `namespace OAI.X` around it at once. With the
# inner block gone the carver dropped that `end` with it and left the outer namespace open: "Missing
# name after `end`: Expected the current scope name `FunctionFieldBSD`" (q876 bundle 008).

def test_an_end_shared_with_a_dropped_inner_block_still_closes_the_kept_outer_one():
    from p2mlib.leaninfo import Command, Pos
    lines = ['namespace A', 'def x : Nat := 0', 'namespace B.C', 'def y : Nat := 0', 'end A.B.C']
    contexts = [[None], [None, 0], [None, 0], [None, 0, 2], [None, 0, 2]]
    kinds = ['namespace', 'declaration', 'namespace', 'declaration', 'end']
    cmds, at = [], 0
    for i, (line, ctx, kind) in enumerate(zip(lines, contexts, kinds)):
        cmds.append(Command(index=i, kind='Lean.Parser.Command.' + kind, start=Pos(i + 1, 0, at),
                            end=Pos(i + 1, len(line), at + len(line)), namespace='', opens=[], attrs=[],
                            names=[], context=[(o, []) for o in ctx]))
        at += len(line) + 1
    text = '\n'.join(lines).encode()
    info = type('I', (), {'commands': cmds, 'slice': lambda self, a, b: text[a:b].decode()})()
    assert C.shared_ends(info, {2, 3, 4}) == {4: 'end A'}
    assert C.shared_ends(info, {0, 1, 2, 3, 4}) == {}     # everything gone: the `end` goes too
    assert C.shared_ends(info, set()) == {}


# `initialize_simps_projections BanachRing` copied into a bundle that does not hold BanachRing:
# "Unknown constant" (q876 bundle 011). It goes with its structure.

def test_initialize_simps_projections_of_a_gone_structure_is_dropped():
    from p2mlib.leaninfo import Command, Pos
    p = Pos(1, 0, 0)
    def cmd(i, kind, decl_kind=None, names=(), refs=()):
        return Command(index=i, kind=kind, start=p, end=p, namespace='', opens=[], attrs=[],
                       names=list(names), decl_kind=decl_kind, context=[(None, [])],
                       idents=[{'role': 'ref', 'name': n, 'start': 0, 'end': 1} for n in refs])
    kind = 'Lean.Parser.Command.initialize_simps_projections'
    cmds = [cmd(0, 'Lean.Parser.Command.declaration', 'definition', ['keep']),
            cmd(1, kind, refs=('gone', 'x')),
            cmd(2, kind, refs=('keep', 'x'))]
    info = type('I', (), {'commands': cmds})()
    g = type('G', (), {'infos': {'M': info}, '_scoped_cmds': set(),
                       'scope_opens': staticmethod(lambda *a: [])})()
    carver = C.Carver.__new__(C.Carver)
    carver.g = g
    carver._gone = lambda tok, *a, **k: tok in ('gone', 'x')
    drop = carver._drops('M', {0}, {'keep'})
    assert 1 in drop and 2 not in drop


def test_an_edit_keeps_the_column_of_a_tactic_block_opened_on_its_line():
    # q895 (2026-12-26): naming `instance (n : ℕˢ) : HFinite (HFin n) := by (` moved the `(` 16 columns to the
    # right of the block written under it, and Lean stopped at the block's second line ("unsolved goals")
    from types import SimpleNamespace as NS

    def cmd(src, *edits):
        t = src.encode('utf-8')
        at = lambda x: len(src[:src.index(x)].encode('utf-8'))
        eds = [(at(old), at(old) + len(old.encode('utf-8')), new) for old, new in edits]
        return C._cmd_text(NS(text_bytes=t), NS(start=NS(byte=0), end=NS(byte=len(t))), eds)
    col = 'instance (n : ℕˢ) : F n := by ('.rindex('(')
    src = 'instance (n : ℕˢ) : F n := by (\n%srefine ?_\n%s); simp\n' % (' ' * (col + 1), ' ' * col)
    got = cmd(src, ('instance', 'instance instFn'))
    assert got == 'instance instFn (n : ℕˢ) : F n := by\n' + ' ' * col + '(\n' + src.split('\n', 1)[1]
    # a shorter name moves it to the left: the next tactic would read as an argument of the first
    src = 'theorem long_name : P := by constructor\n%s· simp\n' % (' ' * 28)
    assert cmd(src, ('long_name', 'x')) == 'theorem x : P := by\n' + ' ' * 28 + 'constructor\n' + ' ' * 28 + '· simp\n'
    # nothing below depends on the column, or nothing moved: only the edit
    src = 'theorem foo : P := by exact f (\n  bar)\n'
    assert cmd(src, ('foo', 'foo_oai')) == src.replace('foo', 'foo_oai')
    src = 'theorem foo : P := by\n  simp\n'
    assert cmd(src, ('foo', 'foo_oai')) == src.replace('foo', 'foo_oai')
    src = 'theorem foo : P := by constructor\n%ssimp\n' % (' ' * 22)
    assert cmd(src, ('foo', 'bar')) == src.replace('foo', 'bar')
    # an edit after the block opened does not move it
    assert cmd(src, ('constructor', 'refine ⟨?_⟩')) == src.replace('constructor', 'refine ⟨?_⟩')
    # a line further down, and a second edit behind the block's first token
    src = 'theorem foo : P := by\n  have := g a; have h : Q := by first\n%s| simp\n  exact h\n' % (' ' * 34)
    col = src.split('\n')[1].index('first')
    src = src.replace(' ' * 34 + '|', ' ' * col + '|')
    assert cmd(src, ('g a', 'g_oai a'), ('first', 'first  ')) == \
        'theorem foo : P := by\n  have := g_oai a; have h : Q := by\n%sfirst  \n%s| simp\n  exact h\n' % (' ' * col, ' ' * col)


def test_a_scoped_notation_of_an_imported_bundle_is_carried():
    # q895 (2026-12-26): `scoped infixr:25 " ⟶ᵢ " => Arr` sat in bundle 000; bundle 006, importing it through 002,
    # took the token for gone and dropped `variable {B : A ⟶ᵢ fixed (Type v)}` ("Unknown identifier `B`")
    from types import SimpleNamespace as NS
    nodes = {'arr': NS(module='M', cmd=3), 'nota': NS(module='M', cmd=4), 'far': NS(module='M', cmd=5), 'x': NS(module='M', cmd=6)}
    g = NS(nodes=nodes, scoped={'nota': 'N', 'far': 'N'}, _global_nota={'M': []})
    B = lambda n, ks, *imps: {'name': n, 'nodes': ks, 'imports': list(imps)}
    plan = {'bundles': [B('B0', ['arr', 'nota']), B('B1', ['x'], 'B0'), B('B2', ['far'])], 'stubs': {'s': {'bundles': ['B2']}}}
    assert C._carried_notations(g, plan, ['B1']) == {('M', 4)}
    assert C._carried_notations(g, plan, ['B1'], ['s']) == {('M', 4), ('M', 5)}


def test_an_edit_keeps_the_column_of_a_record_left_open_on_its_line():
    # OAIQ900ERH271 (q900, 2026-12-26): naming `instance : Zero (Output z) := ⟨{ Y := …, K := …,` moved the first field
    # 12 columns to the right of the fields on the next lines: "unexpected identifier; expected '}'"
    t = (b'instance : Zero (O z) := \xe2\x9f\xa8{ Y := fun _ => 0, K := fun _ => 0,\n'
         b'                            legalY := h }\xe2\x9f\xa9\n')
    name = (8, 8, ' instZero')
    parts, cur = C._apply(t, 0, [name] + C._column_edits(t, len(t), [name]))
    out = (b''.join(parts) + t[cur:]).decode('utf-8').split('\n')
    assert out[0] == 'instance instZero : Zero (O z) := ⟨{' and out[1].index('Y :=') == 28 == out[2].index('legalY'), out
    # a record closed on its line, a binder and a set are left alone
    for x in (b'instance : A := f { a := 1 } g\n                              h\n', b'instance { a : T } : A :=\n                       h\n',
              b'instance : A { x | p x } :=\n                          h\n'):
        assert C._column_edits(x, len(x), [name]) == [], x


def test_generate_flattens_let_chains_in_pieces_only(g, plan, tmp_path):
    # q895: a nested chain of 1,628 lets ran past the verifier's time limit; bundles keep their text
    seen = []
    from p2mlib import letchains
    real = letchains.flatten
    try:
        letchains.flatten = lambda t: seen.append(t) or t + '-- flat\n'
        res = C.generate(g, plan, str(tmp_path))
    finally:
        letchains.flatten = real
    sols = [f for f in res['files'] if '/solutions/' in f]
    assert sols and len(seen) == len(sols)
    for f in res['files']:
        assert open(f).read().endswith('-- flat\n') == (f in sols), f


def test_a_name_after_a_unary_operator_is_read_as_itself():
    from types import SimpleNamespace as NS
    # OAIQ900ERH554 (q900): Lean records Neg.neg on `-W` and Igneous.W on `W`, both ending at the same byte. The
    # reading held both names, so `W` was never pinned, and a bundle importing another project `W` failed to compile
    g = C.Graph.__new__(C.Graph)
    g._readings, g._reading_size = {}, 0
    info = NS(path='M')
    W = {'name': 'W', 'role': 'ref', 'start': 11, 'end': 12}
    r = g.reading(info, NS(index=0, short_kind='declaration', resolved=[[10, 12, 'Neg.neg'], [11, 12, 'A.W']]), W)
    assert (r.head, r.span) == (('A.W',), (11, 12))
    r = g.reading(info, NS(index=1, short_kind='declaration', resolved=[[10, 12, 'Neg.neg'], [11, 12, '']]), W)
    assert r.head == ()                                               # a local under the operator
    r = g.reading(info, NS(index=2, short_kind='declaration', resolved=[[10, 12, 'A.W']]), W)
    assert (r.head, r.span) == (('A.W',), (10, 12))                    # `@W` or `.W`, recorded whole


def test_a_tactics_option_is_not_written_in_full():
    # OAIQ900ERH741 (q900): Lean reads the `kernel` of `decide +kernel` as DecideConfig.kernel; with a project `kernel` in
    # the file it was pinned, `decide +_root_.….DecideConfig.kernel` failed and the `first` fell back to a 2M-heartbeat rfl
    from types import SimpleNamespace as NS
    text = b'theorem T : P := by decide +kernel; exact foo'
    k, f = text.index(b'kernel'), text.index(b'foo')
    ids = [{'name': 'kernel', 'role': 'ref', 'start': k, 'end': k + 6}, {'name': 'foo', 'role': 'ref', 'start': f, 'end': f + 3}]
    c = NS(index=0, short_kind='declaration', names=['T'], idents=ids, start=NS(line=0, col=0, byte=0), namespace='',
           resolved=[[k, k + 6, 'Lean.Parser.Tactic.DecideConfig.kernel'], [f, f + 3, 'Nat.foo']])
    g = C.Graph.__new__(C.Graph)
    g._readings, g._reading_size = {}, 0
    g.is_project = lambda n: n.startswith('Pr.')
    g.lean_hits = lambda tok, ns, opens, ok: (['Pr.' + tok], 0) if ok('Pr.' + tok) else ([], 0)
    cv = C.Carver.__new__(C.Carver)
    cv.g, cv.rename, cv._seen_at = g, {}, lambda n, m, c: False
    edits = cv._pin_edits(NS(path='M', text_bytes=text), c, 'M', {'Pr.kernel', 'Pr.foo'}, [], len(text), set())
    assert edits == [(f, f + 3, '_root_.Nat.foo')]


def test_a_variable_named_by_include_is_not_written_in_full():
    # Por.Stage.trim (q900): `include S W H in lemma trimmer` names three variables; with an opened project `W` in the
    # file it was written `include S _root_.….Igneous.W H in` ("invalid 'include', variable … has not been declared")
    from types import SimpleNamespace as NS
    text = b'include S W H in\nomit [W 1] in\nlemma T : W := foo'
    at = [i for i in range(len(text)) if text[i:i + 1] == b'W']
    ids = [{'name': 'W', 'role': 'ref', 'start': i, 'end': i + 1} for i in at]
    c = NS(index=0, short_kind='in', names=['T'], idents=ids, start=NS(line=0, col=0, byte=0), namespace='', resolved=[])
    g = C.Graph.__new__(C.Graph)
    g._readings, g._reading_size = {}, 0
    g.reading = lambda info, c, i: None
    g.is_project = lambda n: True
    g.lean_hits = lambda tok, ns, opens, ok: ([n for n in ('A.W', 'B.W') if ok(n)], 0)
    cv = C.Carver.__new__(C.Carver)
    cv.g, cv.rename, cv._seen_at = g, {}, lambda n, m, c: n == 'A.W'
    edits = cv._pin_edits(NS(path='M', text_bytes=text), c, 'M', {'A.W', 'B.W'}, [], len(text), set())
    assert edits == [(i, i + 1, '_root_.A.W') for i in at[1:]]         # the class in `omit [W 1]` and the type are references


def test_a_variable_named_by_include_is_never_gone():
    # XTR.Lab.Keyed.block (q895): `include k scripts short` beside a theorem `scripts` the file does not have was cut to
    # `include k short`, and the statement lost the hypothesis `scripts : Scripts source menu m`; `include hm` went whole
    from types import SimpleNamespace as NS
    text = b'include k scripts short\nomit [scripts 1]\n#check scripts'
    at = [i for i in range(len(text)) if text[i:i + 7] == b'scripts']
    g = C.Graph.__new__(C.Graph)
    g.infos = {'M': NS(path='M', text_bytes=text)}
    g.reading = lambda info, c, i: None
    g.note_fallback = lambda info, c, i: None
    g.resolve_lean = lambda tok, ns, opens, m: ['A.scripts']
    cv = C.Carver.__new__(C.Carver)
    cv.g = g
    c = NS(index=0, namespace='A')
    gone = [cv._gone('scripts', c, 'M', set(), [], idn={'name': 'scripts', 'role': 'ref', 'start': i, 'end': i + 7}) for i in at]
    assert gone == [False, True, True]


def test_an_open_private_in_head_becomes_aliases_or_goes(monkeypatch):
    # q685 pilot (2026-12-26): `open private toyPriv from Solutions.F.A in theorem …` kept its head verbatim
    # and the piece failed "unknown module Solutions.F.A"; the head now gets the command form's aliases
    from types import SimpleNamespace as NS
    from p2mlib.leaninfo import Pos
    M = 'Solutions.F.A'
    head = 'open private toyPriv from %s in\n' % M
    text = head + 'theorem toyCval (n : Nat) : n = n := rfl\n'
    t = text.encode('utf-8')
    info = NS(text_bytes=t)
    c = NS(heads=[{'kind': 'Lean.Parser.Command.openPrivate', 'start': 0, 'end': len(head.encode('utf-8'))}],
           idents=[], private=None, doc=None, value_start=None, start=Pos(1, 0, 0), end=Pos(2, 0, len(t)))
    carver = C.Carver.__new__(C.Carver)
    carver.g = NS(consts={'_private.%s.0.A.B.toyPriv' % M: {}})
    monkeypatch.setattr(C.Carver, '_rename_edits', lambda self, *a: [])
    monkeypatch.setattr(C.Carver, '_pin_edits', lambda self, *a: [])
    args = (info, c, 'Solutions.F.C', None, None, [], set(), False, False, {})
    # the file has the declaration (a bundle deprivatized it): an alias in the head's place
    assert carver._decl_edits(*args[:3], {'A.B.toyPriv'}, *args[4:]) == [
        (0, len(head.encode('utf-8')), 'open _root_.A.B (toyPriv) in\n')]
    # it does not: the head goes
    assert carver._decl_edits(*args[:3], set(), *args[4:]) == [(0, len(head.encode('utf-8')), '')]
    # a rename of the private name must not also edit the replaced head
    i = head.index('toyPriv')
    monkeypatch.setattr(C.Carver, '_rename_edits', lambda self, *a: [(i, i + 7, 'toyPriv_p2')])
    assert carver._decl_edits(*args[:3], {'A.B.toyPriv'}, *args[4:]) == [
        (0, len(head.encode('utf-8')), 'open _root_.A.B (toyPriv) in\n')]


LD = '_private.CarveDev.LocDef.0.CD.LocDef.'


def _local_plan(g, **kw):
    kw = dict(dict(budget=10, piece_size=10**6, bundle_budget=10, bundle_size=10**6, cost=C.size_costs(g),
                   bundle_prefix='LD', local_defs=True), **kw)
    return C.make_plan(g, ['CD.LocDef.useLoc', 'CD.LocDef.usePub'], **kw)


def test_local_defs_keep_a_proofs_private_definitions_in_its_piece(g):
    # q897 (EffectiveZilberPink, de-meta'd): every reachable definition was bundle material, so 139,000 hoisted
    # helper definitions, used by one proof each, would have gone into bundles every piece imports
    p = _local_plan(g)
    B = {k for b in p['bundles'] for k in b['nodes']}
    assert {LD + 'e0', LD + 'e1'} <= set(p['pieces']['CD.LocDef.useLoc']['keep'])
    assert not {LD + 'e0', LD + 'e1'} & B
    assert LD + 'e2' in B and 'CD.LocDef.pub' in B                   # a definition of the paper's needs it
    assert p['pieces']['CD.LocDef.usePub']['keep'] == ['CD.LocDef.usePub']      # e0 is reducible, yet no extra root
    assert C.check_plan(g, p) == []
    text = C.gen_piece(g, p, 'CD.LocDef.useLoc')
    assert 'def e0' in text and 'def e1' in text
    q = _local_plan(g, local_defs=False)
    assert {LD + 'e0', LD + 'e1'} <= {k for b in q['bundles'] for k in b['nodes']}


def test_an_oversized_piece_hands_local_definitions_to_a_bundle(g, monkeypatch):
    # a proof over the 1 MiB cap can be split only at a statement, and its helpers' statements use the local
    # definitions: those one split needs become bundle material, the others stay
    monkeypatch.setattr(g.nodes[LD + 'h0'], 'size', 10**6)
    p = _local_plan(g, budget=10**6, piece_size=10**6 + 20, promote_private=True)
    assert LD + 'h0' in p['nodes'] and p['over'] == []
    assert LD + 'e0' in {k for b in p['bundles'] for k in b['nodes']}
    assert LD + 'e1' in p['pieces']['CD.LocDef.useLoc']['keep'] and C.check_plan(g, p) == []


def test_a_rederived_piece_keeps_the_plans_local_definitions(g):
    p = _local_plan(g)
    kit = C._PieceKit(g, p, C.size_costs(g), 'schedule')
    for n in p['pieces']:
        assert kit.record(n)['keep'] == p['pieces'][n]['keep']


def test_isolate_modules_gives_a_module_a_bundle_of_its_own_in_import_order(g):
    # q685 pilot 2026-12-26: behind another module's section Lean reuses an earlier lifted proof of the
    # same proposition (the aux-lemma cache is per file, keyed by the type), so `toyC._proof_1`, named by
    # a self tag, was never created; alone in its bundle the module lifts its proofs as in its build
    cost = C.size_costs(g, bytes_per_second=10000)
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=1e9, bundle_size=10**9,
                    cost=cost, bundle_prefix='CDB')
    mods = lambda b: {g.nodes[k].module for k in b['nodes']}
    (big,) = [b for b in p['bundles'] if {'CarveDev.Base', 'CarveDev.Alt', 'CarveDev.Mid'} <= mods(b)]
    q = C.isolate_modules(g, p, ['CarveDev.Alt'], cost)
    assert C.check_plan(g, q) == []
    alt = [b for b in q['bundles'] if 'CarveDev.Alt' in mods(b)]
    assert len(alt) == 1 and mods(alt[0]) == {'CarveDev.Alt'}
    assert sorted(alt[0]['nodes']) == sorted(k for k in big['nodes'] if g.nodes[k].module == 'CarveDev.Alt')
    assert sorted(k for b in q['bundles'] for k in b['nodes']) == sorted(k for b in p['bundles'] for k in b['nodes'])
    order = [m for m in g.topo(mods(big))]
    pos = {b['name']: i for i, b in enumerate(q['bundles'])}
    first = {m: min(pos[b['name']] for b in q['bundles'] if m in mods(b)) for m in mods(big)}
    assert [first[m] for m in order] == sorted(first[m] for m in order)    # parts keep import order
    assert all(pos[i] < pos[b['name']] for b in q['bundles'] for i in b['imports'])
    # nothing to do: a module not in a mixed bundle, or a frozen bundle, leaves the plan as it is
    assert C.isolate_modules(g, p, ['CarveDev.NoSuch'], cost) is p
    pf = dict(p, frozen=[big['name']])
    assert C.isolate_modules(g, pf, ['CarveDev.Alt'], cost) is pf


@pytest.mark.parametrize('chunker', ['bands', 'schedule', 'closure'])
@pytest.mark.parametrize('bundle_budget', [1e9, 0.05, 0.01, 0.0001])
def test_isolate_modules_keeps_a_module_in_one_bundle(g, chunker, bundle_budget):
    # q685 2026-12-28 (r12-g's GF): a definition reuses the proofs lifted by the one before it, in one file only
    cost = C.size_costs(g, bytes_per_second=10000)
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=bundle_budget, bundle_size=10**9,
                    cost=cost, bundle_prefix='CDB', chunker=chunker)
    mods = lambda b: {g.nodes[k].module for k in b['nodes']}
    every = sorted({m for b in p['bundles'] for m in mods(b)})
    for iso in [every] + [[m] for m in every]:
        q = C.isolate_modules(g, p, iso, cost)
        assert C.check_plan(g, q) == [] and C.torn_modules(g, q, iso) == {}
        assert all(len(mods(b)) == 1 for b in q['bundles'] if mods(b) & set(iso))
        assert sorted(k for b in q['bundles'] for k in b['nodes']) == \
            sorted(k for b in p['bundles'] for k in b['nodes'])


def _hand_plan(*bundles, **more):
    return dict({'bundles': [{'name': n, 'nodes': ks, 'imports': i, 'cost': 1.0, 'size': 1} for n, ks, i in bundles],
                 'nodes': [], 'pieces': {}, 'stubs': {}}, **more)


def test_isolate_modules_cuts_a_bundle_lying_between_two_parts(g):
    # B1 uses Mid's first part (uses_sized) and holds what Mid's second part needs (double): joining the parts
    # alone would make Mid's bundle and B1 import each other
    p = _hand_plan(('B0', ['CD.Space', 'CD.Space.size', 'CD.Space.size_eq'], []), ('M1', ['CD.sizedZero'], ['B0']),
                   ('B1', ['CD.double', 'CD.uses_sized'], ['M1']), ('M2', ['CD.quad'], ['B1']))
    assert C.check_plan(g, p) == []
    q = C.isolate_modules(g, p, ['CarveDev.Mid'], {})
    assert C.check_plan(g, q) == []
    at = {k: b['name'] for b in q['bundles'] for k in b['nodes']}
    assert at['CD.sizedZero'] == at['CD.quad'] == 'M1'
    assert at['CD.double'] != at['CD.uses_sized']
    # published, the bundle in between cannot be cut
    with pytest.raises(C.CarveError, match='published B1 lies between its parts'):
        C.isolate_modules(g, dict(p, frozen=['B1']), ['CarveDev.Mid'], {})


def test_isolate_modules_refuses_a_statement_that_needs_the_joined_bundle(g):
    # Mid's second part imports a statement that itself needs the first part: one file cannot do both
    p = _hand_plan(('B0', ['CD.Space', 'CD.Space.size', 'CD.Space.size_eq', 'CD.double'], []),
                   ('M1', ['CD.sizedZero'], ['B0']), ('M2', ['CD.quad'], ['B0']),
                   stubs={'CD.uses_sized': {'bundles': ['M1']}})
    p['bundles'][2]['statements'] = ['CD.uses_sized']
    with pytest.raises(C.CarveError, match='would import itself: .*statement CD.uses_sized'):
        C.isolate_modules(g, p, ['CarveDev.Mid'], {})


def test_isolate_modules_leaves_a_published_part_and_names_it(g):
    cost = C.size_costs(g, bytes_per_second=10000)
    p = C.make_plan(g, TARGETS, budget=0.05, piece_size=10**6, bundle_budget=0.0001, bundle_size=10**9,
                    cost=cost, bundle_prefix='CDB', chunker='schedule')
    torn = C.torn_modules(g, p, ['CarveDev.Mid'])
    pf = dict(p, frozen=[torn['CarveDev.Mid'][0]])
    assert C.torn_modules(g, C.isolate_modules(g, pf, ['CarveDev.Mid'], cost), ['CarveDev.Mid']) == torn


def test_the_split_command_keeps_an_isolated_module_whole(tmp_path):
    import shutil
    import subprocess
    import sys
    work = tmp_path / 'work'
    work.mkdir()
    shutil.copy(os.path.join(FIX, 'decl_graph.jsonl'), work / 'decl_graph.jsonl')
    cfg = tmp_path / 'carve.json'
    cfg.write_text(json.dumps({'src': FIX, 'prefix': 'CarveDev', 'roots': ['CarveDev.Top'], 'targets': TARGETS,
                               'external': ['CD.main'], 'work': str(work), 'out': str(tmp_path / 'out'),
                               'bundle_prefix': 'CDB', 'chunker': 'schedule', 'budget': 0.05, 'bundle_budget': 0.05,
                               'bytes_per_second': 10000, 'isolate_modules': ['CarveDev.Base']}))
    script = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')

    def run(*a):
        return subprocess.run([sys.executable, script] + list(a), capture_output=True, text=True)
    r = run('plan', str(cfg))
    assert r.returncode == 0, r.stdout + r.stderr
    P = json.loads((work / 'plan.json').read_text())
    (base,) = [b for b in P['bundles'] if 'CD.Space' in b['nodes']]
    assert len(base['nodes']) > 1 and 'CD.double' in base['nodes']
    (tmp_path / 'times.json').write_text(json.dumps({b['name']: {'secs': 99.0, 'ok': True} for b in P['bundles']}))
    r = run('split', str(cfg), str(tmp_path / 'times.json'), '--limit', '60', '--only', base['name'])
    assert r.returncode and 'kept whole by config `isolate_modules`' in r.stderr
    r = run('split', str(cfg), str(tmp_path / 'times.json'), '--limit', '60')
    assert r.returncode == 0 and '%s is over 60 s but stays whole' % base['name'] in r.stdout, r.stdout + r.stderr
    Q = json.loads((work / 'plan.json').read_text())
    assert [b['nodes'] for b in Q['bundles'] if b['name'] == base['name']] == [base['nodes']]


def test_an_attribute_naming_a_lifted_proof_goes_with_its_owner(g):
    # q685 2026-12-26: r12-n's Runs tags a lifted proof, `attribute [to_additive self] x._proof_1`. Lean's reading of
    # the target is the auxiliary constant, which no node owns, so `_gone` took it for a name outside the project:
    # the command went into every part of a split bundle, and the part without x failed with "Unknown constant"
    p = C.make_plan(g, ['CD.Warm.warmUser_val', 'CD.Warm.warmTagged_val'], budget=0.05, piece_size=10**6,
                    bundle_budget=1e9, bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000),
                    bundle_prefix='W')
    assert g.project_name('CD.Warm.warmTagged._proof_1') == 'CD.Warm.warmTagged'
    assert g.project_name('CD.Warm.warmTagged') == 'CD.Warm.warmTagged'
    assert g.project_name('CD.Warm.nothing._proof_1') is None
    assert g.project_name('CD.Warm.warmReal.proof_1') == 'CD.Warm.warmReal.proof_1'   # a real declaration wins
    (b,) = [b for b in p['bundles'] if 'CD.Warm.warmTagged' in b['nodes']]
    assert 'CD.Warm.warmUser' in b['nodes']
    parts = [[k for k in b['nodes'] if k != 'CD.Warm.warmTagged'], ['CD.Warm.warmTagged']]
    q = C.split_bundles(g, p, {b['name']}, {}, None, parts_of={b['name']: parts})
    assert C.check_plan(g, q) == []
    tagged = []
    for x in q['bundles']:
        t = C.gen_bundle(g, q, x['name'])
        t = t if isinstance(t, str) else t[0]
        if 'warmTagged._proof_1' in t:
            tagged.append(x['name'])
    assert tagged == [x['name'] for x in q['bundles'] if 'CD.Warm.warmTagged' in x['nodes']]



def test_a_reused_lifted_proof_is_an_edge_to_its_owner(g):
    # q685 2026-12-26: WriterFactsAtCandidate v3's private `writerFactsWarmAt…` definitions are named by nothing;
    # they stand first so that the file's aux-lemma cache holds their lifted proofs, which the stated definitions
    # then reuse (150/184 s -> 117/96 s). DeclGraph entered `warmUp._proof_1` without an edge to warmUp, so the
    # carver dropped the warm-up, and in a pruned bundle the numbers of the later `_proof_N` shift as well
    up = '_private.CarveDev.Warm.0.CD.Warm.warmUp'
    assert up in g.nodes['CD.Warm.warmUser'].deps
    # a public warm-up (toy D's toyD0): its lifted proof's owner is a public name no node lists, so only DeclGraph's
    # owner edge keeps it (without it a pruned bundle dropped toyD0, and toyD1's `_proof_N` were numbered anew)
    assert 'CD.Warm.warmPub' in g.nodes['CD.Warm.warmPubUser'].deps
    q = C.make_plan(g, ['CD.Warm.warmPubUser_val'], budget=0.05, piece_size=10**6, bundle_budget=1e9,
                    bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='V')
    kept = {k for b in q['bundles'] for k in b['nodes']}
    assert 'CD.Warm.warmPub' in kept
    assert 'CD.Warm.warmThm' not in g.nodes['CD.Warm.warmDef'].deps    # never from a definition to a theorem
    p = C.make_plan(g, ['CD.Warm.warmUser_val'], budget=0.05, piece_size=10**6, bundle_budget=1e9,
                    bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='W')
    at = {k: i for i, b in enumerate(p['bundles']) for k in b['nodes']}
    assert up in at and at[up] <= at['CD.Warm.warmUser']      # kept, in the user's bundle or an earlier one


@pytest.mark.lean
def test_a_warm_up_and_its_user_compile_in_publish_order(g, tmp_path):
    p = C.make_plan(g, ['CD.Warm.warmUser_val'], budget=0.05, piece_size=10**6, bundle_budget=1e9,
                    bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='W')
    _compile_in_publish_order(g, p, tmp_path)

# ---------------------------------------------------------------- private theorems in bundles (keep_private_theorems)

PK = '_private.CarveDev.PrivKeep.0.CD.PrivKeep.'
PK2 = '_private.CarveDev.PrivKeep2.0.CD.PrivKeep.'


def _gen_text(g, plan, name, **kw):
    t = C.gen_bundle(g, plan, name, **kw)
    return t if isinstance(t, str) else t[0]


def _privkeep_plan(g, split=True):
    """PrivKeep and PrivKeep2 in bundles: with `split`, taggedUser apart from tagged, and PrivKeep2 on its own."""
    p = C.make_plan(g, ['CD.PrivKeep.bigUser_val', 'CD.PrivKeep.taggedUser_val', 'CD.PrivKeep.helperUser_val',
                        'CD.PrivKeep.helperUser2_val', 'CD.PrivKeep.farUser_val'], budget=0.05, piece_size=10**6, bundle_budget=1e9,
                    bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='PK')
    if not split:
        return p
    for x in list(p['bundles']):
        ns = x['nodes']
        parts = [[k for k in ns if g.nodes[k].module != 'CarveDev.PrivKeep2' and k != 'CD.PrivKeep.taggedUser'],
                 [k for k in ns if k == 'CD.PrivKeep.taggedUser'],
                 [k for k in ns if g.nodes[k].module == 'CarveDev.PrivKeep2']]
        parts = [q for q in parts if q]
        assert sum(map(len, parts)) == len(ns)
        if len(parts) > 1:
            p = C.split_bundles(g, p, {x['name']}, {}, None, parts_of={x['name']: parts})
    assert C.check_plan(g, p) == []
    return p


def test_bundles_deprivatize_every_private_theorem_by_default(g):
    # without the option a bundle is written as before, byte for byte
    p = _privkeep_plan(g)
    for x in p['bundles']:
        t = _gen_text(g, p, x['name'])
        assert t == _gen_text(g, p, x['name'], keep_private_theorems=False)
        assert not re.search(r'(?m)^private theorem', t), t


def test_keep_private_theorems_keeps_those_named_only_inside_their_bundle(g):
    # q685 2026-12-26: Lean's export walks every public theorem's statement; a private junction theorem with a huge
    # statement, deprivatized in a bundle, held Packet10's olean for over 20 minutes
    p = _privkeep_plan(g)
    kept = set().union(*(C.private_theorems_kept(g, p, x) for x in p['bundles']))
    assert kept == {PK + 'bigLocal', PK + 'helper', PK2 + 'helper', PK + 'farTagged'}
    texts = {x['name']: _gen_text(g, p, x['name'], keep_private_theorems=True) for x in p['bundles']}
    where = {k: x['name'] for x in p['bundles'] for k in x['nodes']}
    assert re.search(r'(?m)^private theorem bigLocal\b', texts[where[PK + 'bigLocal']])
    # tagged's lifted proof is reused by taggedUser in another bundle: public, its tag with it
    tt = texts[where[PK + 'tagged']]
    assert re.search(r'(?m)^theorem tagged\b', tt) and 'attribute [simp] tagged._proof_1' in tt
    assert where['CD.PrivKeep.taggedUser'] != where[PK + 'tagged']
    # two bundles' private theorems of one name: each keeps `private`, under the collision renames
    for k in (PK + 'helper', PK2 + 'helper'):
        assert re.search(r'(?m)^private theorem helper\w*', texts[where[k]]), texts[where[k]]
    assert where[PK + 'helper'] != where[PK2 + 'helper']


def test_keep_private_theorems_attribute_lines(g):
    # an `attribute [...] x._proof_N` line of x's own module travels with x's part: harmless. One of another module
    # counts as naming x, wherever it lands: x is deprivatized. Core Lean cannot name another module's private
    # constant (ports do it with Batteries' `open private … from M in`, which the core-only fixture lacks), so that
    # side adds such a tag to a copy of the graph by hand
    q = _privkeep_plan(g, split=False)
    (b,) = [x for x in q['bundles'] if PK + 'tagged' in x['nodes']]
    assert {'CD.PrivKeep.taggedUser', PK + 'farTagged'} <= set(b['nodes'])
    assert g.attribute_modules[PK + 'tagged'] == {'CarveDev.PrivKeep'}   # read from `attribute [simp] tagged._proof_1`
    kept = C.private_theorems_kept(g, q, b)
    assert PK + 'tagged' in kept                                   # own-module tag, own-module user, one bundle
    t = _gen_text(g, q, b['name'], keep_private_theorems=True)
    assert re.search(r'(?m)^private theorem tagged\b', t) and 'attribute [simp] tagged._proof_1' in t
    assert PK + 'farTagged' in kept and re.search(r'(?m)^private theorem farTagged\b', t)
    g2 = copy.copy(g)
    g2.attribute_modules = dict(g.attribute_modules)
    g2.attribute_modules[PK + 'farTagged'] = {'CarveDev.PrivKeep', 'CarveDev.Elsewhere'}
    kept2 = C.private_theorems_kept(g2, q, b)
    assert PK + 'farTagged' not in kept2 and kept2 == kept - {PK + 'farTagged'}
    t2 = _gen_text(g2, q, b['name'], keep_private_theorems=True)
    assert re.search(r'(?m)^theorem farTagged\b', t2) and re.search(r'(?m)^private theorem tagged\b', t2)


@pytest.mark.lean
def test_kept_private_theorems_compile(g, tmp_path):
    _compile_in_publish_order(g, _privkeep_plan(g), tmp_path, keep_private_theorems=True)



@pytest.mark.lean
def test_kept_private_theorems_compile_in_one_bundle(g, tmp_path):
    # tagged stays private beside its own `attribute [simp] tagged._proof_1`
    _compile_in_publish_order(g, _privkeep_plan(g, split=False), tmp_path, keep_private_theorems=True)


def test_generate_flattens_let_conclusions_in_statements_and_pieces(g, plan, tmp_path):
    # q901: a long `let` conclusion timed out as a published statement; bundles keep their text
    seen = []
    from p2mlib import letchains
    real = letchains.flatten_conclusions
    try:
        letchains.flatten_conclusions = lambda t, *a: seen.append(t) or t + '-- concl\n'
        res = C.generate(g, plan, str(tmp_path))
    finally:
        letchains.flatten_conclusions = real
    want = [f for f in res['files'] if os.path.basename(f).startswith(('Sol_', 'Thm_'))]
    assert want and len(seen) == len(want)
    for f in res['files']:
        assert open(f).read().endswith('-- concl\n') == (f in want), f


def test_import_closures_takes_a_plan_whose_bundles_are_not_listed_imports_first():
    # q902 (2026-12-27): a plan merged from two parents had a cycle, reported as `maximum recursion depth exceeded`
    n = 1500
    plan = {'bundles': [{'name': 'B%d' % i, 'imports': ['B%d' % (i + 1)] if i + 1 < n else []} for i in range(n)],
            'stubs': {}, 'pieces': {}}
    out = C.import_closures(plan)
    assert len(out['bundle:B0']) == 1500 and out['bundle:B1499'] == {'bundle:B1499'}
    plan['bundles'][-1]['imports'] = ['B0']
    with pytest.raises(ValueError, match='import cycle'):
        C.import_closures(plan)


def test_a_statement_or_renamed_piece_of_an_iff_alias_is_the_implication_written_out():
    # q904 (2026-12-27): `alias ⟨Standard.limited, Limited.standard⟩ := standard_iff_limited`, its second name a
    # published statement: gen stopped after hours with "no value to replace by sorry".
    alias = 'alias ⟨Standard.limited, Limited.standard⟩ := standard_iff_limited'
    thm = 'theorem standard_iff_limited (h : A ↔ B) : Standard x ↔ Limited x '
    f = C.iff_alias_theorem
    assert f(alias, thm, 'Limited.standard', 'standard_s2', True) == \
        'theorem Limited.standard_s2 (h : A ↔ B) : (Limited x) → (Standard x) := by\n  sorry'
    out = f(alias, thm, 'Standard.limited', 'limited_oai', False)
    assert out.startswith('theorem Standard.limited_oai (h : A ↔ B) : (Standard x) → (Limited x) := by')
    assert 'standard_iff_limited' in out and '.1' in out and 'sorry' not in out
    # a statement that is no plain iff, or a name the alias does not give, is refused
    assert f(alias, 'theorem standard_iff_limited : ∀ x, P x ↔ Q x ', 'Limited.standard', 's', True) is None
    assert f(alias, 'theorem standard_iff_limited : P → Q ', 'Limited.standard', 's', True) is None
    assert f(alias, thm, 'Limited.other', 's', True) is None


# ---------------------------------------------------------------- a text's own `_name` (q685 2026-12-28)

def test_decl_graph_keeps_names_the_text_starts_with_an_underscore():
    # `theorem _goodI`: internal by its name only; it has a declaration range, `C'._proof_1` has none
    g = C.Graph.load(os.path.join(HERE, 'lean_fixtures', 'cmds_modu', 'decl_graph.jsonl'),
                     os.path.join(HERE, 'lean_fixtures', 'cmds_modu'))
    assert 'CM.Diag._goodI' in g.nodes and 'CM.Diag._goodI' in g.nodes["CM.Diag.C'"].deps
    assert not any(re.search(r'\._(proof|simp|sunfold)', n) for n in g.nodes)


def test_decl_graph_drops_auxiliaries_that_have_a_declaration_range():
    # `to_additive` and `to_dual` give their copies of Lean's auxiliaries the range of the copied name:
    # `nsmul_zero._f`, `na._f` (`na` is as wide as `_f`), `botWitness._proof_1`. Only what the text writes stays.
    root = os.path.join(HERE, 'lean_fixtures', 'cmds_rec')
    names = [json.loads(l)['n'] for l in open(os.path.join(root, 'decl_graph.jsonl'), encoding='utf-8')
             if '"n":' in l]
    assert {'CR.nsmul_zero', 'CR.na', 'CR.botWitness', 'CR.half', 'CR.total'} <= set(names)
    assert sorted(n for n in names if re.search(r'(^|\.)_', n)) == [
        'CR.Sub._total_one', 'CR._one_mul_twice', 'CR._zero_add_twice']


@pytest.mark.lean
@pytest.mark.parametrize('fixture', ['cmds_modu', 'cmds_rec'])
def test_decl_graph_reproduces_the_underscore_recordings(fixture, tmp_path):
    src = os.path.join(HERE, 'lean_fixtures', fixture)
    C.record_fixture(src, 'CmdDev', ['CmdDev.V'], str(tmp_path / 'olean'), str(tmp_path / 'rec'))
    new, old = (open(os.path.join(d, 'decl_graph.jsonl'), encoding='utf-8').read() for d in (tmp_path / 'rec', src))
    assert new == old


# ---- local notations before the `variable` lines they name, under `set_option hygiene false` (q685) ----

HN = 'CD.HygNote.'


def _hygnote_plan(g):
    p = C.make_plan(g, [HN + x for x in ('lateSum_eq', 'lateSum_le', 'lateFun_app', 'lateWid_pos', 'lateCap_pos', 'lateBox_eq',
                                         'cap_eq', 'wid_eq')], budget=0.05, piece_size=10**6, bundle_budget=1e9,
                    bundle_size=10**9, cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='HN')
    assert C.check_plan(g, p) == []
    return p


def test_an_unhygienic_notation_names_the_variables_declared_after_it(g):
    # `wid` and `cap` are project constants too: read as those, lateSum needed `wid`, and lateWid_pos lost its notation
    deps = {k[len(HN):]: {d[len(HN):] for d in n.deps} for k, n in g.nodes.items() if k.startswith(HN)}
    assert deps['lateSum'] == {'pair'} and deps['lateCap'] == deps['lateWid_pos'] == deps['lateCap_pos'] == set()
    assert deps['cap'] == {'lateCap'} and deps['wid_eq'] == {'wid'} and deps['lateBox'] == {'Box'}


def test_a_hygienic_notation_is_read_where_it_stands(g):
    info = g.infos['CarveDev.HygNote']
    notes = [c for c in info.commands if c.short_kind in C.NOTATION]
    assert len(notes) == 6 and all(g.scope_vars(info, c) >= {'wid', 'room', 'cap', 'bx', 'spare', 'hroom'} for c in notes)
    after = next(c for c in info.commands if c.short_kind == 'variable')
    assert C._unhygienic(info, notes[0]) and not C._unhygienic(info, after)       # `set_option hygiene true` ends it
    plain = [c for c in g.infos['CarveDev.Mid'].commands if c.short_kind in C.NOTATION]
    assert plain and not any(C._unhygienic(g.infos['CarveDev.Mid'], c) for c in plain)


def test_unhygienic_notations_are_kept_with_their_variables_between_the_hygiene_lines(g, tmp_path):
    p = _hygnote_plan(g)
    C.generate(g, p, str(tmp_path))
    bundle, = [open(os.path.join(tmp_path, 'lib', f)).read() for f in os.listdir(tmp_path / 'lib') if f.startswith('Def_')]
    stub, piece = ({x: open(os.path.join(tmp_path, d, f % x), encoding='utf-8').read() for x in
                    ('lateSum_eq', 'lateSum_le', 'lateFun_app', 'lateWid_pos', 'lateCap_pos', 'lateBox_eq')}
                   for d, f in (('lib', 'Thm_CD_HygNote_%s.lean'), ('solutions', 'Sol_CD_HygNote_%s.lean')))
    want = {'lateSum_eq': [], 'lateSum_le': ['nWID', 'nPAIR'], 'lateFun_app': ['nFUN'], 'lateWid_pos': ['nWID'],
            'lateCap_pos': ['nCAP'], 'lateBox_eq': ['nBOX']}
    texts = [(bundle, ['nWID', 'nPAIR', 'nCAP', 'nBOX'])] + [(t[x], w) for t in (stub, piece) for x, w in want.items()]
    for t, w in texts:
        assert re.findall(r'(?m)^local notation "(\w+)"', t) == w, t
        off, on = t.index('set_option hygiene false\n'), t.index('set_option hygiene true\n')
        assert all(off < x.start() < on for x in re.finditer(r'(?m)^local notation', t)) and on < t.index('\nvariable'), t
        assert '_root_' not in t and 'nUNUSED' not in t, t
    assert 'bx : Box' in bundle and 'bx : Box' in stub['lateBox_eq']
    assert 'import' not in stub['lateWid_pos'] and 'Box' not in stub['lateWid_pos'], stub['lateWid_pos']   # nothing it does not need


@pytest.mark.lean
def test_unhygienic_notations_compile(g, tmp_path):
    _compile_in_publish_order(g, _hygnote_plan(g), tmp_path)


def test_a_derive_fintype_helper_belongs_to_the_instance_that_made_it():
    # q685 (2026-12-29): `instance : Fintype T := derive_fintype% _` adds `T.proxyTypeEquiv`, which uses
    # `instFintypeT.match_1`; owned by T for its name, it made T need its own instance: "bundle dependency cycle"
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    T, inst = 'CD.Wide', 'CD.cdLocalInst'
    m = g.consts[T]['m']
    assert g.consts[inst]['m'] == m and g.nodes[g.owner[T]].cmd < g.nodes[g.owner[inst]].cmd

    def gen(n, *uses):
        g.consts[n] = {'n': n, 'm': m, 'k': 'def', 'i': False, 'p': False, 'r': None, 's': False, 't': [], 'u': [],
                       'v': list(uses)}
    gen(inst + '.match_1', T)
    gen(T + '.proxyTypeEquiv', T, inst + '.match_1')
    gen(T + '.proxyType', T)
    gen(T + '.rec_1', T, inst + '.match_1')             # any other generated constant stays with its name
    g2 = C.Graph(g.consts, g.imports, g.ext_ns, g.infos)
    n = T + '.proxyTypeEquiv'
    assert g2.owner[n] == g2.owner[inst]
    assert n in g2.nodes[g2.owner[inst]].names and n not in g2.nodes[g2.owner[T]].names
    assert g2.owner[T + '.proxyType'] == g2.owner[T + '.rec_1'] == g2.owner[T]
    del g.consts[T + '.rec_1']
    g2 = C.Graph(g.consts, g.imports, g.ext_ns, g.infos)
    assert g2.owner[inst] not in g2.nodes[g2.owner[T]].deps
    assert g2.owner[T] in g2.nodes[g2.owner[inst]].deps


# ---- constants an `attribute [...]` line declares (q685) ----

COPY = os.path.join(HERE, 'lean_fixtures', 'cmds_copy')


def _copy_plan(apart, more=()):
    """The CmdDev copies in one bundle, or (`apart`) each declaration and each copy in a bundle of its own."""
    g = C.Graph.load(os.path.join(COPY, 'decl_graph.jsonl'), COPY)
    p = C.make_plan(g, ['CC.' + x for x in ('eight_eq', 'dbl_two', 'idx_snd', 'six_eq', 'p_eq', 'q_iff', 'plain_eq') + tuple(more)],
                    budget=0.05, piece_size=10**6, bundle_budget=1e9, bundle_size=10**9,
                    cost=C.size_costs(g, bytes_per_second=10000), bundle_prefix='CC')
    for b in list(p['bundles']) if apart else ():
        parts = [[k] for k in sorted(b['nodes'], key=lambda k: (g.nodes[k].module, g.nodes[k].cmd))]
        p = C.split_bundles(g, p, {b['name']}, {}, None, parts_of={b['name']: parts})
    return g, p


def test_a_copy_made_by_an_attribute_line_is_a_declaration_of_its_own():
    # q685 (2026-12-29): `attribute [to_additive C] X'` gives C the line's position; no node owned it, so its users had
    # no edge to C or X' (26 of 27 copies), and a line under `set_option … in` went into every file of its module
    g, _ = _copy_plan(False)
    assert set(g.copies.values()) == {'CC.dbl', 'CC.quad', 'CC.dbl_eq', 'CC.idx', '_private.CmdDev.A.0.CC.hid',
                                      '_private.CmdDev.A.0.CC.junk_eq'}
    for c, x in (('CC.dbl', "CC.dbl'"), ('CC.quad', "CC.quad'"), ('CC.dbl_eq', "CC.dbl_eq'"), ('CC.idx', "CC.idx'")):
        assert x in g.nodes[c].deps and c not in g.nodes[x].deps
        assert not g.nodes[c].theorem                       # never a statement: the copy of a stub's `sorry`
    assert {'CC.dbl', 'CC.quad'} <= g.nodes['CC.eight'].deps
    assert 'CC.dbl_eq' in g.nodes['CC.dbl_two'].deps        # tagged simp by its own name, used by rfl
    w = C.kernel_weights(g)
    assert w['CC.quad'] == g.nodes["CC.quad'"].size         # as dear as what it copies
    # `ext` and the like stay with their target
    assert g.owner['CC.P.ext'] == g.owner['CC.P.ext_iff'] == 'CC.P' and g.owner['CC.Q.ext_iff'] == 'CC.Q'
    assert 'CC.Q' in g.nodes['CC.q_iff'].deps


@pytest.mark.parametrize('apart', [False, True])
def test_an_attribute_line_that_declares_is_in_one_file(apart):
    g, p = _copy_plan(apart)
    assert C.check_plan(g, p) == []
    text = {b['name']: C.strip(_gen_text(g, p, b['name'])) for b in p['bundles']}
    at = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    for line, k in (('dbl]', 'CC.dbl'), ('quad]', 'CC.quad'), ('dbl_eq]', 'CC.dbl_eq'), ('idx]', 'CC.idx'),
                    ('hid]', '_private.CmdDev.A.0.CC.hid')):
        assert [n for n, t in text.items() if re.search(r'to_additive[^\]]* ' + re.escape(line), t)] == [at[k]], line
    assert (at['CC.quad'] != at["CC.quad'"]) == apart
    for s in 'PQ':
        assert [n for n, t in text.items() if re.search(r'attribute \[ext\] %s\b' % s, t)] == [at['CC.' + s]]


def test_a_file_with_only_an_attribute_line_has_no_variables():
    # q685 (2026-12-29): the copy postExecutionAt alone in its file: 174 CPU s with the module's `variable` blocks, 156 without
    g, p = _copy_plan(True)
    at = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    text = {k: C.strip(_gen_text(g, p, n)) for k, n in at.items()}
    for c in ('CC.dbl', 'CC.quad', 'CC.dbl_eq', 'CC.idx', '_private.CmdDev.A.0.CC.hid'):
        assert 'to_additive' in text[c] and not re.search(r'^\s*variable\b', text[c], re.M), c
    assert re.search(r'^variable \{M : Type\} \[Mul M\]', text["CC.dbl'"], re.M)       # a declaration keeps them
    g, p = _copy_plan(False)                                                        # so does a file with both
    assert re.search(r'^variable \{M : Type\} \[Mul M\]', ''.join(C.strip(_gen_text(g, p, b['name'])) for b in p['bundles']), re.M)


def test_a_theorem_an_attribute_line_copies_is_no_published_statement():
    # its copy's proof is the translation of the theorem's own proof term: `sorry`, if only the stub is there
    g, p = _copy_plan(True)
    at = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    assert at["CC.dbl_eq'"] != at['CC.dbl_eq'] and C.copy_sources(g, 'CC.dbl_eq') == {"CC.dbl_eq'"}
    kw = dict(budget=0.05, piece_size=10**6, bundle_budget=1e9, bundle_size=10**9, cost=C.size_costs(g), bundle_prefix='CC')
    with pytest.raises(C.CarveError, match='would copy `sorry`'):
        C.make_plan(g, ['CC.dbl_two'], ["CC.dbl_eq'"], **kw)
    q = C.make_plan(g, ["CC.dbl_eq'"], **kw)            # nothing here uses the copy
    assert C.check_plan(g, q) == []
    p['nodes'].append("CC.dbl_eq'")
    assert [x for x in C.check_plan(g, p) if 'would copy the `sorry` of its stub' in x]


HIDE = ('junk_use', 'pair_use', 'low_eq', 'fin_eq')
CP = '_private.CmdDev.A.0.CC.'


def test_a_private_theorem_a_bundle_makes_public_is_named_with_an_underscore(tmp_path):
    # q685 (2026-12-29): `goalAtIssuer'`, public because its copy has a bundle of its own, kept Lean's export of the olean
    # busy for over 1844 s; the export passes over names whose last part starts with `_`
    g, p = _copy_plan(True, HIDE)
    assert C.check_plan(g, p) == []
    ren = C.hidden_renames(g, p)
    assert ren == {CP + "junk_eq'": "_junk_eq'", CP + 'junk_eq': '_junk_eq', CP + "pair_eq'": "_pair_eq'", CP + 'pair_eq': '_pair_eq',
                   CP + "low'": "_low'", CP + 'P.x_le': '_x_le'}           # not the private defs hid', hid
    at = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    out = str(tmp_path / 'on')
    C.generate(g, p, out, keep_private_theorems=True)
    text = {k: C.strip(open(os.path.join(out, 'lib', 'Def_%s.lean' % n), encoding='utf-8').read()) for k, n in at.items()}
    assert "theorem _junk_eq' " in text[CP + "junk_eq'"]
    assert "attribute [to_additive (relevant_arg := _) _junk_eq] _junk_eq'" in text[CP + 'junk_eq']
    assert re.search(r"@\[to_additive _pair_eq\]\s*theorem _pair_eq' ", text[CP + "pair_eq'"])
    assert "theorem _low' " in text[CP + "low'"] and "attribute [simp] _low'._proof_1" in text[CP + "low'"]
    assert 'theorem P._x_le ' in text[CP + 'P.x_le'] and 'p._x_le' in text['CC.P.fin']
    use = {n: open(os.path.join(out, 'solutions', 'Sol_%s.lean' % C.slug('CC.' + n)), encoding='utf-8').read() for n in HIDE}
    assert '(_junk_eq a).trans (_junk_eq a).symm' in use['junk_use'] and '(_pair_eq a).symm.trans (_pair_eq a)' in use['pair_use']
    assert not re.search(r"(?<![\w'])(?:junk_eq|pair_eq|low|x_le)'?(?![\w'])", ''.join(list(text.values()) + list(use.values())))
    # without the option nothing is renamed, also with the graph used before; a private theorem kept private keeps its name
    C.generate(g, p, str(tmp_path / 'off'))
    assert "theorem junk_eq' " in open(str(tmp_path / 'off' / 'lib' / ('Def_%s.lean' % at[CP + "junk_eq'"]))).read()
    g2, q = _copy_plan(False, HIDE)
    kept = set().union(*(C.private_theorems_kept(g2, q, b) for b in q['bundles']))
    assert CP + 'P.x_le' in kept and not kept & set(C.hidden_renames(g2, q))
    # junk_eq' and its copy are in one bundle, but a piece names the copy, which is as private as what it copies
    assert CP + "junk_eq'" not in kept and C.hidden_renames(g2, q)[CP + 'junk_eq'] == '_junk_eq'
    g3, r = _copy_plan(False, HIDE)
    b = next(x for x in r['bundles'] if CP + 'junk_eq' in x['nodes'])
    g3.nodes['CC.junk_use'].deps.discard(CP + 'junk_eq')
    assert CP + "junk_eq'" in C.private_theorems_kept(g3, r, b) and CP + 'junk_eq' not in C.hidden_renames(g3, r)


def test_a_hidden_name_is_never_guessed(monkeypatch):
    # q685 (2026-12-29): `local notation3 "wired₁" => … (geo₁).fits` became `(geo₁)._fits`, after a private theorem `….fits`
    # of another module; Lean records nothing for a notation's body
    g, p = _copy_plan(True, HIDE)
    k = CP + 'P.x_le'
    n = g.nodes['CC.P.fin']
    info = g.infos[n.module]
    c = info.commands[n.cmd]
    real = g.reading
    monkeypatch.setattr(g, 'reading', lambda f, d, i: None if i['name'].endswith('x_le') and d is c else real(f, d, i))
    assert k in C._unread_uses(g, {k}) and k not in C.hidden_renames(g, p)       # the user's token is unread: not renamed
    g.hidden_names = {k: '_x_le'}
    car = C.Carver(g)
    toks = [dict(i, name='q.x_le') for i in c.idents if i['name'].endswith('x_le')]      # `q`: nothing the text names
    assert toks and car._rename_text(info, c, n.module, [], {k: '_x_le'}, toks) == []
    g.hidden_names = {}                                                          # another rename still is
    assert [e[2] for e in car._rename_text(info, c, n.module, [], {k: 'x_le_s2'}, toks)] == ['q.x_le_s2']


def test_hidden_names_avoid_what_exists_and_follow_a_published_bundle():
    g, p = _copy_plan(True, HIDE)
    g.pub = dict(g.pub, **{"CC._low'": ["CC._low'"]})
    g.owner["CC._low'"] = 'CC.plain'
    assert C.hidden_renames(g, p)[CP + "low'"] == "_low'_h1"
    at = {k: b['name'] for b in p['bundles'] for k in b['nodes']}
    b = at[CP + "junk_eq'"]
    q = dict(p, frozen=[b])
    old, new = "theorem junk_eq' (a : M) := rfl", "theorem _junk_eq' (a : M) := rfl"
    assert CP + "junk_eq'" not in C.hidden_renames(g, q, {b: old})      # published before this rule
    assert C.hidden_renames(g, q, {b: new})[CP + "junk_eq'"] == "_junk_eq'"


def test_check_plan_reports_a_constant_no_node_owns():
    g, p = _copy_plan(False)
    g.owner.pop('CC.quad')
    probs = C.check_plan(g, p)
    assert [x for x in probs if 'CC.eight uses CC.quad, which no declaration of the graph owns' in x], probs
    # one without a position (`x.eq_1`) is made again by Lean
    g.consts['CC.quad'] = dict(g.consts['CC.quad'], r=None)
    assert C.check_plan(g, p) == []


@pytest.mark.lean
@pytest.mark.parametrize('apart', [False, True])
def test_copies_compile_with_their_source_and_apart_from_it(apart, tmp_path):
    g, p = _copy_plan(apart)
    _compile_in_publish_order(g, p, tmp_path)


@pytest.mark.lean
@pytest.mark.parametrize('apart', [False, True])
def test_hidden_private_theorems_compile(apart, tmp_path):
    g, p = _copy_plan(apart, HIDE)
    _compile_in_publish_order(g, p, tmp_path, keep_private_theorems=True)


@pytest.mark.lean
def test_decl_graph_reproduces_the_copy_recording(tmp_path):
    C.record_fixture(COPY, 'CmdDev', ['CmdDev.B'], str(tmp_path / 'olean'), str(tmp_path / 'rec'))
    new, old = (open(os.path.join(d, 'decl_graph.jsonl'), encoding='utf-8').read() for d in (tmp_path / 'rec', COPY))
    assert new == old


def test_an_unread_name_in_an_unhygienic_notation_is_not_guessed_by_its_last_part(monkeypatch):
    # q685 (2026-12-29), DiagonalCalendarReturnedReading: `local notation "axes" => Fintype.card (Cube D)` before the
    # `variable` line of D: Lean records nothing for the body, and `Fintype.card` was taken for the project's only `….card`
    g = C.Graph.load(os.path.join(FIX, 'decl_graph.jsonl'), FIX)
    m = 'CarveDev.HygNote'
    info = g.infos[m]
    (c,) = [c for c in info.commands if c.short_kind in C.NOTATION and '"nPAIR"' in C.leanedit.text(info, c.index)]
    assert HN + 'pair' in g._source_refs(info, c, m, None)
    c.resolved = []
    c.idents = [dict(i, name='Fintype.pair') if i['name'] == 'pair' else i for i in c.idents]
    g._readings.clear()
    assert g._source_refs(info, c, m, None) == set()
    c.idents = [dict(i, name='HygNote.pair') if i['name'] == 'Fintype.pair' else i for i in c.idents]
    assert HN + 'pair' in g._source_refs(info, c, m, None)      # a name that resolves is still read from the text
    monkeypatch.setattr(C, '_unhygienic', lambda *a: False)     # the guess stays for other notations
    c.idents = [dict(i, name='Fintype.pair') if i['name'] == 'HygNote.pair' else i for i in c.idents]
    g._readings.clear()
    assert HN + 'pair' in g._source_refs(info, c, m, None)


def test_last_component_of_an_explicit_name():
    """`type_of% @f`: Lean records f at the whole of `@f`; the rename must keep the `@` (q685, `@fundedReadoutAt`)."""
    for t, want in (('@f', 'f'), ('@ f', 'f'), ('f', 'f'), ('@A.f', 'f'), ('A.f', 'f'), ('@«a.b»', '«a.b»'), ('A.«a.b»', '«a.b»')):
        b = ('xx ' + t).encode()
        i, j = C.last_component(b, 3, len(b))
        assert b[i:j].decode() == want, t


def test_a_rename_keeps_the_at_sign_of_an_explicit_name():
    # any rename, not only the private ones: Lean records `foo` at the whole of `@foo` when it is a term of its own
    from types import SimpleNamespace as NS
    text = b'abbrev S : Prop := type_of% @foo\ntheorem t : S := @foo\n'
    a = text.index(b'foo')
    b = text.index(b'foo', a + 1)
    idents = [{'role': 'ref', 'name': 'foo', 'start': k, 'end': k + 3} for k in (a, b)]
    readings = {k: C.Reading((), (k, k + 3), set(), [(k - 1, k + 3, 'R.foo')]) for k in (a, b)}
    cv = C.Carver.__new__(C.Carver)
    cv.g = NS(reading=lambda info, c, i: readings[i['start']])
    cv._rename_text = lambda *args: []
    edits = cv._rename_edits(NS(text_bytes=text), NS(idents=idents, resolved=[]), 'M', [], {'R.foo': 'foo_oai'})
    assert sorted(edits) == [(a, a + 3, 'foo_oai'), (b, b + 3, 'foo_oai')]


# ---------------------------------------------------------------- wrapped attribute lines (q685, first compile)

WR = '_private.CarveDev.WrapBase.0.CD.Wrap.hidden'


def _wrap(txt):
    return re.sub(r'\s+', ' ', re.sub(r'/-.*?-/', '', txt, flags=re.S))


def test_a_wrapped_attribute_line_loses_the_names_its_file_lacks(g):
    # q685 2026-12-30: `set_option allowUnsafeReducibility true in attribute [local irreducible] X` was never
    # dropped or trimmed, and 109 of 1,494 files named an X they did not import ("Unknown constant")
    g.left_out, g.unreached = set(), set()
    try:
        t = _wrap(carve(g, {'CD.Wrap.usesOne'}, {'CD.Wrap.one', 'CD.Wrap.two'}))
        assert 'set_option allowUnsafeReducibility true in attribute [local irreducible] one two' in t
        assert 'three' not in t and t.count('attribute [local irreducible]') == 1     # the second line goes whole
        assert sorted(n for m, _, n in g.left_out) == ['far._proof_1', 'hidden._proof_1', 'three', 'three']
        t = _wrap(carve(g, {'CD.Wrap.usesOne'}, {'CD.Wrap.one', 'CD.Wrap.three'}))
        assert 'attribute [local irreducible] one three' in t and 'two' not in t
        assert not g.unreached
    finally:
        g.left_out = g.unreached = None


def test_an_attribute_head_goes_and_its_declaration_stays(g):
    keep, have = {'CD.Wrap.headed'}, {'CD.Wrap.one', 'CD.Wrap.two'}
    t = _wrap(carve(g, keep, have))
    assert ('set_option maxRecDepth 600 in set_option allowUnsafeReducibility true in '
            'attribute [local irreducible] two in theorem headed') in t
    t = _wrap(carve(g, keep, {'CD.Wrap.one'}))
    assert 'set_option maxRecDepth 600 in set_option allowUnsafeReducibility true in theorem headed' in t
    t = _wrap(carve(g, keep, have | {'CD.Wrap.three'}))
    assert 'attribute [local irreducible] two three in theorem headed' in t


def test_an_open_private_before_an_attribute_goes(g):
    # `open private X._proof_1 from Solutions.F.M in attribute [to_additive self] X._proof_1`: "unknown module" in
    # 177 files; where X is, a bundle made it public, and where it is not the line goes
    t = _wrap(carve(g, {'CD.Wrap.usesHidden'}, {'CD.Wrap.hiddenUser', WR}))
    assert 'attribute [simp] hidden._proof_1' in t and 'open private' not in t and 'WrapBase in' not in t
    t = _wrap(carve(g, {'CD.Wrap.usesHidden'}, {'CD.Wrap.hiddenUser'}))
    assert 'hidden._proof_1' not in t and 'open private' not in t


def test_a_name_opened_from_another_namespace_is_written_in_full(g):
    # q685 2026-12-30: with the head gone the short name reads as nothing ("Unknown constant", 24 files)
    far = '_private.CarveDev.WrapBase.0.CD.WrapFar.far'
    keep, have = {'CD.Wrap.usesFar'}, {'CD.WrapFar.farUser', far}
    t = _wrap(carve(g, keep, have))
    assert 'attribute [simp] CD.WrapFar.far._proof_1' in t and 'open private' not in t
    t = _wrap(carve(g, keep, have, rename={far: '_far'}))
    assert 'attribute [simp] CD.WrapFar._far._proof_1' in t


def _clash(name, m):
    return '_private.CarveDev.%s.0.CD.WrapClash.%s' % (m, name)


def renamed(g, k, dep):
    return C.Carver(g).carve({k}, g.have_names({k, dep}), rename=g.collision_renames(), deprivatize=True)


def test_a_variable_names_a_renamed_declaration_by_its_new_name(g):
    # q685 2026-12-30: `variable (cell : (G e p).Site → C)` kept `G` where the private `G` had become `G_p2`
    ren = g.collision_renames()
    big = _clash('Big', 'WrapUse')
    t = _wrap(renamed(g, 'CD.WrapClash.usesBig', big))
    assert 'variable (n : Nat) (z : %s n)' % ren[big] in t and '(z : Big n)' not in t
    t = _wrap(carve(g, {'CD.WrapClash.usesBig'}, {big}))
    assert 'variable (n : Nat) (z : Big n)' in t


def test_an_opened_private_is_the_copy_of_its_module(g):
    # q685 2026-12-30: `open _root_.… (tile_room_p1)` in a file that has only another module's `tile_room_p0`, and
    # `local notation "room" => tile_room` after the right one
    ren = g.collision_renames()
    its, other = _clash('room', 'WrapBase'), _clash('room', 'WrapUse')
    assert ren[its] != ren[other]
    t = _wrap(renamed(g, 'CD.WrapClash.usesItsRoom', its))
    assert 'open _root_.CD.WrapClash (%s)' % ren[its] in t and '=> %s x' % ren[its] in t
    t = _wrap(renamed(g, 'CD.WrapClash.usesItsRoom', other))
    assert 'open _root_' not in t
    t = _wrap(renamed(g, 'CD.WrapClash.usesOwnRoom', other))
    assert '=> %s x' % ren[other] in t


def test_a_renamed_private_is_written_in_full_where_a_nearer_one_would_be_read(g):
    # q685 2026-12-30: `_zero_value`, opened from one module in namespace Packing.Inherited.Views, read the private
    # Packing.Inherited.zero_value of another, public in the bundle below ("Function expected")
    its, inner = _clash('deep', 'WrapBase'), '_private.CarveDev.WrapUse.0.CD.WrapClash.Inner.deep'
    keep, ren = {'CD.WrapClash.Inner.Views.usesItsDeep'}, {its: '_deep', inner: '_deep'}
    cv = lambda have, rename: _wrap(C.Carver(g).carve(keep, have, rename=rename, deprivatize=True))
    old, g._collision_renames = g.collision_renames(), dict(g.collision_renames(), **ren)
    try:
        t = cv(g.have_names(keep | {its, inner}), g.collision_renames())
        assert 'using _root_.CD.WrapClash._deep n' in t
        assert 'using _deep n' in cv(g.have_names(keep | {its}), g.collision_renames())       # nothing nearer: as it was
    finally:
        g._collision_renames = old
    # the same with the plain names, both public now
    t = cv(g.have_names(keep | {its, inner}), {})
    assert 'using _root_.CD.WrapClash.deep n' in t
    assert 'using deep n' in cv(g.have_names(keep | {its}), {})


def test_a_variable_goes_when_only_another_modules_private_of_its_name_is_here(g):
    # q685 2026-12-30: `variable (cell : (G_p5 …).Site → C)` stayed in a file that had other modules' `G`, not that one
    big, other = _clash('Big', 'WrapUse'), _clash('Big', 'WrapBase')
    ren = g.collision_renames()
    keep = {'CD.WrapClash.usesOwnRoom'}
    have = g.have_names(keep | {_clash('room', 'WrapUse')})
    t = _wrap(C.Carver(g).carve(keep, have | g.have_names({other}), rename=ren, deprivatize=True))
    assert ren[big] not in t and 'variable (n : Nat)' in t
    assert 'variable (n : Nat) (z : %s n)' % ren[big] in _wrap(
        C.Carver(g).carve(keep, have | g.have_names({big}), rename=ren, deprivatize=True))


def test_a_variable_held_for_a_notation_goes_when_the_file_lacks_what_it_names(g):
    # q685 2026-12-30: the notation's own `c` held `(builders : ∀ c a, (F c a).Builders …)` in a file without Builders
    keep = {'CD.WrapHeld.usesSums'}
    t = _wrap(carve(g, keep, {'CD.WrapFar.farUser'}))
    assert 'farUser' in t and 'upTwice' in t and 'usesSums' in t
    t = _wrap(carve(g, keep, set()))
    assert 'farUser' not in t and 'upTwice' not in t and 'variable (n : Nat)' in t and '"sums"' in t


def test_a_field_without_a_record_is_never_gone_by_its_text(monkeypatch):
    # q685 2026-12-30: `local notation3 "code₁" => ((compiled).machine.nativeCode …)` went, since some `….machine` was not in the
    # file, and `input₁`, written with it, stayed
    from types import SimpleNamespace as S
    text = b'local notation "code" => ((compiled).machine.nativeCode x)\nlocal notation "other" => machine.nativeCode x\n'
    monkeypatch.setattr(C, '_included_variable', lambda *a: False)
    info = S(text_bytes=text)
    cv = C.Carver(S(infos={'M': info}, reading=lambda *a: None, resolve_lean=lambda *a: ['CD.Aux.machine'], note_fallback=lambda *a: None))
    i, j = text.index(b'machine'), text.rindex(b'machine')
    gone = lambda at: cv._gone('machine.nativeCode', S(namespace='CD'), 'M', set(), [], idn={'name': 'machine.nativeCode', 'start': at, 'end': at + 18})
    assert not gone(i) and gone(j)


def test_a_private_theorem_that_stays_private_gets_no_alias(g, monkeypatch):
    # q685 2026-12-30: `open _root_.… (passed_counters)` in a file that imports the bundle keeping it private
    its = _clash('room', 'WrapBase')
    monkeypatch.setattr(g, 'kept_private', {its}, raising=False)
    assert 'open _root_' not in _wrap(renamed(g, 'CD.WrapClash.usesItsRoom', its))


def test_a_local_notation_is_used_only_where_all_its_tokens_stand(g):
    # `"bt(" x ", " u ")"` counted as used wherever a `)` stood, and held `variable (… BootedPinStart …)` in a file
    # without BootedPinStart
    t = carve(g, {'CD.Wrap.plain'}, set())
    assert 'theorem plain' in t and '"bt("' not in t and '"st("' not in t and 'three' not in t
    t = carve(g, {'CD.Wrap.noted'}, set())
    assert '"st("' in t and '"bt("' not in t


def test_a_dropped_notation_takes_only_the_variables_written_with_it(g):
    # q685 2026-12-30, found by a sample of generated files: once unused notations like `"bt(" x ", " u ")"` were
    # dropped, every `variable` group with a `)` in it went too ("Unknown identifier `x`")
    t = carve(g, {'CD.Wrap.bounded'}, {'CD.Wrap.one'})
    assert 'variable (m : Fin (one + 4))' in t and '"su("' not in t and 'variable (q' not in t
    t = carve(g, {'CD.Wrap.written'}, {'CD.Wrap.one'})          # one that is written with it keeps it
    assert '"sv("' in t and 'variable (q : sv(one; 0) = 1)' in t and 'include q' in t


def test_generate_reports_names_left_out_and_out_of_reach(g, tmp_path, monkeypatch):
    p = C.make_plan(g, ['CD.Wrap.usesOne'], cost=C.size_costs(g), bundle_prefix='WR')
    r = C.generate(g, p, str(tmp_path / 'a'))
    assert r['unreached'] == [] and g.left_out is None and g.unreached is None
    assert (_clash('room', 'WrapUse'), 'CD.WrapClash.room_p1') in r['renamed']
    assert {(m, n) for _, m, _, n in r['left_out']} == {('CarveDev.Wrap', n) for n in ('two', 'three', 'hidden._proof_1', 'far._proof_1')}
    assert {f for f, *_ in r['left_out']} <= {os.path.basename(x) for x in r['files']}
    # the check does not lean on the edits: with them switched off it finds what they would have cut
    monkeypatch.setattr(C, '_wrapped_attribute', lambda info, c: None)
    r = C.generate(g, p, str(tmp_path / 'b'))
    assert {(m, n) for _, m, _, n in r['unreached']} >= {('CarveDev.Wrap', 'two'), ('CarveDev.Wrap', 'three')}


@pytest.mark.lean
def test_wrapped_attribute_lines_compile(g, tmp_path):
    for i, t in enumerate(['CD.Wrap.usesOne', 'CD.Wrap.headed', 'CD.Wrap.usesHidden', 'CD.Wrap.usesFar', 'CD.Wrap.plain', 'CD.Wrap.noted',
                           'CD.Wrap.bounded', 'CD.Wrap.written', 'CD.WrapClash.usesBig', 'CD.WrapClash.usesOwnRoom',
                           'CD.WrapClash.usesItsRoom', 'CD.WrapClash.Inner.Views.usesItsDeep', 'CD.WrapHeld.usesSums']):
        (tmp_path / str(i)).mkdir()
        _compile_in_publish_order(g, C.make_plan(g, [t], cost=C.size_costs(g), bundle_prefix='WR%d' % i), tmp_path / str(i))


def test_gen_writes_the_names_left_out_and_out_of_reach(tmp_path, capsys):
    import importlib.util
    path = os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py')
    spec = importlib.util.spec_from_file_location('carve_cli_names', path)
    cli = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cli)
    part = {k: [] for k in ('files', 'over_cap', 'patches_frozen', 'stale_repairs', 'frozen_drift', 'long_lines_left', 'patches_unused')}
    a = dict(part, sizes={}, left_out=[('Def_A.lean', 'M', 3, 'x')], unreached=[])
    b = dict(part, sizes={}, left_out=[], unreached=[('Def_B.lean', 'M', 4, 'y')], renamed=[['_private.M.0.N.x', 'N.x_p0']])
    r = cli._merge_gen([a, b, dict(part, sizes={})], ())          # the last from a journal written before
    cli.report_names(r, str(tmp_path))
    assert (tmp_path / 'left_out.tsv').read_text() == 'Def_A.lean\tM\t3\tx\n'
    assert (tmp_path / 'renamed.tsv').read_text() == '_private.M.0.N.x\tN.x_p0\n'
    assert (tmp_path / 'unreached.tsv').read_text() == 'Def_B.lean\tM\t4\ty\n'
    out = capsys.readouterr().out
    assert '1 names dropped' in out and 'Def_B.lean: M:4 y' in out
    (tmp_path / 'left_out.tsv').unlink()
    cli.report_names(r, str(tmp_path), names={'A'})               # a partial gen leaves the full lists alone
    assert not (tmp_path / 'left_out.tsv').exists()
