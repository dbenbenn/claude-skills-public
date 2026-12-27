"""The compact forms behind a carve's speed and memory (2026-12-24) give what the plain ones gave."""
import random
from types import SimpleNamespace as NS

from p2mlib import carve as C
from p2mlib import leaninfo as L
from p2mlib import leantext as T


def _graph(rng):
    """Modules M0..M5, each importing some earlier ones, with random declarations."""
    mods = ['M%d' % i for i in range(6)]
    mask = {}
    for i, m in enumerate(mods):
        mask[m] = 1 << i
        for d in mods[:i]:
            if rng.random() < .5:
                mask[m] |= mask[d]
    nodes = {}
    for i, m in enumerate(mods):
        for c in range(rng.randint(1, 8)):
            seen = [k for k, nd in nodes.items() if mask[m] >> mods.index(nd.module) & 1]
            deps = set(rng.sample(seen, min(len(seen), rng.randint(0, 3))))
            nodes['%s.d%d' % (m, c)] = NS(module=m, cmd=c, deps=deps, sig={d for d in deps if rng.random() < .7},
                                          attributed=rng.random() < .6, instance=rng.random() < .2, size=1)
    if rng.random() < .5:                       # a repaired or stated graph may point forward
        a, b = rng.choice(list(nodes)), rng.choice(list(nodes))
        nodes[a].deps = nodes[a].deps | {b}
    return NS(nodes=nodes, closure_mask=mask, mod_index={m: i for i, m in enumerate(mods)}, quiet_private=set)


def _plain(g, keys, B):
    def needs(a):
        seen, todo = set(), [a]
        while todo:
            for d in g.nodes[todo.pop()].deps:
                if d in B and d not in seen:
                    seen.add(d)
                    todo.append(d)
        return seen
    out = {}
    for k in keys:
        nd = g.nodes[k]
        got = set()
        for a in B:
            x = g.nodes[a]
            if (a == k or not x.attributed or x.instance or a in nd.deps or not x.sig & (nd.deps | nd.sig)
                    or not g.closure_mask[nd.module] >> g.mod_index[x.module] & 1
                    or x.module == nd.module and x.cmd >= nd.cmd or k in needs(a)):
                continue
            got.add(a)
        if got:
            out[k] = got
    return out


def test_implicit_deps_is_the_plain_definition():
    rng, pairs = random.Random(1), 0
    for _ in range(400):
        g = _graph(rng)
        B = set(rng.sample(sorted(g.nodes), rng.randint(1, len(g.nodes))))
        for keys in (B, rng.sample(sorted(g.nodes), min(3, len(g.nodes)))):
            got, want = C.implicit_deps(g, keys, B), _plain(g, keys, B)
            assert dict(got) == want
            assert list(got) == list(want)                    # in the order of keys
            pairs += sum(map(len, want.values()))
    assert pairs > 1000


def test_implicit_answer_can_drop_a_key_and_hands_out_its_own_sets():
    x = C._Implicit(['a', 'b', 'c'], {'k': 0b101, 'l': 0b010})
    assert x['k'] == {'a', 'c'} and x.get('none', set()) == set() and len(x) == 2
    x['k'].add('z')
    assert x['k'] == {'a', 'c'}
    x.drop('k')
    x.drop('k')
    assert dict(x) == {'l': {'b'}}


def test_packed_deps_reads_as_the_sorted_list():
    g = NS(nodes={'a': NS(deps={'c', 'b', 'a', 'out'}), 'b': NS(deps=set()), 'c': NS(deps={'b'})})
    read = C._packed_deps(g, ['a', 'c'], {'a', 'b', 'c'}, {'c': {'a'}})
    assert read('a') == ['b', 'c'] and read('c') == ['a', 'b'] and read('elsewhere') == []


def test_packed_command_fields(monkeypatch):
    def cmd(i, **kw):
        c = L.Command.__new__(L.Command)
        c.idents, c.resolved = kw.get('idents'), kw.get('resolved')
        return c
    ids = [{'name': 'x', 'start': 0, 'end': 1, 'role': 'ref'}] * 3
    c = cmd(0, idents=ids, resolved=[[0, 1, 'X.x'], [2, 3, 'X.y', 'b']])
    assert c.idents == ids and c.resolved == [[0, 1, 'X.x'], [2, 3, 'X.y', 'b']]
    assert cmd(1).idents is None and cmd(1, idents=[]).idents == []        # `not recorded` is not `none`
    c.idents = ids[:1]                                                     # replaced: the old one is not served
    assert c.idents == ids[:1]
    monkeypatch.setattr(L._Packed, 'KEEP', 5)
    many = [cmd(i, idents=[dict(ids[0], start=i)] * 3) for i in range(50)]
    assert [m.idents[0]['start'] for m in many] == list(range(50))
    assert [m.idents[0]['start'] for m in many] == list(range(50))         # unpacked again after leaving the memory
    assert len(L._Packed.live) <= 3


def test_strip_skips_ahead_without_changing_what_it_reads():
    assert T.strip("a-b -- c\nx' '-' r\"--\" /- a /- b -/ c -/ «--» \"-- \\\" /-\" d") == \
        "a-b \nx' '-' r\"--\"  «--» \"-- \\\" /-\" d\n"
    assert T.strip('for r in xs/2\n') == 'for r in xs/2\n'
    try:
        T.strip('a\n/- /- -/')
    except ValueError as e:
        assert 'line 2' in str(e)
    else:
        raise AssertionError('an unclosed comment passed')


def test_a_statement_the_piece_does_not_import_supports_no_extra_root():
    # q895 (ShaAV): size_warp (simp) is a statement of its own, pair_warp (simp) uses it. extra_roots added both
    # and the caller dropped the statement: "piece ...: pair_warp needs size_warp, neither kept, imported nor in its bundles"
    N = lambda deps, simp=False: NS(module='M', cmd=0 if simp else 1, deps=set(deps), sig=set(), attributed=simp, instance=False, size=1)
    nodes = {'use': N([]), 'use2': N(['size_warp']), 'size_warp': N([], True), 'pair_warp': N(['size_warp'], True),
             'free': N([], True)}
    g = NS(nodes=nodes, closure_mask={'M': 1}, mod_index={'M': 0}, owner={}, theorem_of={}, quiet_private=set)
    g.extra_roots = lambda *a, **k: C.Graph.extra_roots(g, *a, **k)
    assert g.extra_roots({'use'}, set()) == {'size_warp', 'pair_warp', 'free'}
    assert g.extra_roots({'use'}, set(), skip={'size_warp'}) == {'free'}
    assert g.extra_roots({'use'}, {'size_warp'}, skip={'size_warp'}) == {'pair_warp', 'free'}     # imported: present
    plan = {'bundles': [], 'nodes': ['use', 'use2', 'size_warp']}
    kit = C._PieceKit(g, plan, {}, chunker='budget')
    assert kit.record('use')['keep'] == ['free', 'use']
    assert kit.record('use2')['keep'] == ['free', 'pair_warp', 'use2'] and kit.record('use2')['imports'] == ['size_warp']


def test_a_big_graph_is_built_once_and_read_back_whole(tmp_path, monkeypatch):
    # q895 (5,642 modules): each pipeline step spent 14 to 24 minutes building the same graph again
    import os
    import shutil
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    dev = tmp_path / 'dev'
    shutil.copytree(fix, dev)
    monkeypatch.setattr(C, 'GRAPH_FOLDER', str(tmp_path / 'graphs'))
    built = []
    plain = C.Graph._build_deps
    monkeypatch.setattr(C.Graph, '_build_deps', lambda self: (built.append(1), plain(self))[1])

    def load():
        built.clear()
        return C.Graph.load(str(dev / 'decl_graph.jsonl'), str(dev)), len(built)
    small, n = load()
    assert n == 1 and not os.path.exists(tmp_path / 'graphs')               # a small graph is not kept
    monkeypatch.setattr(C, 'GRAPH_MODULES', 1)
    (first, n1), (second, n2) = load(), load()
    assert (n1, n2) == (1, 0)
    for g in (first, second):
        assert g.nodes == small.nodes and g.fallbacks == small.fallbacks and g.closure_mask == small.closure_mask
        assert g.consts == small.consts
        for m, info in small.infos.items():
            assert [(c, c.idents, c.resolved) for c in g.infos[m].commands] == \
                [(c, c.idents, c.resolved) for c in info.commands]
    plan = [C.make_plan(g, ['CD.main'], budget=30) for g in (small, second)]
    assert plan[0] == plan[1]
    rec = next((dev / 'CarveDev').glob('*.info.json'))                      # a changed record: built again
    rec.write_text(rec.read_text() + ' ')
    assert load()[1] == 1 and load()[1] == 0
    for x in (tmp_path / 'graphs').iterdir():                               # and so is a damaged file
        x.write_bytes(b'x')
    assert load()[1] == 1
    assert len(list((tmp_path / 'graphs').iterdir())) <= C.GRAPHS_KEPT
    monkeypatch.setattr(C, 'mem_available', lambda: 0)                      # no room to write one: still a graph
    rec.write_text(rec.read_text() + ' ')
    assert load()[1] == 1 and load()[1] == 1


def test_reduce_shares_its_reachability_and_drops_what_the_sets_dropped():
    # q895: _reduce was 85% of a plan of 1,600 bundles, each call walking the import graph again with sets
    def plain(imports, ks):
        out = set(ks)
        for k in ks:
            seen, todo = set(), list(imports[k])
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo += imports[x]
            out -= seen
        return out
    rng = random.Random(3)
    for _ in range(200):
        n = rng.randint(1, 25)
        imports = [set(rng.sample(range(j), rng.randint(0, min(j, 4)))) for j in range(n)]
        reach = {}
        for _ in range(5):
            ks = set(rng.sample(range(n), rng.randint(0, n)))
            assert C._reduce(imports, ks) == C._reduce(imports, ks, reach) == plain(imports, ks)

    class Counted(list):
        reads = 0

        def __getitem__(self, i):
            Counted.reads += 1
            return list.__getitem__(self, i)
    imports, reach = Counted([set(range(j)) for j in range(40)]), {}
    for j in range(40):
        C._reduce(imports, {j}, reach)
    assert Counted.reads == 40                  # each bundle's imports read once, not once per call


def test_binder_entries_are_found_by_place():
    # q895: every identifier looked through all the binders of its command, 57% of `gen`
    rng = random.Random(5)
    for _ in range(50):
        rows, at = [], 0
        for k in range(200):
            at += rng.randint(0, 6)
            rows.append((at, at + rng.randint(1, 8), 'n%d' % k) + (('b',) if rng.random() < .6 else ()))
        rng.shuffle(rows)
        c = NS(resolved=rows)
        got = [C.Carver._binder_entries(None, None, c, {'start': a, 'end': a + w}, NS(binder=False))
               for a in range(0, at, 3) for w in (1, 5, 20)]
        want = [[x[:3] for x in rows if len(x) > 3 and a - 1 <= x[0] and x[1] <= a + w and x[1] > a]
                for a in range(0, at, 3) for w in (1, 5, 20)]
        assert got == want
    c = NS(resolved=[(10 * k, 10 * k + 3, 'n', 'b') for k in range(5000)])
    C.Carver._binder_entries(None, None, c, {'start': 0, 'end': 3}, NS(binder=False))
    kept = c.__dict__['_carve_binders']
    assert C.Carver._binder_entries(None, None, c, {'start': 20000, 'end': 20003}, NS(binder=False)) == [(20000, 20003, 'n')]
    assert len(kept) == 2 and kept[0] == sorted(kept[0])                # start places, for bisect
    assert C.Carver._binder_entries(None, None, c, {'start': 0, 'end': 3}, NS(binder=True)) == []


def test_an_instance_declared_after_the_kept_declarations_is_no_extra_root():
    # q900 (EllipticRH): a 160 kB instance declared after the theorem `menu` in its module came into menu's piece,
    # which grew to 1.11 MB (over 1 MiB); the proof was elaborated before the instance existed
    N = lambda m, cmd, inst=False: NS(module=m, cmd=cmd, deps=set(), sig=set(), attributed=False, instance=inst, size=1)
    nodes = {'before': N('M', 0, True), 'menu': N('M', 1), 'after': N('M', 2, True), 'use': N('L', 0), 'other': N('K', 0, True)}
    g = NS(nodes=nodes, closure_mask={'M': 1, 'L': 3, 'K': 4}, mod_index={'M': 0, 'L': 1, 'K': 2}, quiet_private=set)
    roots = lambda *a: C.Graph.extra_roots(g, *a, before=True)
    assert roots({'menu'}, set()) == {'before'}
    assert roots({'menu', 'use'}, set()) == {'before', 'after'}      # a module importing M sees all of it


def test_declaration_graph_shares_its_names(tmp_path):
    """A name used by many declarations is one string, not one per use: q897's 4.3 GB graph, read
    without sharing, was a large part of an 84 GB process that was killed for memory."""
    import json
    f = tmp_path / 'g.jsonl'
    f.write_text('\n'.join(json.dumps(x) for x in [
        {'n': 'A.a', 'm': 'M', 'k': 'theorem', 't': ['A.b'], 'v': ['A.c'], 'r': [1, 0, 2, 0], 'i': False},
        {'n': 'A.b', 'm': 'M', 'k': 'theorem', 't': [], 'v': ['A.c'], 'r': None, 'i': False}]))
    consts, _, _ = C.load_decl_graph(str(f))
    a, b = consts['A.a'], consts['A.b']
    assert a['t'] == ['A.b'] and a['v'] == ['A.c'] and a['r'] == [1, 0, 2, 0]
    assert a['v'][0] is b['v'][0] and a['t'][0] is b['n'] and a['m'] is b['m'] and a['k'] is b['k']


def test_reading_the_modules_keeps_no_reading(monkeypatch):
    """`carve.py graph` reads the modules only to fill the cache; the graph loads them afterwards. It held every
    reading in its futures while the graph loaded each one again: 53 GB for q897's 14157 modules."""
    import gc
    import weakref
    alive = []

    class Reading:
        pass

    def read(src, m, *a, **k):
        r = Reading()
        alive.append(weakref.ref(r))
        return r
    monkeypatch.setattr(C, 'module_info', read)
    monkeypatch.setattr(C, 'module_info_cached', lambda src, m, *a, **k: m == 'M3')
    said, most = [], [0]

    def say(line):
        said.append(line)
        gc.collect()
        most[0] = max(most[0], sum(r() is not None for r in alive))
    C.read_modules('src', ['M%d' % i for i in range(20)], 2, say)
    assert len(said) == 20 and said[-1].startswith('LeanInfo 20/20 ')
    assert len(alive) == 19                         # M3 is in the cache: not even parsed
    assert most[0] <= 3


def test_equal_scopes_of_a_module_are_one_object():
    """The `open`s and enclosing sections of a module's commands are mostly equal: kept once each."""
    p = {'line': 1, 'col': 0, 'byte': 0}
    c = lambda: {'kind': 'k', 'start': p, 'end': p, 'namespace': 'N', 'opens': ['A.' + 'B', 'C'], 'attrs': [],
                 'names': [], 'context': [{'opener': 'namespace N', 'cmds': ['open A']}]}
    i = L.parse({'file': 'f', 'mode': 'parse', 'messages': [], 'commands': [c(), c()]})
    a, b = i.commands
    assert a.opens == ['A.B', 'C'] and a.opens is b.opens
    assert a.context == [('namespace N', ['open A'])] and a.context is b.context


def test_planning_keeps_no_closure_per_theorem():
    """The greedy pass kept the whole closure of every theorem it passed, of which only the size counts: 104 GB for
    q897's graph, whose hoisted helpers make chains of thousands of private lemmas."""
    import copy
    import dataclasses
    import os
    import tracemalloc
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    g.nodes = dict(g.nodes)
    top, last = g.nodes['CD.main'], None
    for i in range(2000):
        n = 'CD.link%04d' % i
        d = {last} if last else set()
        g.nodes[n] = dataclasses.replace(top, key=n, names=[n], private=True, attributed=False, term=set(d), tdeps=set(),
                                         sdeps=set(), ndeps=set(), ideps=set(), sig=set(), deps=d, size=10)
        last = n
    g.nodes['CD.main'] = dataclasses.replace(top, deps=top.deps | {last})
    cost = dict.fromkeys(g.nodes, 0.001)
    tracemalloc.start()
    try:
        P = C.make_plan(g, ['CD.main'], budget=30, piece_size=10**6, cost=cost)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert len(P['pieces']['CD.main']['keep']) >= 2001
    assert peak < 30e6, peak


def test_a_plan_made_again_after_a_spill_does_not_nest(monkeypatch):
    """`local_defs` makes the plan again when an oversized piece hands definitions to the bundles. The new round ran
    inside the old one, so every round's sets stayed in memory: q897's plan was killed at 62 GB."""
    import copy
    import os
    import sys
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    g.nodes = dict(g.nodes)
    h0 = '_private.CarveDev.LocDef.0.CD.LocDef.h0'
    monkeypatch.setattr(g.nodes[h0], 'size', 10**6)
    depth = []

    def rounds():
        f, n = sys._getframe(2), 0
        while f:
            n += 'fz_chunks' in f.f_code.co_varnames + f.f_code.co_cellvars
            f = f.f_back
        return n
    closure = C.Graph.closure
    monkeypatch.setattr(C.Graph, 'closure', lambda self, *a, **k: (depth.append(rounds()), closure(self, *a, **k))[1])
    p = C.make_plan(g, ['CD.LocDef.useLoc', 'CD.LocDef.usePub'], budget=10**6, piece_size=10**6 + 20, bundle_budget=10,
                    bundle_size=10**6, cost=C.size_costs(g), bundle_prefix='LD', local_defs=True, promote_private=True)
    assert h0 in p['nodes']
    assert max(depth) == 1


def test_extra_roots_reads_the_whole_graph_once():
    """Planning asks for a piece's silent instances and simp lemmas once per piece, and each time went through every
    node (q897: 1.5 million) to find the instances and attributed ones."""
    import copy
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    scans = [0]

    class Counted(dict):
        def items(self):
            scans[0] += 1
            return dict.items(self)
    g.nodes = Counted(g.nodes)
    keep = {'CD.main'}
    first = g.extra_roots(keep, set(g.nodes))
    for _ in range(5):
        assert g.extra_roots(keep, set(g.nodes)) == first
    assert scans[0] <= 1


def test_the_implicit_index_leaves_out_quiet_definitions():
    """A private definition whose only attribute is `@[reducible]` is never used without a term naming it. q897's port
    has 1.08 million of them among 1.11 million attributed declarations: the index's bit masks took 25 GB."""
    import copy
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    e0 = '_private.CarveDev.LocDef.0.CD.LocDef.e0'
    assert g.nodes[e0].attributed and e0 in g.quiet_private()
    names = C._implicit_index(g)[0]
    assert e0 not in names and names
    assert set(names) == {k for k, n in g.nodes.items() if n.attributed and not n.instance} - g.quiet_private()


def _plain_spill(cands, roots, out, kids, bad, piece, size):
    """What _best_spill computes, by two walks per candidate."""
    def walk(xs, nxt):
        seen, todo = set(), list(xs)
        while todo:
            y = todo.pop()
            if y not in seen:
                seen.add(y)
                todo += nxt(y)
        return seen
    w, best = lambda ks: sum(size[k] for k in ks), None
    for x, theorem in cands:
        need = walk(roots(x), out)
        if not need or any(bad(y) for y in need):
            continue
        gain = w((walk([x], kids) | need) & piece) - (w(need) if theorem else 0)
        gain *= 4 if theorem else 1
        if best is None or gain > best[0]:
            best = (gain, need)
    return best[1] if best and best[0] > 0 else None


def test_the_best_spill_is_the_plain_definition():
    rng, found = random.Random(3), 0
    for _ in range(500):
        n = rng.randint(1, 40)
        deps = {i: set(rng.sample(range(i), min(i, rng.randint(0, 3)))) for i in range(n)}
        size = {i: rng.randint(1, 50) for i in range(n)}
        thm = {i: rng.random() < .5 for i in range(n)}
        marked = {i for i in range(n) if rng.random() < .1}
        kids = {i: [d for d in deps[i] if d not in marked] for i in range(n)}
        piece, todo = set(), [n - 1]
        while todo:
            y = todo.pop()
            if y not in piece:
                piece.add(y)
                todo += kids[y]
        roots = {i: [d for d in deps[i] if rng.random() < .6] if thm[i] else [i] for i in range(n)}
        cands = [(x, thm[x]) for x in sorted(piece) if x != n - 1]
        args = (cands, roots.__getitem__, deps.__getitem__, kids.__getitem__, marked.__contains__, piece, size)
        got = C._best_spill(cands, roots.__getitem__, deps.__getitem__, kids.__getitem__, marked.__contains__, piece,
                            size.__getitem__)
        assert got == _plain_spill(*args)
        found += got is not None
    assert found > 100


def test_the_best_spill_walks_an_oversized_piece_once():
    """q897's plan spent its time here: two closures walked per lemma of a piece of thousands of declarations."""
    n, calls = 1500, [0]

    def deps(i):
        calls[0] += 1
        return [i - 1] if i else []
    got = C._best_spill([(x, False) for x in range(n)], lambda x: [x], deps, deps, lambda y: False, set(range(n)), lambda y: 1)
    assert got == set(range(n)) and calls[0] <= 4 * n


def test_the_best_spill_ends_on_a_graph_with_a_cycle():
    deps = {'a': ['a', 'b'], 'b': ['c'], 'c': ['b'], 'n': ['a']}
    got = C._best_spill([('a', False)], lambda x: [x], deps.__getitem__, deps.__getitem__, lambda y: False,
                        {'n', 'a', 'b', 'c'}, lambda y: 1)
    assert got == {'a', 'b', 'c'}


def test_a_spilled_definition_may_mention_a_forced_statement():
    """A bundle can import a target or forced statement, so a local definition mentioning one may leave an oversized
    piece. It was refused: q897's pieces of 2.8 MB, 2.3 MB of it such definitions, could not be split at all."""
    import copy
    import dataclasses
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    g.nodes = dict(g.nodes)
    P = '_private.CarveDev.LocDef.0.CD.LocDef.'
    pub = 'CD.LocDef.usePub'
    g.nodes[P + 'e1'] = dataclasses.replace(g.nodes[P + 'e1'], deps=g.nodes[P + 'e1'].deps | {pub}, size=10**6)
    g._quiet = None
    kw = dict(budget=10**6, piece_size=10**6 + 20, bundle_budget=10, bundle_size=2 * 10**6, cost=C.size_costs(g),
              bundle_prefix='LD', local_defs=True, promote_private=True)
    p = C.make_plan(g, ['CD.LocDef.useLoc'], [pub], **kw)
    (b,) = [b for b in p['bundles'] if P + 'e1' in b['nodes']]
    assert p['over'] == [] and b['statements'] == [pub]
    assert C.check_plan(g, p) == []


def _spill_through_a_promoted_lemma(proof_size):
    """useLoc's piece is over the cap by e1, a local definition mentioning the lemma `small`, itself promoted."""
    import copy
    import dataclasses
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    g.nodes, g._quiet = dict(g.nodes), None
    P, small, own = '_private.CarveDev.LocDef.0.CD.LocDef.', 'CD.LocDef.usePub', 'CD.LocDef.useLoc'
    g.nodes[P + 'e1'] = dataclasses.replace(g.nodes[P + 'e1'], deps=g.nodes[P + 'e1'].deps | {small}, size=10**6)
    g.nodes[small] = dataclasses.replace(g.nodes[small], size=proof_size)
    p = C.make_plan(g, [own], budget=10**6, piece_size=10**6 + 20, bundle_budget=10, bundle_size=2 * 10**6,
                    cost=C.size_costs(g), bundle_prefix='LD', local_defs=True, promote_private=True)
    return g, p, P + 'e1', small


def test_a_spilled_definition_takes_a_small_promoted_lemma_along():
    """q897: 100 hoisted lemmas of 2-6 KB, each promoted, kept thousands of local definitions in pieces of 2.8 MB."""
    g, p, e1, small = _spill_through_a_promoted_lemma(5000)
    B = {k for b in p['bundles'] for k in b['nodes']}
    assert {e1, small} <= B and p['over'] == [] and C.check_plan(g, p) == []


def test_a_large_promoted_lemma_never_goes_into_a_bundle():
    g, p, e1, small = _spill_through_a_promoted_lemma(900000)
    assert small not in {k for b in p['bundles'] for k in b['nodes']} and C.check_plan(g, p) == []


def test_a_spill_of_a_hoisted_proof_reaches_the_next_round():
    """A lemma whose statement needs only a hoisted proof hands over a theorem. Only definitions were passed on, so the
    next round was the same again, without end: what really killed q897's plan."""
    import copy
    import dataclasses
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    g.nodes, g._quiet = dict(g.nodes), None
    P = '_private.CarveDev.LocDef.0.CD.LocDef.'
    g.nodes[P + 'h0'] = dataclasses.replace(g.nodes[P + 'h0'], deps=set(), sig=set())
    g.nodes[P + 'h1'] = dataclasses.replace(g.nodes[P + 'h1'], deps={P + 'h0'}, sig={P + 'h0'}, size=10**6)
    p = C.make_plan(g, ['CD.LocDef.useLoc'], budget=10**6, piece_size=10**6 + 20, bundle_budget=10, bundle_size=2 * 10**6,
                    cost=C.size_costs(g), bundle_prefix='LD', local_defs=True, promote_private=True, exclude=[P + 'h0'])
    assert P + 'h1' in p['nodes'] and P + 'h0' in {k for b in p['bundles'] for k in b['nodes']}
    assert p['over'] == [] and C.check_plan(g, p) == []


def _plain_group_order(g, needs, B):
    """statement_group_order by its definition: a comes before t when a declaration t needs rests on a."""
    def rests_on(k):
        seen, todo = set(), [k]
        while todo:
            for d in g.nodes[todo.pop()].deps:
                if d not in seen and (d in B or d in needs):
                    seen.add(d)
                    if d in B:
                        todo.append(d)
        return seen
    after = {t: {a for k in needs[t] for a in rests_on(k) if a in needs and a != t} for t in needs}
    order = []
    while len(order) < len(needs):
        left = sorted(t for t in needs if t not in order)
        order.append(next((t for t in left if after[t] <= set(order)), left[0]))
    return order


def test_the_group_order_is_the_plain_definition():
    rng = random.Random(5)
    for _ in range(400):
        g = _graph(rng)
        ks = sorted(g.nodes)
        stm = set(rng.sample(ks, min(len(ks) - 1, 4)))
        B = set(ks) - stm
        needs = {t: set(rng.sample(sorted(B), min(len(B), rng.randint(0, 3)))) for t in stm}
        assert C.statement_group_order(g, needs, B) == _plain_group_order(g, needs, B)


def test_the_group_order_walks_the_bundles_once():
    """One walk per statement took minutes for q897's 1,052 forced statements over 0.4 million declarations."""
    import sys
    B = ['b%03d' % i for i in range(300)]
    nodes = {b: NS(deps={B[i - 1]} if i else {'s%d' % j for j in range(50)}) for i, b in enumerate(B)}
    needs = {'s%d' % j: {B[-1]} if j == 7 else set() for j in range(50)}
    lines = [0]

    def trace(frame, event, arg):
        if frame.f_code.co_filename != C.__file__:
            return None
        lines[0] += event == 'line'
        return trace
    sys.settrace(trace)
    try:
        order = C.statement_group_order(NS(nodes=nodes), needs, set(B))
    finally:
        sys.settrace(None)
    assert order[-1] == 's7' and lines[0] < 20000, lines


def test_implicit_deps_walks_a_closure_once_for_the_same_bundle_material():
    """Planning asks piece by piece with the same bundle material, and each call walked the same closures again: half
    of the last stage of q904's trial plan."""
    reads = [0]

    class Node(NS):
        def __getattribute__(self, a):
            reads[0] += a == 'deps'
            return object.__getattribute__(self, a)
    # `simp` is attributed, about `c`, declared before the users, and rests on a later declaration: a repaired graph
    chain = ['x%03d' % i for i in range(200)]
    nodes = {'c': Node(module='M', cmd=0, deps=set(), sig=set(), attributed=False, instance=False),
             'simp': Node(module='M', cmd=1, deps={'c', chain[-1]}, sig={'c'}, attributed=True, instance=False)}
    for i, x in enumerate(chain):
        nodes[x] = Node(module='M', cmd=300 + i, deps={chain[i - 1]} if i else set(), sig=set(), attributed=False, instance=False)
    for i in range(50):
        nodes['u%d' % i] = Node(module='M', cmd=600 + i, deps={'c'}, sig=set(), attributed=False, instance=False)
    g = NS(nodes=nodes, closure_mask={'M': 1}, mod_index={'M': 0}, quiet_private=set)
    B = {'c', 'simp'} | set(chain)
    assert dict(C.implicit_deps(g, ['u0'], B)) == {'u0': {'simp'}}
    reads[0] = 0
    for i in range(1, 50):
        assert dict(C.implicit_deps(g, ['u%d' % i], B)) == {'u%d' % i: {'simp'}}
    assert reads[0] < 500
    assert dict(C.implicit_deps(g, ['u1', chain[0]], {'c', 'simp'})) == {'u1': {'simp'}}      # other material: asked anew


def test_a_carve_can_keep_its_graphs_in_a_folder_of_its_own(tmp_path):
    """q904: GRAPHS_KEPT is 2 for the whole machine, so a 14 GB graph written by one carve removed the other carves' ones."""
    import os
    import subprocess
    import sys
    root = os.path.dirname(os.path.dirname(os.path.abspath(C.__file__)))
    ask = lambda **e: subprocess.run([sys.executable, '-c', 'from p2mlib import carve; print(carve.GRAPH_FOLDER)'], cwd=root,
                                     env={**{k: v for k, v in os.environ.items() if k != 'P2M_GRAPHS'}, **e}, capture_output=True, text=True).stdout.strip()
    assert ask(P2M_GRAPHS=str(tmp_path)) == str(tmp_path)
    assert ask().endswith('.cache/p2m/graphs')


def test_extra_roots_does_not_go_through_the_quiet_definitions_again():
    """q904: 1.09 of the port's 1.11 million attributed declarations are quiet private definitions, which a piece never takes; asking
    for one piece still went through all of them, up to six seconds a piece for 3,500 pieces."""
    reads = [0]

    class N:
        def __init__(self, cmd, attributed, instance=False):
            self.module, self.cmd, self.deps, self.attributed, self._inst = 'M', cmd, set(), attributed, instance
        instance = property(lambda self: (reads.__setitem__(0, reads[0] + 1), self._inst)[1])
    nodes = {'q%d' % i: N(i, True) for i in range(500)}
    nodes.update(inst=N(500, False, True), simp=N(501, True), use=N(502, False), late=N(503, True))
    g = NS(nodes=nodes, closure_mask={'M': 1}, mod_index={'M': 0})
    quiet = {k for k in nodes if k.startswith('q')}
    seen = []

    class Mods(dict):
        def __getitem__(self, m):
            seen.append(m)
            return dict.__getitem__(self, m)
    g.mod_index = Mods(M=0)
    roots = lambda **kw: C.Graph.extra_roots(g, {'use'}, set(), before=True, **kw)
    want = roots(skip=quiet)
    assert want == {'inst', 'simp'} and roots(quiet=quiet) == want
    seen.clear()
    reads[0] = 0
    for _ in range(3):
        assert roots(quiet=quiet) == want and roots(quiet=quiet, skip={'simp'}) == {'inst'}
    assert len(seen) < 60 and reads[0] == 0
    assert roots() >= quiet | want                  # another choice of what is left out: worked out again


def test_a_forced_private_lemma_takes_the_local_definitions_of_its_statement_into_the_bundles():
    """q904: seven private lemmas kept 2.5 MB pieces whole (definitions rest on them, and a bundle imports only a forced
    statement); forcing them failed: "its statement needs" the local definitions."""
    import copy
    import dataclasses
    import os
    fix = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lean_fixtures', 'carve')
    g = copy.copy(C.Graph.load(os.path.join(fix, 'decl_graph.jsonl'), fix))
    P = '_private.CarveDev.LocDef.0.CD.LocDef.'
    assert g.nodes[P + 'h0'].sig & g.quiet_private()
    p = C.make_plan(g, ['CD.LocDef.useLoc'], [P + 'h0'], budget=10, piece_size=10**6, bundle_budget=10, bundle_size=10**6,
                    cost=C.size_costs(g), bundle_prefix='LD', local_defs=True, promote_private=True)
    B = {k for b in p['bundles'] for k in b['nodes']}
    assert P + 'h0' in p['nodes'] and P + 'e0' in B and P + 'e1' not in B and C.check_plan(g, p) == []
    # a statement that holds a hoisted proof: the proof goes along, as with a public lemma
    g.nodes, g._quiet = dict(g.nodes), None
    g.nodes[P + 'h0'] = dataclasses.replace(g.nodes[P + 'h0'], deps=set(), sig=set())
    g.nodes[P + 'h1'] = dataclasses.replace(g.nodes[P + 'h1'], deps={P + 'h0'}, sig={P + 'h0'})
    p = C.make_plan(g, ['CD.LocDef.useLoc'], [P + 'h1'], budget=10, piece_size=10**6, bundle_budget=10, bundle_size=10**6,
                    cost=C.size_costs(g), bundle_prefix='LD', local_defs=True, promote_private=True)
    assert P + 'h1' in p['nodes'] and P + 'h0' in {k for b in p['bundles'] for k in b['nodes']} and C.check_plan(g, p) == []


def test_extra_roots_asks_what_is_available_instead_of_copying_it():
    """q904: for each of 5,218 pieces planning built, then copied, the set of all the 500,000 declarations its bundles hold."""
    N = lambda deps, simp=False: NS(module='M', cmd=0 if simp else 1, deps=set(deps), attributed=simp, instance=False)
    g = NS(nodes={'use': N([]), 'a': N([]), 's1': N(['a'], True), 's2': N(['s1'], True), 's3': N(['gone'], True), 'gone': N([])},
           closure_mask={'M': 1}, mod_index={'M': 0})

    class Avail:                                   # neither iterable nor sized
        def __contains__(self, k):
            return k == 'a'
    want = C.Graph.extra_roots(g, {'use'}, {'a'})
    assert want == {'s1', 's2'} and C.Graph.extra_roots(g, {'use'}, Avail()) == want
