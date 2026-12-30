#!/usr/bin/env python3
"""Split a large ported Lean development into published Definitions bundles, intermediate statements and one carved proof piece per statement.

usage: carve.py graph CONFIG.json                  # DeclGraph + LeanInfo of every module (cached)
       carve.py plan  CONFIG.json [-o PLAN.json]   # bundles, nodes, pieces; checked
       carve.py check CONFIG.json                  # re-check the plan against the graph
       carve.py gen   CONFIG.json [bundles|stubs|pieces|all] [NAME ...]
       carve.py order CONFIG.json                  # the publish DAG, as concurrent waves
       carve.py split CONFIG.json TIMES.json [--limit 60] [--only B1,B2]   # cut only the bundles
                                                   # measured over LIMIT s local (-j1), or only those
                                                   # named; the rest stay as they are. With --only, parts
                                                   # forming a chain leave the old name on the top part
                                                   # (importers unchanged); else the changed importers
                                                   # go into pipeline.json `thaw` once publish_early ran.
                                                   # The old plan: work/plan.pre_split.json (older
                                                   # copies plan.pre_split.N.json)
       carve.py split-piece CONFIG.json NODE[=K][,NODE[=K]...] [--parts K] [--no-gen]   # split slow pieces
                                                   # alone: promote lemmas each keeps into new
                                                   # statements until every part costs at most 1/K of
                                                   # it (default 2), then gen just those files; every
                                                   # other item stays as it is. Old plan:
                                                   # work/plan.pre_split_piece.json; prints
                                                   # `SPLIT_PIECES {"NODE": [new nodes]}`
       carve.py rekeep CONFIG.json NODE[,...]|@FILE [--no-gen]  # re-derive pieces: import the statements
                                                   # they still prove copies of (q259); prints
                                                   # `REKEPT_PIECES [nodes]`
       carve.py fold  CONFIG.json NODE ...         # NODEs stop being statements: their pieces go into
                                                   # every importer's piece (plan in place, config `folded`)

Use it when a port's closure is far over prove2.me's 1 MiB cap or 300 s verifier (Erdős 3: 4136
modules, 52 MB). It replaces the five per-mission carvers of 2026-10-07/08 (Kaplansky,
Deligne–Drinfeld, Catalan, Chowla, Erdős 3); the library is p2mlib/carve.py, the Lean side
lean/DeclGraph.lean and lean/LeanInfo.lean --idents, the tests tests/test_carve.py.

CONFIG.json (paths may use ~):
  {"src": "~/claude/prove2me_workspace",     # source root of the modules (default: workspace)
   "roots": ["Solutions.OAIErdos3.Main"],     # compiled modules to import (lake build them first)
   "prefix": "Solutions.OAIErdos3",           # the development's modules; several prefixes with commas
                                              # between them: an extension in a folder of its own
   "targets": ["OAI.Erdos3.mainTheorem"],     # theorems to prove
   "forced": [],                              # extra nodes to publish
   "external": ["OAI.Erdos3.mainTheorem"],    # statements someone else already published
   "work": "DIR",                             # decl_graph.jsonl, plan.json, order.json
   "out": "DIR",                              # lib/ and solutions/ (OpenAI code: do not commit)
   "bundle_prefix": "OAIErdos3B",             # bundles OAIErdos3B000, B001, …
   "budget": 60, "piece_size": 700000,        # per piece: estimated seconds, bytes
   "local_defs": true,                        # private definitions only proofs use stay in the pieces (a copy
                                              # each), not in bundles: a de-meta'd port's hoisted helpers (q897)
   "isolate_modules": ["Solutions.F.M"],      # modules whose bundle declarations never share a file with
                                              # another module's: texts that name their `X._proof_N` (q685)
   "piece_modules": 55,                       # optional: source modules per piece at most; each
                                              # adds attribute lists `piece_size` does not count
   "bundle_budget": 90, "bundle_size": 650000, "band_width": 4,
   "build_logs": ["build.log"],               # `lake build` output: per-module times for costs
   "time_scale": 1.5,                         # verifier time / local build time
   "frozen": {"plan": "old_plan.json", "bundles": ["OAIErdos3B000"]},  # published: keep as is;
                                              # gen writes each byte for byte from its published
                                              # copy ("lib": DIR, else the workspace's
                                              # Definitions/, fetch_theorems.py) and refuses
                                              # without one; "repairs": the old carve's
                                              # work/repairs.json, to check the regenerated text;
                                              # "thawed": file names frozen but not live, which
                                              # gen generates (carve_pipeline sets it, q128)
   "collapse_mathlib": true,                  # `import Mathlib` instead of the module list
   "external_defs": {"OAI.Erdos3.HasAP": "Definitions.Def_ErdosReciprocal"},  # declarations
                                              # someone else's published bundle provides
   "external_theorems": {"AGT.brouwer_fixed_point": "Theorems.Thm_AGT_brouwer_fixed_point"},
                                              # someone else's published standalone theorems the
                                              # port's modules import (fetch_theorems.py --names):
                                              # handled like external_defs, never carved again
   "proves": {"Mine.goal": "Pub.main_theorem"},  # a target (also in `external`) that proves a statement
                                              # published under another name: no stub, the piece is
                                              # Sol_<published slug>.lean and never imports the statement it
                                              # proves (its `type_of% (Pub.main_theorem …)` uses read a
                                              # definition gen inlines from SRC/Theorems); carve_pipeline
                                              # --native --proves sets it
   "carry_stub_definitions": true,            # a native tree (not a port): a carved file also imports the
                                              # Definitions bundles of the theorem stubs its modules import
   "prelude_modules": ["Solutions.GRHLean.Lib.General.LinearAlgebra.Base"],   # every bundle imports
                                              # the bundles of these modules (their global attributes)
   "own_namespaces": ["GRHLean"],             # the project's own roots: an `open` of a namespace under them
                                              # that no carved declaration creates is dropped (GRHLean005)
   "library_namespaces": ["Matrix.Norms.Operator"],   # project namespaces the library also owns as a
                                              # scope: an `open` of one is never dropped (q848)
   "statement_suffix": "_s2",                 # published names <name>_s2 (a fresh split of a
                                              # development whose earlier split took the names)
   "statement_suffixes": {"A.b": "_m"},       # one statement published again as A.b_m (q151)
   "monomorphic": ["A.b"],                    # statement and piece written at universe 0 (q151)
   "chunker": "schedule",                     # bundles by declaration-level list scheduling;
                                              # "closure": grouped by what members depend on, so an
                                              # importer's chain is what it needs (q149, q153)
   "closure_slack": 5.5,                      # closure chunker: planned seconds a declaration may add
                                              # to a bundle's chain or its importers' (default budget/10)
                                              # (shallow); "bands" (default) cuts along modules
   "pinned": {"benign": ["OAI.Higman.IsBenign"]},  # groups of definitions, each its own small
                                              # bundle first (after frozen ones), closed under
                                              # dependencies: statements using only them import
                                              # only them; a non-definition is refused
   "bundles_import_statements": true,         # default: a target/forced theorem that definitions
                                              # need is published as a statement and the bundles
                                              # needing it import it (false: a CarveError)
   "noncomputable": true,                     # every def/abbrev/instance written is noncomputable:
                                              # for files the compiler, not elaboration, makes
                                              # slow (profile: "process pre-definitions"; q684)
   "patches": "patches.json",                 # [{literal_old, literal_new, why}] applied to every
                                              # generated file: proof fixes, never source edits
   "measured": {"plan": "work/plan_measured.json", "bundle_times": "work/bundle_times.json",
                "overhead": 5.0},                # local -j1 times of that plan's bundles: costs
                                                 # rescaled to them, so a re-plan splits the heavy
   "cost_factors": {"OAI.X.lemma": 4.0},      # a declaration's cost times this (carve_pipeline:
                                              # the declarations of a piece measured over its
                                              # plan, by that ratio, for a frozen re-plan)
   "promote_shared": true,                    # promote a theorem many pieces keep (make_plan)
   "kernel_lemmas_in_bundles": true,          # theorems proved by `decide` become bundle material:
                                              #   checked once, imported by the pieces (q148); do not
                                              #   use: closures grow past the verifier (q152)
   "keep_together": [["OAI.X.a", "OAI.X.b"], ["OAI.X.c"]],  # each group a bundle of its own (with what lies between):
                                              #   definitions whose lifted proofs `x._proof_N` other text names by number
   "bundle_theorems": ["OAI.X.lemma"],        # these theorems become bundle material, with what their
                                              #   proofs use: each proved once in a bundle and imported
   "promote_private": ["_private.M.0.OAI.X.lemma"],  # private theorems (graph node names) the
                                              # plan may promote to statements like public ones
                                              # (carve_pipeline: the private lemmas of a slow piece);
                                              # true: every private theorem (q152)
   "folded": ["OAI.X.lemma"],                 # statements merged into their importers' pieces after
                                              # planning (carve.fold_statements; e.g. a polymorphic
                                              # statement the verifier's CoeT fallback rejects)
   "no_promote": ["OAI.X.lemma"],             # theorems the plan never promotes to statements (q160:
                                              # the lemmas of accepted pieces, so a re-plan for one
                                              # slow piece splits only that one; carve_pipeline's
                                              # automatic split of a slow piece adds the lemmas of
                                              # the live pieces, less the slow ones', itself)
   "repaired": {"OAI.Erdos3.x": ["OAI.Erdos3.y"]},  # stubbed sorry a patch replaces: name -> what the patched proof uses (or a plain list)
                                              # (generation refuses a file still containing sorry)
   "extra_deps": {"NS.gauge": ["NS.marks_light"]},  # what a declaration needs though no record shows it:
                                              # unification filled the class argument and the term keeps that
                                              # value, but Lean still ran the search, which only this instance
                                              # answers (q895, "failed to synthesize" in a bundle; the port
                                              # module's `trace.Meta.synthInstance` names it)
   "lent_deps": {"NS.f": ["NS.g"]},                # f's terms use only a proof lifted from g (g._proof_N): f does not
                                                   # need g; refused if f's source names g
   "hide_library_instances": {"CategoryTheory.Limits.Concrete.instUniqueToTypeTerminal":
                              "Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory"},  # {library instance: its
                                              # module} hidden in the sections of modules that did not import it
                                              # (q902: it unifies with any `X ()` and searches forever)
   "stated": ["NS.lemma"],  # forced statements left Open: their proofs are not carved (a top-down cut's leaves)
   "instance_names": "work/instance_names.json"}  # {port name: name in a published bundle} for
                                              # anonymous local instances a frozen bundle kept
                                              # unnamed (Lean's name there differs from the
                                              # port's); consumers re-activate them by it

Steps. `graph` runs DeclGraph on the compiled roots (one Lean process) and LeanInfo --idents,
elaborating each module (`jobs` at a time, default 3, cached under ~/.cache/p2m/leaninfo by the
module's content and its imports' builds): it records what Lean resolved each identifier to and
the instances each command used, which the carver reads instead of guessing from text. It costs
about the module's own compile CPU time, so the first run is as slow as building the port again;
the identifiers it still had to read from text are listed at the end. `plan` writes the plan and refuses one `check_plan` faults: a definition
missing from the bundles a member needs (Erdős 3 B006 `A.space`, B024 `coord`), a bundle or
piece resting on `sorry` (B022). `gen` writes out/lib/Def_<bundle>.lean, out/lib/Thm_<slug>.lean
(statement stubs, `:= by sorry`) and out/solutions/Sol_<slug>.lean, with the cuts carve_measure
recorded in work/repairs.json re-applied and frozen bundles exactly as published, each piece with OpenAI's copy
of its target renamed `<name>_oai` and `theorem solution : type_of% @<name>_oai := @<name>_oai`
(without the rename, submissions came back WA). Compile each bundle locally, `-j1`, before
publishing it. `order` prints waves: everything in a wave publishes concurrently once the earlier
waves are published (bundles, then statements after their bundles, then pieces). Publishing and
submitting stay with the mission's own scripts and publish_standalone.py / submit_solution.py.

Lessons (references/openai-ports.md, "Splitting a large ported proof"): a piece under the learned time limit
(default PIECE_CAP, 100 s CPU; verifier-failures.md, "Proof submissions time out") passes the 300 s verifier; splitting only helps when it removes shared recomputation (a
definition re-elaborated by every piece costs every piece); no macro or syntax commands (the
carver refuses to keep one; notation is fine).
"""
import gc
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from p2mlib import carve as C  # noqa: E402
from p2mlib import leaninfo  # noqa: E402
from p2mlib import libhide, libnames  # noqa: E402
from p2mlib.leantext import LONG_LINE, SCANNER_LINE_LIMIT  # noqa: E402


def load_config(path):
    cfg = json.load(open(path))
    for k in ('src', 'work', 'out'):
        if k in cfg:
            cfg[k] = os.path.expanduser(cfg[k])
    cfg.setdefault('src', leaninfo.workspace())
    cfg.setdefault('work', os.path.join(os.path.dirname(os.path.abspath(path)), 'carve_work'))
    cfg.setdefault('out', os.path.dirname(os.path.abspath(path)))
    os.makedirs(cfg['work'], exist_ok=True)
    return cfg


def external_map(cfg, g=None):
    """external_defs and external_theorems together: both are someone else's published
    declarations, kept out of bundles and pieces and imported by the files that use them. With the
    graph `g`, an external theorem that is no node of it (outside this carve's closure, so nothing uses
    it) is left out, with a note: q260 (2026-11-12) extended the KadisonSimilarity carve with all its live
    statements as external_theorems, and six outside the Kadison-Kastler closure stopped `plan` ("unknown
    external definition")."""
    ext = dict(cfg.get('external_defs') or {})
    thms = dict(cfg.get('external_theorems') or {})
    if g is not None:
        out = sorted(k for k in thms if g.owner.get(k, k) not in g.nodes)
        if out:
            print('note: %d external_theorems not in this graph (outside the closure, unused), left out: %s'
                  % (len(out), ', '.join(out)), flush=True)
            for k in out:
                del thms[k]
    ext.update(thms)
    return ext


def also_modules(cfg):
    """Modules outside the prefix DeclGraph must report: those of the external theorems."""
    return sorted(set((cfg.get('external_theorems') or {}).values()))


def graph_path(cfg):
    return os.path.join(cfg['work'], 'decl_graph.jsonl')


def plan_path(cfg):
    return cfg.get('plan') or os.path.join(cfg['work'], 'plan.json')


def recorded_repairs(cfg):
    """carve_measure's recorded cuts (work/repairs.json), and those of the carve whose bundles are
    frozen here (`frozen.repairs`), {file name: [cut]}: gen re-applies them."""
    out = {}
    for p in (((cfg.get('frozen') or {}).get('repairs')), os.path.join(cfg['work'], 'repairs.json')):
        if p and os.path.exists(os.path.expanduser(p)):
            for f, cuts in json.load(open(os.path.expanduser(p), encoding='utf-8')).items():
                out.setdefault(f, [])
                out[f] += [c for c in cuts if c not in out[f]]
    return out


def published_frozen(cfg, plan, names=None):
    """{bundle: published text} of the frozen bundles gen is asked for, from `frozen.lib` or the
    workspace's Definitions/ (where fetch_theorems.py writes published bundles). A published
    bundle is frozen, so gen writes it byte for byte; without a copy it refuses. `frozen.thawed`
    (file names, set by carve_pipeline) are frozen but not live, e.g. stopped on the verifier: they
    are generated, with the post-carve patches (q128)."""
    fz = cfg.get('frozen') or {}
    dirs = [os.path.expanduser(fz['lib'])] if fz.get('lib') else []
    dirs.append(os.path.join(leaninfo.workspace(), 'Definitions'))
    out, missing = {}, []
    planned = {b['name'] for b in plan['bundles']}
    thawed = set(fz.get('thawed') or ())
    for b in fz.get('bundles', ()):
        if b not in planned or (names is not None and b not in names) or 'Def_%s.lean' % b in thawed:
            continue
        p = next((os.path.join(d, 'Def_%s.lean' % b) for d in dirs
                  if os.path.exists(os.path.join(d, 'Def_%s.lean' % b))), None)
        if p:
            out[b] = open(p, encoding='utf-8').read()
        else:
            missing.append(b)
    if missing:
        sys.exit('frozen bundle(s) %s: no published copy in %s. A published bundle is written exactly '
                 'as published: fetch it (fetch_theorems.py --names %s) or set frozen.lib to the '
                 'directory holding Def_<name>.lean' % (' '.join(missing), ' or '.join(dirs), ' '.join(missing)))
    return out


def published_frozen_stubs(cfg, plan, names=None):
    """{file name: published text} of the statements gen is asked for that have a copy in `frozen.lib`
    (publish_early keeps the live files there). A live statement cannot change, and a frozen re-plan
    of an overlap carve regenerated 13 of them with another import or `attribute [-instance]` line
    (oaiq-081, 2026-10-30), which stopped the re-split of two slow pieces."""
    fz = cfg.get('frozen') or {}
    if not fz.get('lib'):
        return {}
    lib = os.path.expanduser(fz['lib'])
    external = set(cfg.get('external', ())) | set(plan.get('external', ()))
    thawed = set(fz.get('thawed') or ())
    out = {}
    for n in plan['nodes']:
        if n in external or (names is not None and n not in names):
            continue
        fn = 'Thm_%s.lean' % C.slug(C.statement_name(plan, n))
        p = os.path.join(lib, fn)
        if os.path.exists(p) and fn not in thawed:
            out[fn] = open(p, encoding='utf-8').read()
    return out


def add_extra_deps(g, extra):
    """Config `extra_deps` {declaration: [declarations it needs]}. Here, not in p2mlib/carve.py: a kept
    graph (Graph.load) is keyed on that file, and is loaded before this."""
    for n, needs in extra.items():
        owners = [g.owner.get(x) for x in [n] + list(needs)]
        if None in owners:
            raise C.CarveError('extra_deps: unknown declaration %s' % ([n] + list(needs))[owners.index(None)])
        nd = g.nodes[owners[0]]
        for k in owners[1:]:
            a, b = g.nodes[k], nd
            if a.cmd >= b.cmd if a.module == b.module else not g.sees(b.module, a.module):
                raise C.CarveError('extra_deps: %s is not in force at %s' % (k, owners[0]))
        new = set(owners[1:])
        nd.ideps, nd.deps = nd.ideps | new, nd.deps | new
        c = g.infos[nd.module].commands[nd.cmd]
        # the statement needs it too when search solved a problem of the instance's class there
        asked = None if c.sig_used_keys is None else {x.split()[0] for x in c.sig_used_keys if x.split()}
        stated = {k for k in new if asked is None or (g.instance_class(k) or [None])[0] in asked | {None}}
        nd.sig = nd.sig | stated
        if c.insts is not None:
            c.insts = list(c.insts) + [x for x in needs if x not in c.insts]
        if c.sig_insts is not None:
            c.sig_insts = list(c.sig_insts) + [x for x in needs if g.owner[x] in stated and x not in c.sig_insts]


def remove_lent_deps(g, lent):
    """Config `lent_deps` {declaration: [declarations it needs only by a lifted proof]}. Lean's cache of lifted proofs
    is per file: a later declaration's term names an earlier one's `x._proof_N` for a proof of its own, and the graph
    cuts that to x. In a file without x the declaration lifts its own proof, so x is not needed (q685: three
    definitions, 300 CPU s, planned for nothing else). The recording has only the cut name: the caller must have read
    in the .olean that the terms name nothing of x but `_proof_N`. Refused if the source, a notation or an instance names x."""
    for n, xs in lent.items():
        owners = [g.owner.get(x) for x in [n] + list(xs)]
        if None in owners:
            raise C.CarveError('lent_deps: unknown declaration %s' % ([n] + list(xs))[owners.index(None)])
        nd = g.nodes[owners[0]]
        for x in owners[1:]:
            if x not in nd.deps or x == owners[0]:
                raise C.CarveError('lent_deps: %s does not need %s' % (owners[0], x))
            if x in nd.sdeps | nd.ndeps | nd.ideps:
                raise C.CarveError('lent_deps: %s names %s itself' % (owners[0], x))
        gone = set(owners[1:])
        nd.term, nd.tdeps, nd.sig, nd.deps = nd.term - gone, nd.tdeps - gone, nd.sig - gone, nd.deps - gone


def load_graph(cfg):
    if not os.path.exists(graph_path(cfg)):
        sys.exit('no %s: run `carve.py graph` first' % graph_path(cfg))
    g = C.Graph.load(graph_path(cfg), cfg['src'])
    C.mark_repaired(g, cfg.get('repaired') or [])
    C.mark_stated(g, cfg.get('stated') or [])
    remove_lent_deps(g, cfg.get('lent_deps') or {})
    add_extra_deps(g, cfg.get('extra_deps') or {})
    names = cfg.get('instance_names') or {}
    if isinstance(names, str):
        names = json.load(open(os.path.expanduser(names), encoding='utf-8'))
    g.instance_names = names
    # a native tree: files carry the Definitions imports of the theorem stubs their modules import
    g.stub_definitions = bool(cfg.get('carry_stub_definitions'))
    g.own_namespaces = list(cfg.get('own_namespaces') or ())
    g.library_namespaces = set(cfg.get('library_namespaces') or ())
    return g


def target_stubs(cfg, plan):
    """{node: published statement module text} for the nodes of `proves`, from SRC/Theorems (where
    fetch_theorems.py writes published statements): gen inlines it where the piece would otherwise
    import the statement it proves."""
    out = {}
    for n, name in (plan.get('proves') or {}).items():
        p = os.path.join(cfg['src'], 'Theorems', 'Thm_%s.lean' % C.slug(name))
        if os.path.exists(p):
            out[n] = open(p, encoding='utf-8').read()
    return out


def costs(cfg, g):
    times = {}
    for f in cfg.get('build_logs') or []:
        times.update(C.parse_build_log(open(os.path.expanduser(f), encoding='utf-8').read()))
    if not times:
        print('no build logs: costs by size (%d bytes/s)' % cfg.get('bytes_per_second', 2000))
        return apply_cost_factors(C.size_costs(g, cfg.get('bytes_per_second', 2000)), cfg)
    cost = C.module_costs(g, times, cfg.get('time_scale', 1.5), kernel=C.kernel_weights(g))
    m = cfg.get('measured')
    if m:
        mp = json.load(open(os.path.expanduser(m['plan'])))
        mt = json.load(open(os.path.expanduser(m['bundle_times'])))
        cost = C.calibrate_costs(cost, mp['bundles'], mt, cfg.get('time_scale', 1.5),
                                 m.get('overhead', 5.0))
        print('costs calibrated by %d measured bundles' % sum(1 for v in mt.values() if v.get('ok')))
    return apply_cost_factors(cost, cfg)


def bundle_theorems(cfg, g):
    """The theorems config `kernel_lemmas_in_bundles` makes bundle material: the computational leaves,
    proved by `decide` (C.kernel_weights) from definitions and other such leaves only, each then checked
    once in a bundle instead of in every piece using it. A proof that also uses a theorem of another kind
    stays a statement's business (q148: taking every `decide` proof pulled the analysis into bundles)."""
    named = named_bundle_theorems(cfg, g)
    if not cfg.get('kernel_lemmas_in_bundles'):
        return named
    out = {k for k in C.kernel_weights(g) if g.nodes[k].theorem and not g.nodes[k].instance}
    while True:
        bad = {k for k in out if any(d != k and d in g.nodes and g.nodes[d].theorem and d not in out
                                     for d in g.nodes[k].deps)}
        if not bad:
            return out | named
        out -= bad


def named_bundle_theorems(cfg, g):
    """Config `bundle_theorems`: theorems named one by one. A name that is no theorem of the graph, that
    is a target or `forced`, or that no target uses, stops: make_plan would pass over it without a word."""
    names = cfg.get('bundle_theorems') or []
    if not names:
        return set()
    stated = set(cfg.get('targets') or ()) | set(cfg.get('forced') or ())
    reach = g.closure([k for k in stated if k in g.nodes])
    for k in names:
        if k not in g.nodes or not g.nodes[k].theorem:
            sys.exit('config `bundle_theorems`: %s is not a theorem of the graph' % k)
        if k in stated:
            sys.exit('config `bundle_theorems`: %s is a target or in `forced`, so a published statement' % k)
        if k not in reach:
            sys.exit('config `bundle_theorems`: no target uses %s' % k)
    return set(names)


def apply_cost_factors(cost, cfg):
    """config `cost_factors` {declaration: factor}: the declarations of a piece measured over its
    plan cost that much more (carve_pipeline), so a frozen re-plan promotes lemmas inside it only."""
    f = cfg.get('cost_factors') or {}
    if not f:
        return cost
    out = dict(cost)
    for k, x in f.items():
        if k in out:
            out[k] = out[k] * x
    return out


def print_chains(g, P, cfg):
    """The heaviest bundle import chains of plan P, each with its verdict against the server's 300 s."""
    rows = C.chain_report(g, P)
    print('heaviest bundle import chains (planned s; what importing brings, and what its members need; '
          'until 2026-11 a cold verifier worker seemed to build the whole chain within the item\'s %d s; '
          'the GRHLean (⋆) carve, 2026-11-28, published chains to 14,578 s):' % C.SERVER_COLD)
    for r in rows:
        print('  %7.1f s  %s (%d bundles; members need %.1f s): %s' % (
            r['chain'], r['bundle'], r['bundles'], r['needs'], C.chain_verdict(r['chain'])))
    try:
        from p2mlib import carvepipeline as CP, verifierlimits as VL
        for name, d in (('closure_secs', CP.CLOSURE_LIMIT), ('closure_bytes', CP.IMPORT_LIMIT)):
            print('  learned from verifier outcomes: %s' % VL.learned(name, d).describe())
    except Exception as e:                                      # advice only
        print('  (no learned limits: %s)' % e)
    if any(r['needs'] < r['chain'] / 2 for r in rows) and cfg.get('chunker') != 'closure':
        print('NOTE: chains well over their members\' need are bundle mixing; "chunker": "closure" removes it')
    if rows and rows[0]['chain'] > C.CHAIN_WARN:
        print('WARNING: chains over %d s planned; q154\'s measured chains ran 1.5x its plan (369 s planned, 576 s '
              'measured) and cold-worker retries cleared up to ~340 s local (q172). calibrate re-checks them '
              'measured. Since 2026-11-28 (GRHLean: 380 bundles, chains to 14,578 s planned, all live) this may be '
              'out of date: publish a few of the heaviest early and re-plan only if they keep timing out' % C.CHAIN_WARN)


def print_entries(g, P, cost, top=10):
    """The theorems definitions pull into plan P's bundles (C.definition_entries): a summary line, and when the
    bundled theorems outweigh the definitions, the entry theorems with their theorem-only chains; a WARNING when
    they far outweigh them (q257: 5,420 s against 300 s, no statements, a fresh carve after 123 live bundles)."""
    r = C.definition_entries(g, P, cost, top)
    print('bundles hold %d theorem(s) (%.0f s planned) and %d definition(s) (%.0f s)' % (
        r['theorems'], r['theorem_cost'], r['definitions'], r['definition_cost']))
    if r['theorem_cost'] <= r['definition_cost'] or not r['entries']:
        return
    print('entry theorems (a definition uses them, or a statement\'s type names them), with the planned cost of the '
          'theorems each brings into bundles:')
    for e in r['entries']:
        us = e['users']
        print('  %7.1f s  %s (%d theorems; used by %s%s)' % (e['chain'], e['entry'], e['theorems'], ', '.join(us[:3]),
                                                         ' and %d more' % (len(us) - 3) if len(us) > 3 else ''))
    if r['warn']:
        print('WARNING: definitions pull theorems into bundles (%.0f s of theorems against %.0f s of definitions): '
              'their import closures grow past what a cold verifier worker builds (q257: nothing summing 1,294 s or '
              'more went live, and the 123 live bundles froze the shape). Before the first publish, add the heavy '
              'entries to `forced` (and `pinned` the definitions their statements mention); one whose statement '
              'another forced statement\'s type needs cannot be forced. calibrate checks the measured closures'
              % (r['theorem_cost'], r['definition_cost']))


def keep_backup(path, tag):
    """The path to save the plan at `path` under before changing it: PLAN<tag>.json, an older copy there
    first moved to the first free PLAN<tag>.N.json (q172: a second split round overwrote the first's)."""
    base = path[:-5] + tag
    if os.path.exists(base + '.json'):
        i = 1
        while os.path.exists('%s.%d.json' % (base, i)):
            i += 1
        os.replace(base + '.json', '%s.%d.json' % (base, i))
    return base + '.json'


def changed_importer_files(P, Q, split):
    """The out/lib files (Def_*.lean, Thm_*.lean) of plan P's bundles and statements, other than the
    `split` bundles themselves, whose imports differ in plan Q."""
    old = {b['name']: b for b in P['bundles']}
    out = ['Def_%s.lean' % b['name'] for b in Q['bundles']
           if b['name'] in old and b['name'] not in split and b.get('imports') != old[b['name']].get('imports')]
    ext = set(Q.get('external') or ())
    out += ['Thm_%s.lean' % C.slug(C.statement_name(Q, n)) for n, st in sorted((Q.get('stubs') or {}).items())
            if n not in ext and n in (P.get('stubs') or {}) and st.get('bundles') != P['stubs'][n].get('bundles')]
    return sorted(out)


def thaw_importers(config_path, files):
    """Add `files` to pipeline.json `thaw` beside a carve_pipeline config once publish_early has frozen
    the plan (published/plan.json): a frozen file never posted is locked until thawed, so gen would keep
    its old imports (q172, OAIQ106E011's seven importers). False when there is no such carve."""
    d = os.path.dirname(os.path.abspath(config_path))
    pp = os.path.join(d, 'pipeline.json')
    if not (os.path.exists(pp) and os.path.exists(os.path.join(d, 'published', 'plan.json'))):
        return False
    p = json.load(open(pp))
    p['thaw'] = sorted(set(p.get('thaw') or ()) | set(files))
    tmp = pp + '.tmp'
    json.dump(p, open(tmp, 'w'), indent=1)
    os.replace(tmp, pp)
    return True


def bundles_to_split(bundles, times, limit, only=None):
    """The bundles `carve.py split` cuts: measured over `limit`, or (with `only`) just those named."""
    slow = C.slow_bundles(bundles, times, limit)
    return [n for n in slow if n in only] if only else slow


def unused_patches(patches, unused):
    """One line per post-carve patch (config `patches`) that matched no generated file."""
    return ['PATCH MATCHING NO GENERATED FILE: %r%s' % (
        pt['literal_old'][:160], ' -- ' + pt['why'] if pt.get('why') else '')
        for pt in patches if pt['literal_old'] in unused]


def report_fallbacks(g, limit=10):
    """Identifiers read from text because the elaborated port recorded nothing for them (a module
    with errors, a notation body): the text reading is a guess (p2mlib.carve.Graph.reading)."""
    fb = sorted(set(g.fallbacks))
    if fb:
        print('%d identifiers read from text (no record of what Lean resolved them to):' % len(fb))
        for f, line, tok in fb[:limit]:
            print('  %s:%d %s' % (f, line, tok))
        if len(fb) > limit:
            print('  ... %d more' % (len(fb) - limit))
    if g.lost_instances:
        print('%d local instances used but not re-emitted: %s' % (len(g.lost_instances), g.lost_instances[:limit]))


def report_duplicates(g, limit=20):
    """Theorems two modules declare under one full name (Lean imports both when the statements
    agree; p2mlib.carve.Graph._split_duplicates): which module's copy keeps the name and how the
    others are renamed in every carved file (oaiq-088/090/095/096: hand port patches before)."""
    dups = getattr(g, 'duplicates', ())
    if not dups:
        return
    print('%d theorem name(s) declared by more than one module; each copy is carved as its own '
          'declaration, the one most modules see under the name:' % len(dups))
    for nm, keep, new, guessed in dups[:limit]:
        print('  DUPLICATE %s: %s keeps it; %s' % (nm, keep, '; '.join(
            '%s renamed %s' % (m, n.rsplit('.', 1)[-1]) for m, n in new)))
    if len(dups) > limit:
        print('  ... %d more' % (len(dups) - limit))
    if any(gs for _, _, _, gs in dups):
        print('  (this decl graph predates DeclGraph\'s per-module copies: the other copies\' proofs '
              'are read from their source only; re-run `carve.py graph` for their exact dependencies)')


def warn_leaks(g, P, limit=30):
    """Instances a carved file shows a declaration its module never saw (C.instance_leaks): if a
    file then fails where the port compiled (a rewrite no longer matching, a different
    elaboration), look here first (RationalHitting 2026-10-24, witnessCharZero)."""
    lines = C.leak_summary(C.instance_leaks(g, P))
    if lines:
        print('WARNING: %d instances are visible in carved files to declarations whose modules never '
              'saw them (type class search may take another path there):' % len(lines))
        for l in lines[:limit]:
            print('  ' + l)
        if len(lines) > limit:
            print('  ... %d more (p2mlib.carve.instance_leaks)' % (len(lines) - limit))


GEN_PARALLEL = 400           # from this many files on, `gen` works in several processes
GEN_WORKERS = 6
GEN_WORKER_BYTES = 4 << 30   # what a worker's copy of the graph's touched pages takes (q895: 16 GB graph)
GEN_JOB_FILES = 24           # files a worker process writes before a fresh one takes over
GEN_KILLED = 5               # workers the system may kill before `gen` gives up


def gen_workers(n):
    """How many processes `gen` of n files takes: each is a fork sharing the loaded graph."""
    if n < GEN_PARALLEL:
        return 1
    return max(1, min(GEN_WORKERS, (os.cpu_count() or 1) // 2, C.mem_available() // GEN_WORKER_BYTES))


_GEN = {}                    # what the forked workers read: not pickled


def _gen_part(job):
    what, names, out = job
    g, n = _GEN['g'], (len(_GEN['g'].fallbacks), len(_GEN['g'].lost_instances))
    r = C.generate(g, _GEN['plan'], out, what, names, *_GEN['args'], **_GEN['kw'])
    return r, g.fallbacks[n[0]:], g.lost_instances[n[1]:]


def _gen_child(job, conn):
    try:
        conn.send((True, _gen_part(job)))
    except BaseException as e:
        try:
            conn.send((False, e))
        except Exception:                      # an error that does not pickle
            conn.send((False, C.CarveError('%s: %s' % (type(e).__name__, e))))
    sys.stdout.flush()


def gen_jobs(jobs, workers, done):
    """`_gen_part` of each job, up to `workers` at a time, each in a process of its own: a fork copies the graph's
    pages as it reads them (reference counts), so one that lives long ends up with a graph of its own (q904: 110 GB
    in six processes, killed after an hour). `done(job, result)` in this process as each ends. A process the system
    killed is run again, with one fewer beside it; an error is raised here."""
    import multiprocessing
    from multiprocessing.connection import wait
    ctx = multiprocessing.get_context('fork')
    todo, running, killed = list(reversed(jobs)), {}, 0
    try:
        while todo or running:
            while todo and len(running) < workers and (not running or C.mem_available() > GEN_WORKER_BYTES):
                job = todo.pop()
                mine, theirs = ctx.Pipe(duplex=False)
                sys.stdout.flush()
                p = ctx.Process(target=_gen_child, args=(job, theirs))
                p.start()
                theirs.close()
                running[mine] = p, job
            for conn in wait(list(running), 30):
                p, job = running.pop(conn)
                try:
                    ok, r = conn.recv()
                except EOFError:
                    ok, r = None, None
                p.join()
                conn.close()
                if ok is None:
                    killed += 1
                    if killed > GEN_KILLED:
                        raise C.CarveError('gen: a worker died (exit code %s), %d in all: out of memory?' % (p.exitcode, killed))
                    workers = max(1, workers - 1)
                    print('gen: a worker died (exit code %s); its files are written again, with %d workers' % (
                        p.exitcode, workers), flush=True)
                    todo.append(job)
                elif ok:
                    done(job, r)
                else:
                    raise r
    finally:
        for p, _ in running.values():
            p.terminate()
            p.join()


class GenJournal:
    """What an interrupted `gen` had written, for the next one of the same inputs (`key`): the results of its jobs, one
    pickle each, in out/.gen_journal. A result counts while its files are there with their sizes. (q904: five hours
    of writing, killed twice.)"""

    def __init__(self, out, key):
        import pickle
        self.pickle, self.path, self.key, self.old = pickle, os.path.join(out, '.gen_journal'), key, []
        if key and os.path.exists(self.path):
            with open(self.path, 'rb') as f:
                try:
                    if pickle.load(f) == key:
                        while True:
                            self.old.append(pickle.load(f))
                except (EOFError, pickle.UnpicklingError):
                    pass
        self.old = [x for x in self.old if x[0] == 'absent' or all(
            os.path.exists(f) and os.path.getsize(f) == n for r in x[2] for f, n in r['sizes'].items())]
        if key:
            os.makedirs(out, exist_ok=True)
            with open(self.path + '.new', 'wb') as f:
                pickle.dump(key, f)
                for x in self.old:
                    pickle.dump(x, f)
            os.replace(self.path + '.new', self.path)

    def add(self, *record):
        if self.key:
            with open(self.path, 'ab') as f:
                self.pickle.dump(record, f)

    def of(self, kind):
        return [x[1:] for x in self.old if x[0] == kind]

    def end(self):
        if self.key and os.path.exists(self.path):
            os.remove(self.path)


def _merge_gen(rs, patches):
    """The results of several `C.generate` calls, as one's. A patch is used if any call used it."""
    out = {k: [x for r in rs for x in r[k]] for k in
           ('files', 'over_cap', 'patches_frozen', 'stale_repairs', 'frozen_drift', 'long_lines_left')}
    out.update({k: [x for r in rs for x in r.get(k, ())] for k in ('left_out', 'unreached')})
    out['renamed'] = sorted({tuple(x) for r in rs for x in r.get('renamed', ())})
    out['sizes'] = {f: n for r in rs for f, n in r['sizes'].items()}
    olds = [pt['literal_old'] for pt in patches]
    idle = [set(r['patches_unused']) | {o for o, _ in r['patches_frozen']} for r in rs]
    used = {o for o in olds if any(o not in i for i in idle)}
    out['patches_frozen'] = [(o, f) for o, f in out['patches_frozen'] if o not in used]
    frozen = {o for o, _ in out['patches_frozen']}
    out['patches_unused'] = [o for o in olds if o not in used | frozen]
    return out


def generate(g, plan, out, kinds, names, *args, workers=None, key=None, **kw):
    """C.generate, in several processes for a large plan (q895: 12,500 files took 2.5 hours in one). Same files:
    a bundle's text depends on earlier ones only through a local instance their text lost
    (`C.absent_instances`), so the bundles are written apart, each worker in its own folder, with the losses
    read off the published texts and the last run's files, and those above a loss that came out otherwise are
    written again (q904: in one process, five hours); statements and pieces read the finished bundles.
    `key` names the inputs: a run of the same ones that was interrupted is taken up where it stood (`GenJournal`)."""
    import shutil
    bundles = [b['name'] for b in plan['bundles'] if 'bundles' in kinds and (names is None or b['name'] in names)]
    rest = tuple(k for k in kinds if k != 'bundles')
    nodes = [n for n in plan['nodes'] if rest and (names is None or n in names)]
    workers = workers or gen_workers(len(bundles) + len(nodes) * len(rest))
    if workers == 1:
        return C.generate(g, plan, out, kinds, names, *args, **kw)
    patches = args[2] if len(args) > 2 else kw.get('patches', ())
    _GEN.update(g=g, plan=plan, args=args, kw=kw)
    seen = len(g.fallbacks), len(g.lost_instances)
    rs, journal = [], GenJournal(out, key)
    lib, tmp = os.path.join(out, 'lib'), os.path.join(out, '.gen')
    at = lambda f: os.path.join(lib, os.path.basename(f))

    def run(what, items, log=None):
        # blocks of neighbors (they share readings the graph caches); each block of bundles in a folder of its own
        size = max(1, min(GEN_JOB_FILES, len(items) // (4 * workers)))
        blocks = [set(items[i:i + size]) for i in range(0, len(items), size)]
        apart = what == ('bundles',)

        def done(job, result):
            r, fb, lost = result
            if apart:
                os.makedirs(lib, exist_ok=True)
                for f in r['files']:
                    os.replace(f, at(f))
                r.update(files=[at(f) for f in r['files']], over_cap=[at(f) for f in r['over_cap']],
                         sizes={at(f): n for f, n in r['sizes'].items()})
                shutil.rmtree(job[2], ignore_errors=True)
            rs.append(r)
            g.fallbacks.extend(fb)
            g.lost_instances.extend(lost)
            if log:
                journal.add(log, sorted(job[1]), [r], fb, lost)
        if len(items) >= GEN_PARALLEL:
            # one file written here first: the indexes the graph keeps are made once, not in every worker (q904: a
            # worker's own memory 3.5 GB instead of 9, its first file 7 s instead of 27)
            n = len(g.fallbacks), len(g.lost_instances)
            C.generate(g, _GEN['plan'], os.path.join(tmp, 'warm'), what, {items[len(items) // 2]}, *args, **kw)
            del g.fallbacks[n[0]:], g.lost_instances[n[1]:]
            gc.collect()
            gc.freeze()
        gen_jobs([(what, b, os.path.join(tmp, str(i)) if apart else out) for i, b in enumerate(blocks)], workers, done)

    def take_up(kind):
        # the results an interrupted run left; returns the names they cover
        have = set()
        for names, r, fb, lost in journal.of(kind):
            have |= set(names)
            rs.extend(r)
            g.fallbacks.extend(fb)
            g.lost_instances.extend(lost)
        return have
    sys.stdout.flush()
    try:
        shutil.rmtree(tmp, ignore_errors=True)
        if bundles and not take_up('all bundles'):
            known = kw.get('frozen_text') or {}

            def losses(among):
                # what the bundles' texts, published or on disk, lost
                found = {}
                for n in among:
                    f = os.path.join(lib, 'Def_%s.lean' % n)
                    if n in known or os.path.exists(f):
                        lost = C.absent_instances(g, plan, n, known[n] if n in known else open(f, encoding='utf-8').read())
                        if lost:
                            found[n] = sorted(lost)
                return found
            names_of = [b['name'] for b in plan['bundles']]
            absent = journal.of('absent')
            absent = absent[0][0] if absent else losses(names_of)
            if not journal.old:
                journal.add('absent', absent)
            todo, log = bundles, 'bundles'
            while todo:
                _GEN['plan'] = dict(plan, absent_instances=absent)
                before = len(rs)
                have = take_up('bundles') if log else set()
                run(('bundles',), [n for n in todo if n not in have], log)
                log = None
                new = {f for r in rs[before:] for f in r['sizes']}
                base = {os.path.basename(f) for f in new}
                for q in rs[:before]:                         # the last writing counts
                    for k in ('files', 'over_cap'):
                        q[k] = [f for f in q[k] if f not in new]
                    q['sizes'] = {f: n for f, n in q['sizes'].items() if f not in new}
                    q['stale_repairs'] = [x for x in q['stale_repairs'] if x[0] not in base]
                    for k in ('long_lines_left', 'left_out', 'unreached'):
                        q[k] = [x for x in q.get(k, ()) if x[0] not in base]
                    q['frozen_drift'] = [x for x in q['frozen_drift'] if x not in base]
                now = losses(names_of)
                off = {n for n in names_of if absent.get(n) != now.get(n)}
                above = set(off)
                for b in plan['bundles']:
                    if above & set(b['imports']):
                        above.add(b['name'])
                absent, todo = now, [n for n in bundles if n in above - off or n in off and above & set(
                    next(b for b in plan['bundles'] if b['name'] == n)['imports'])]
            shutil.rmtree(tmp, ignore_errors=True)
            _GEN['plan'] = plan
            journal.add('all bundles', bundles, rs[:], g.fallbacks[seen[0]:], g.lost_instances[seen[1]:])
        if nodes:
            have = take_up('nodes')
            run(rest, [n for n in nodes if n not in have], 'nodes')
            shutil.rmtree(tmp, ignore_errors=True)
        journal.end()
    finally:
        _GEN.clear()
    return _merge_gen(rs, patches)


def foreign_names(cfg, g):
    """Names the bundles of the carves this one extends (config `parents`) declare and this graph does not know: a
    parent's bundle holds modules outside our closure too, and a file importing it reads their names as it reads the
    library's (q902 2026-12-27: `Vec` under `open ShaFiniteness Cone`, with ShaFiniteness.Vec from a module of the
    parent that nothing of ours imports: "Ambiguous term")."""
    out = set()
    for q in cfg.get('parents') or ():
        path = os.path.expanduser(q['plan'] if isinstance(q, dict) else q)
        if os.path.exists(path):
            out |= {C.pubname(k) for b in json.load(open(path, encoding='utf-8'))['bundles'] for k in b['nodes']}
    return out - set(g.pub)


def library_hider(cfg, g, P):
    """The text -> text function of config `hide_library_instances` (p2mlib/libhide.py), or None."""
    wanted = cfg.get('hide_library_instances')
    if not wanted:
        return None
    packages = os.path.join(leaninfo.workspace(), '.lake', 'packages')
    lib = libhide.Library([os.path.join(packages, d) for d in sorted(os.listdir(packages))])
    absent = [n for n, m in wanted.items() if not lib.imports(m)]
    if absent:
        raise C.CarveError('hide_library_instances: no library module %s' % ', '.join(wanted[n] for n in absent))
    mods = {'Definitions.Def_' + b['name']: {g.nodes[k].module for k in b['nodes'] if k in g.nodes} for b in P['bundles']}
    mods.update({'Theorems.Thm_' + C.slug(C.statement_name(P, n)): {g.nodes[n].module} for n in P['nodes'] if n in g.nodes})
    below = {'Definitions.Def_' + b['name']: ['Definitions.Def_' + x for x in b.get('imports') or ()] for b in P['bundles']}
    below.update({'Theorems.Thm_' + C.slug(C.statement_name(P, n)): ['Definitions.Def_' + x for x in s.get('bundles') or ()]
                  for n, s in P['stubs'].items()})
    kept = {}

    def reach(m):
        if m not in kept:
            kept[m] = g.ext_imports([m])
        return kept[m]
    return libhide.hider(wanted, lib, reach, libhide.item_imports(mods, below, reach))


def gen_key(cfg, P, kinds, names, *texts):
    """The hash of all `gen` writes from: the plan, the config and the files it names, the graph's file, the code."""
    h = hashlib.sha256(json.dumps([cfg, P, list(kinds), sorted(names or ()), names is None, recorded_repairs(cfg), texts], sort_keys=True,
                                  default=str).encode())
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    files = [os.path.join(here, 'p2mlib', f) for f in sorted(os.listdir(os.path.join(here, 'p2mlib'))) if f.endswith('.py')]
    patches = [os.path.expanduser(cfg['patches'])] if cfg.get('patches') else []
    for f in files + [os.path.abspath(__file__), graph_path(cfg)] + patches:
        with open(f, 'rb') as fh:
            h.update(hashlib.file_digest(fh, 'sha256').digest())
    return h.hexdigest()


def report_names(r, out, names=None, limit=30):
    """`generate`'s 'left_out' and 'unreached': the counts, the first of the second, and (a full gen) both whole in
    OUT/left_out.tsv and OUT/unreached.tsv (file, module, line, name); a full gen also writes OUT/renamed.tsv
    (name in the port, public name in the files: a clash of private names, a hidden one, a copy)."""
    if names is None:
        with open(os.path.join(out, 'renamed.tsv'), 'w', encoding='utf-8') as f:
            f.writelines('%s\t%s\n' % tuple(x) for x in r.get('renamed', ()))
    for k, what in (('left_out', 'names dropped from wrapped attribute lines in files that lack them'),
                    ('unreached', 'NAMES OUT OF REACH: a kept command names what its file lacks; Lean will stop there')):
        rows = sorted(set(map(tuple, r.get(k, ()))))
        if names is None:
            with open(os.path.join(out, k + '.tsv'), 'w', encoding='utf-8') as f:
                f.writelines('%s\t%s\t%d\t%s\n' % x for x in rows)
        if rows:
            print('%d %s (%d files)' % (len(rows), what, len({x[0] for x in rows})))
            for x in rows[:limit] if k == 'unreached' else ():
                print('  %s: %s:%d %s' % x)


def run_gen(cfg, g, P, kinds, names):
    """`gen`: write the plan's files (`names`: only those bundles and nodes); exits 1 on a file over the
    cap or a stale patch."""
    g.library_names = libnames.shared_names((libnames.library_names(leaninfo.workspace()) or set()) | foreign_names(cfg, g), g.pub)
    g.library_hider = library_hider(cfg, g, P)
    frozen_text = published_frozen(cfg, P, names) if 'bundles' in kinds else {}
    frozen_stubs = published_frozen_stubs(cfg, P, names) if 'stubs' in kinds else {}
    patches = json.load(open(os.path.expanduser(cfg['patches']))) if cfg.get('patches') else ()
    r = generate(g, P, cfg['out'], kinds,
                 names, cfg.get('external', ()), cfg.get('collapse_mathlib', True),
                 patches, repairs=recorded_repairs(cfg), frozen_text=frozen_text,
                 frozen_stubs=frozen_stubs, monomorphic=set(cfg.get('monomorphic', ())),
                 target_stubs=target_stubs(cfg, P), noncomputable=bool(cfg.get('noncomputable')),
                 keep_private_theorems=bool(cfg.get('keep_private_theorems')),
                 key=gen_key(cfg, P, kinds, names, frozen_text, frozen_stubs))
    for f in r['files']:
        print('%9d  %s' % (r['sizes'][f], f))
    for f, c in r['stale_repairs']:
        print('STALE REPAIR %s | %s' % (f, c.replace('\n', ' ')[:120]))
    for f in r['frozen_drift']:
        print('FROZEN %s: written as published; the generated text differs from it (the plan '
              'or a patch changed what this bundle would be; check what imports it)' % f)
    warn_leaks(g, P)
    report_fallbacks(g)
    for f in r['over_cap']:
        print('OVER 1 MiB', f)
    for f, n in r.get('long_lines_left', ()):
        print('LONG LINE %s:%d: over %d characters and not broken (a column-sensitive by/do/match/| or no '
              'space inside brackets); prove2.me\'s token scanner may time out on it (q259, q841), and split_run '
              'will not send a file with a line over %d (leantext.SCANNER_LINE_LIMIT): line-break it by carve '
              'patch' % (f, n, LONG_LINE, SCANNER_LINE_LIMIT))
    report_names(r, cfg['out'], names)
    # a patch no generated file contains is stale (a collision suffix `_r<hex>_<n>` that changed
    # with the snapshot, a statement folded away): a full gen fails on it, as filter_patches does
    # for port patches (oaiq-123); a partial gen cannot tell
    stale = unused_patches(patches, r['patches_unused']) if names is None and len(kinds) == 3 else []
    why = {pt['literal_old']: pt.get('why') for pt in patches}
    # q128: a patch whose only match is a frozen file written as published reached no copy at all
    stale += ['PATCH ON A FROZEN FILE ONLY: %r%s matches %s, which is frozen (published or being '
              'published) and written as published, without the patch. A live item cannot change; '
              'one that is not live (stopped before it went live) takes patches once carve_pipeline '
              'lists it in config frozen.thawed' % (o[:160], ' -- ' + why[o] if why.get(o) else '', f)
              for o, f in r['patches_frozen']] if names is None and len(kinds) == 3 else []
    for line in stale:
        print(line)
    if r['over_cap'] or stale:
        sys.exit(1)


def split_many(g, P, specs, cost, cfg, parts=2.0, skip_unsplittable=False):
    """split-piece over `specs` ('NODE[=PARTS],...'): (new plan, {node: new statements}, {node: why} unsplittable).
    With skip_unsplittable a piece with nothing to promote is noted and the others split (carve_pipeline; q153
    2026-11-09: one single-declaration piece stopped a round of 176); otherwise its CarveError propagates."""
    Q, done, unsplittable = P, {}, {}
    for spec in specs.split(','):
        n, _, k = spec.partition('=')
        if n not in Q['pieces']:
            raise C.CarveError('%s has no piece in the plan' % n)
        # split_piece compares the proof's own closure (fresh) with the target; the recorded keep also counts
        # the instances and attributed lemmas extra_roots adds, and a target from it could already be met
        # (q853: a 147 s piece asked for 2 parts promoted nothing)
        kit = C._PieceKit(g, Q, cost, cfg.get('chunker', 'bands'))
        target = kit.pcost(kit.fresh(n)) / max(float(k) if k else parts, 1.0)
        try:
            Q, new = C.split_piece(g, Q, n, target, cost, cfg.get('chunker', 'bands'),
                                   cfg.get('promote_private', ()),
                                   sorted(set(cfg.get('folded', ())) | set(cfg.get('no_promote', ()))))
        except C.CarveError as e:
            if not skip_unsplittable or 'nothing in its piece' not in str(e):
                raise
            unsplittable[n] = str(e)
            print('  %-60s unsplittable: %s' % (n, e))
            continue
        done[n] = new
        for m in [n] + new:
            print('  %-60s %7.2f planned s, %d declarations%s' % (
                m, Q['pieces'][m]['cost'], len(Q['pieces'][m]['keep']), ' (new statement)' if m != n else ''))
    return Q, done, unsplittable


def _make_plan_once(cfg, g, cost, frozen, folded, forced, demoted):
    P = C.make_plan(g, cfg['targets'], forced,
                       cfg.get('budget', 60),
                       cfg.get('piece_size', 700_000), cfg.get('bundle_budget', 90),
                       cfg.get('bundle_size', 650_000), cfg.get('band_width', 4), cost,
                       frozen, cfg.get('bundle_prefix', 'Bundle'),
                       external_defs=external_map(cfg, g),
                       statement_suffix=cfg.get('statement_suffix', ''),
                       external=cfg.get('external', ()),
                       piece_modules=cfg.get('piece_modules'),
                       local_defs=bool(cfg.get('local_defs')),
                       chunker=cfg.get('chunker', 'bands'),
                       pinned=cfg.get('pinned'),
                       bundles_import_statements=cfg.get('bundles_import_statements', True),
                       promote_private=cfg.get('promote_private', ()),
                       bundle_theorems=bundle_theorems(cfg, g),
                       promote_shared=cfg.get('promote_shared', False),
                       closure_slack=cfg.get('closure_slack'),
                       exclude=sorted(folded | set(cfg.get('no_promote', ())) | set(demoted)),
                       prelude=cfg.get('prelude_modules', ()))
    if cfg.get('isolate_modules'):
        P = C.isolate_modules(g, P, cfg['isolate_modules'], cost)
        for m, ns in C.torn_modules(g, P, cfg['isolate_modules']).items():
            print('WARNING: `isolate_modules` %s lies in %d bundles (%s): a published part cannot be joined' % (
                m, len(ns), ' '.join(ns)))
    if cfg.get('keep_together'):
        P = C.keep_together(g, P, cfg['keep_together'], cost)
    return P


def main(argv):
    if len(argv) < 3:
        sys.exit(__doc__)
    from p2mlib import runlock
    runlock.hold(runlock.dir_key('carve', argv[2]), 'carve.py ' + ' '.join(argv[1:]))
    cmd, cfg = argv[1], load_config(argv[2])
    rest = argv[3:]
    if cmd == 'graph':
        C.run_decl_graph(graph_path(cfg), cfg['prefix'], cfg['roots'], also=also_modules(cfg))
        mods = sorted(C.load_decl_graph(graph_path(cfg))[1])
        # LeanInfo elaborates each module (about its compile time): in parallel, `jobs` at a time
        # (default 3; the lean-cap wrapper bounds it anyway); results are cached, so a rerun only
        # reads the cache
        C.read_modules(cfg['src'], mods, int(cfg.get('jobs', 3)), lambda x: print(x, flush=True))
        g = load_graph(cfg)
        print('%d modules, %d declaration nodes' % (len(g.modules), len(g.nodes)))
        report_fallbacks(g)
        report_duplicates(g)
    elif cmd == 'split':
        g = load_graph(cfg)
        P = json.load(open(plan_path(cfg)))
        times = json.load(open(os.path.expanduser(rest[0])))
        limit = float(rest[rest.index('--limit') + 1]) if '--limit' in rest else 60.0
        only = rest[rest.index('--only') + 1].split(',') if '--only' in rest else None
        slow = bundles_to_split(P['bundles'], times, limit, only)
        if only and sorted(slow) != sorted(only):
            sys.exit('split --only: %s not measured over %g s (or not in the plan)' % (
                ', '.join(sorted(set(only) - set(slow))), limit))
        # a module of `isolate_modules` stays in one file (its definitions share lifted proofs): never cut it
        whole = [b['name'] for b in P['bundles'] if b['name'] in slow
                 and {g.nodes[k].module for k in b['nodes']} <= set(cfg.get('isolate_modules') or ())]
        whole += sorted((C.kept_together(P, cfg.get('keep_together')) & set(slow)) - set(whole))
        if whole and only:
            sys.exit('split --only: %s: kept whole by config `isolate_modules` or `keep_together`: cut the source instead' % (
                ', '.join(whole)))
        for n in whole:
            print('%s is over %g s but stays whole (`isolate_modules` or `keep_together`): cut its source instead' % (n, limit))
        slow = [n for n in slow if n not in whole]
        scale = cfg.get('time_scale', 1.5)
        overhead = cfg.get('import_overhead', 5.0)
        cost = C.calibrate_costs(costs(cfg, g), P['bundles'], times, scale, overhead)
        # calibrated costs leave out the import overhead, so the budget does too
        # --only (a stopped or late slow bundle): when the parts form a chain the top part keeps the old
        # name, so its importers keep their text (q172)
        Q = C.split_bundles(g, P, slow, cost, (limit - overhead) * scale, cfg.get('bundle_prefix'),
                            top_keeps_name=bool(only))
        probs = C.check_plan(g, Q)
        if probs:
            sys.exit('split plan inconsistent:\n' + '\n'.join(probs[:20]))
        backup = keep_backup(plan_path(cfg), '.pre_split')
        json.dump(P, open(backup, 'w'), indent=1)
        if Q.get('prelude'):
            C.import_prelude(Q, set(Q['prelude']))   # a re-split keeps every file on the prelude
        json.dump(Q, open(plan_path(cfg), 'w'), indent=1)
        old = {b['name'] for b in P['bundles']}
        for n in slow:
            print('split %s (%.0f s): %s' % (n, C.bundle_time(times, n)['secs'], ' '.join(
                b['name'] for b in Q['bundles'] if b['name'] == n or
                (b['name'] not in old and set(b['nodes']) <= set(next(x for x in P['bundles'] if x['name'] == n)['nodes'])))))
        print('%d bundles -> %d; old plan saved as %s' % (len(P['bundles']), len(Q['bundles']), backup))
        changed = changed_importer_files(P, Q, slow)
        if changed:
            print('importers whose imports change (%d): %s' % (len(changed), ' '.join(changed)))
            if only and thaw_importers(argv[2], changed):
                print('listed them in pipeline.json `thaw`: publish_early froze them, and gen must regenerate them')
    elif cmd == 'plan':
        g = load_graph(cfg)
        frozen = None
        if cfg.get('frozen'):
            frozen = (json.load(open(os.path.expanduser(cfg['frozen']['plan']))), cfg['frozen']['bundles'])
        # a folded statement is neither forced nor promoted: its importers' pieces are planned with
        # its proof inside them, as they will be after the fold (q160: forced live folded statements
        # made seven in-budget pieces that the fold summed into one of 271 s)
        folded = set(cfg.get('folded', ()))
        cost = costs(cfg, g)
        # a statement whose own bundles wait for its proof (a bundle imports a statement whose proof
        # reaches it) cannot be published: it is left unpromoted, or unforced, and the plan made again
        # (GRHLean 2026-11-27: eight rounds by hand after each re-plan). Recorded in the plan.
        demoted, unforced = [], []
        forced_now = [f for f in cfg.get('forced', ()) if f not in folded]
        while True:
            try:
                P = _make_plan_once(cfg, g, cost, frozen, folded, forced_now, demoted)
                break
            except C.Unpublishable as e:
                new = [n for n in e.names if n not in demoted]
                if not new or set(new) & set(cfg['targets']) or len(demoted) + len(unforced) >= 2000:
                    raise
                for n in new:
                    if n in forced_now:
                        forced_now.remove(n)
                        unforced.append(n)
                        print('WARNING: forced %s cannot be a statement (its own bundles wait for its proof): '
                              'not forced' % n, flush=True)
                    else:
                        demoted.append(n)
                        print('not promoted: %s (its own bundles wait for its proof)' % n, flush=True)
        if demoted or unforced:
            P['auto_no_promote'] = sorted(demoted)
            P['auto_unforced'] = sorted(unforced)
        if cfg.get('folded'):
            # a folded node the plan did not make a statement (it is `exclude`d from promotion) has
            # nothing to fold; it is still recorded as folded
            P = C.fold_statements(P, [n for n in cfg['folded'] if n in P['pieces']])
            P['folded'] = sorted(set(P.get('folded', [])) | set(cfg['folded']))
        if cfg.get('statement_suffixes'):
            P['statement_suffixes'] = {n: x for n, x in sorted(cfg['statement_suffixes'].items()) if n in P['pieces']}
        if cfg.get('proves'):
            P['proves'] = dict(sorted(cfg['proves'].items()))
            if cfg.get('proves_ids'):
                P['proves_ids'] = dict(sorted(cfg['proves_ids'].items()))
        out = rest[rest.index('-o') + 1] if '-o' in rest else plan_path(cfg)
        json.dump(P, open(out, 'w'), indent=1, sort_keys=True)
        worst = sorted(((p['cost'], n) for n, p in P['pieces'].items()), reverse=True)[:5]
        print('%d bundles, %d nodes, %d over budget, %d using sorry -> %s' % (
            len(P['bundles']), len(P['nodes']), len(P['over']), len(P['sorry']), out))
        for c, n in worst:
            print('  %7.1f s  %s' % (c, n))
        print_chains(g, P, cfg)
        print_entries(g, P, cost)
        probs = C.check_plan(g, P) + C.proves_problems(g, P)
        warn_leaks(g, P)
        report_duplicates(g)
        for k, us in sorted((P.get('max_only_universes') or {}).items()):
            print('WARNING: statement %s has universe(s) %s only under `max`: the verifier may answer '
                  'WA "stuck at solving universe constraint" (oaiq-124); fold it (carve.py fold) if '
                  'it is not a target, or restate it with every universe bare' % (k, ', '.join(us)))
        for p in probs[:40]:
            print('PROBLEM', p)
        if probs:
            sys.exit(1)
    elif cmd == 'fold':
        if not rest:
            sys.exit('fold: name the statements to fold')
        g, P = load_graph(cfg), json.load(open(plan_path(cfg)))
        Q = C.fold_statements(P, rest)
        probs = C.fold_problems(g, P, Q)
        if probs:
            sys.exit('folded plan inconsistent:\n' + '\n'.join(probs[:20]))
        json.dump(P, open(plan_path(cfg)[:-5] + '.pre_fold.json', 'w'), indent=1, sort_keys=True)
        if Q.get('prelude'):
            C.import_prelude(Q, set(Q['prelude']))   # a re-split keeps every file on the prelude
        json.dump(Q, open(plan_path(cfg), 'w'), indent=1, sort_keys=True)
        raw = json.load(open(argv[2]))
        raw['folded'] = sorted(set(raw.get('folded', [])) | set(rest))
        json.dump(raw, open(argv[2], 'w'), indent=1)
        changed = sorted(n for n, p in Q['pieces'].items() if p != P['pieces'].get(n))
        print('folded %s; pieces that change (resubmit them, --replaces their live proofs): %s' % (
            ' '.join(rest), ' '.join(changed)))
    elif cmd == 'check':
        g, P = load_graph(cfg), json.load(open(plan_path(cfg)))
        probs = C.check_plan(g, P)
        print_chains(g, P, cfg)
        print('\n'.join(probs) or 'plan OK')
        sys.exit(1 if probs else 0)
    elif cmd == 'gen':
        g, P = load_graph(cfg), json.load(open(plan_path(cfg)))
        what = rest[0] if rest and rest[0] in ('bundles', 'stubs', 'pieces', 'all') else 'all'
        names = set(rest[1:] if rest and rest[0] == what else rest) or None
        kinds = ('bundles', 'stubs', 'pieces') if what == 'all' else (what,)
        run_gen(cfg, g, P, kinds, names)
    elif cmd == 'split-piece':
        if not rest or rest[0].startswith('--'):
            sys.exit('split-piece: name the pieces (their nodes, comma-separated)')
        g, P = load_graph(cfg), json.load(open(plan_path(cfg)))
        parts = float(rest[rest.index('--parts') + 1]) if '--parts' in rest else 2.0
        cost = costs(cfg, g)
        try:
            Q, done, unsplittable = split_many(g, P, rest[0], cost, cfg, parts, '--skip-unsplittable' in rest)
        except C.CarveError as e:
            sys.exit('split-piece: %s' % e)
        if '--skip-unsplittable' in rest:
            print('UNSPLITTABLE_PIECES ' + json.dumps(unsplittable, sort_keys=True))
        if not done:
            print('SPLIT_PIECES {}')
            return
        probs = C.check_plan(g, Q)
        if probs:
            sys.exit('split-piece: plan inconsistent:\n' + '\n'.join(probs[:20]))
        backup = keep_backup(plan_path(cfg), '.pre_split_piece')
        json.dump(P, open(backup, 'w'), indent=1, sort_keys=True)
        if Q.get('prelude'):
            C.import_prelude(Q, set(Q['prelude']))   # a re-split keeps every file on the prelude
        json.dump(Q, open(plan_path(cfg), 'w'), indent=1, sort_keys=True)
        print('old plan saved as %s' % backup)
        if '--no-gen' not in rest:
            run_gen(cfg, g, Q, ('bundles', 'stubs', 'pieces'), set(done) | {m for v in done.values() for m in v})
        print('SPLIT_PIECES ' + json.dumps(done, sort_keys=True))
    elif cmd == 'rekeep':
        # re-derive pieces against the current statements (C.rekeep_pieces): NODES comma-separated or @FILE (JSON list)
        if not rest or rest[0].startswith('--'):
            sys.exit('rekeep: name the pieces (their nodes, comma-separated, or @FILE holding a JSON list)')
        names = json.load(open(rest[0][1:])) if rest[0].startswith('@') else rest[0].split(',')
        g, P = load_graph(cfg), json.load(open(plan_path(cfg)))
        Q, changed = C.rekeep_pieces(g, P, names, costs(cfg, g), cfg.get('chunker', 'bands'))
        if changed:
            probs = C.check_plan(g, Q)
            if probs:
                sys.exit('rekeep: plan inconsistent:\n' + '\n'.join(probs[:20]))
            backup = keep_backup(plan_path(cfg), '.pre_rekeep')
            json.dump(P, open(backup, 'w'), indent=1, sort_keys=True)
            if Q.get('prelude'):
                C.import_prelude(Q, set(Q['prelude']))   # a re-split keeps every file on the prelude
            json.dump(Q, open(plan_path(cfg), 'w'), indent=1, sort_keys=True)
            print('old plan saved as %s' % backup)
            for n in changed:
                print('  %-60s %7.2f -> %7.2f planned s, %d -> %d declarations' % (
                    n, P['pieces'][n]['cost'], Q['pieces'][n]['cost'], len(P['pieces'][n]['keep']),
                    len(Q['pieces'][n]['keep'])))
            if '--no-gen' not in rest:
                run_gen(cfg, g, Q, ('pieces',), set(changed))
        print('%d of %d piece(s) re-derived' % (len(changed), len(names)))
        print('REKEPT_PIECES ' + json.dumps(sorted(changed)))
    elif cmd == 'order':
        order = C.publish_order(json.load(open(plan_path(cfg))), cfg.get('external', ()))
        json.dump(order, open(os.path.join(cfg['work'], 'order.json'), 'w'), indent=1)
        for i, w in enumerate(order['waves']):
            print('wave %d (%d): %s' % (i, len(w), ' '.join(w)))
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main(sys.argv)
