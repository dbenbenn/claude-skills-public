#!/usr/bin/env python3
"""The small steps around carving a ported openai/math result (oai_port_modules.py,
oai_build_modules.py, then carve.py graph/plan/gen, carve_measure.py, carve.py split).

usage:
  carve_prep.py config DIR FOLDER ROOT TARGET [--def Definitions.Def_X ...] [--bundle-prefix P]
                       [--forced NAME ...] [--budget 37] [--overhead 0] [--ws WORKSPACE]
      DIR/config.json for the port in Solutions/FOLDER (root module Solutions.FOLDER.ROOT) and the
      published TARGET (an `external` target: its statement is already published), and
      DIR/build_adj.log: every DIR/build_elab*.log merged (later files win). Those logs come from
      oai_build_modules.py --elab-log, which already took the import overhead off, so by default
      nothing more is subtracted (HenonLaneEmden 2026-10-19: subtracting 2.8 s again floored
      nearly every module and pieces came out 5-7x over their estimates); --overhead takes off
      more (floor 0.1 s). external_defs: every declaration of each --def bundle, by full
      name (p2mlib.oaiport.bundle_decl_names); narrow it with `ext-defs` after `carve.py graph`.
      The old config's hand-set keys (patches, external_theorems, frozen, pinned, ...) are kept.
      A port carrying the StdSimplex shim (Solutions/FOLDER/StdSimplexCompat.lean) gets the published
      shim bundle (oaiport.STDSIMPLEX_BUNDLE, once in the workspace) as a --def automatically, and
      one carrying StdSimplexTopCompat.lean likewise gets oaiport.STDSIMPLEX_TOP_BUNDLE.
  carve_prep.py ext-defs CONFIG.json [--def Definitions.Def_X ...] [--names FILE] [--lean]
      after `carve.py graph`: external_defs = the bundles' declarations that are graph nodes
      (a field or constructor maps to its owner). --lean lists each bundle's constants with Lean
      (exact, one Lean run per bundle; waits for a lean-cap slot), --names reads them from a file
      (`NAME` or `NAME MODULE` per line); default: parsed from the bundle sources, with Lean asked
      for a bundle that has an anonymous instance (its name is Lean's to generate).
  carve_prep.py native-prep CONFIG.json [--times TIMES.jsonl]
      a native tree's step between `carve.py graph` and `plan` (carve_pipeline --native; p2mlib.nativecarve):
      the cost model's build log (config `build_logs`[0]) from each module's seconds in --times (a per-module
      measurement, `{"module", "build_s"}` a line), else those LeanInfo recorded when `graph` read it, less
      the 3 s import (refused while a module has neither), and config `no_promote` += the theorems resting on
      a published target of `proves`.
  carve_prep.py filter-patches PATCHES.json LEAN_ROOT OUT.json PREFIX [PREFIX ...]
                       [--compat-ns NS | --root-compat] [--compat FILE] [--header H.lean]
                       [--stdsimplex auto|structure|subtype|off] [--folder FOLDER] [--unif-integrable on|off]
      keep the single-file patches (oai_port.py) whose `old` occurs exactly `count` times over the
      modules under the prefixes AS oai_port_modules.py PATCHES THEM (after its import, header,
      core and compat rewrites, macro inlining and guard renames: pass it the same options), for
      oai_port_modules.py; lists the others. Single-file-only patches go too: `"route": "single"`
      or a universe-list reordering (merge.py's `universe` line; a module has its own). Mark a
      patch `"route": "modules"` to keep oai_port.py from applying it. --folder: the port's
      Solutions folder, which the rewritten imports name (mkpatches anchors a header hunk on them;
      oaiq-116); default FilterPatches.
  carve_prep.py publish-prep DIR SOURCE TAG[,TAG...] [--sync]
      DIR/publish/: out/ and work/{plan,order,times}.json copied, run.json,
      run_{1_bundles,2_statements,3_pieces}.json and run_early.json (run.json with the pieces gated
      by publish/release.json, which is removed: carve_pipeline's overlap mode), run_stream.json
      (run_early.json with the bundles and statements gated too: carve_pipeline's streaming measure) for split_run.py,
      MANIFEST.sha1; prose/ and explanations/ created empty (written by hand). --sync, for a publish/
      a publisher may be reading: nothing is removed, each new or changed file is replaced
      atomically, and when a bundle or statement file of publish/out/lib that is published or being
      published (carvepipeline.locked_files: frozen by publish_early, posted per the run state, or of a
      plan a running publisher may send) would change or vanish it exits 1 naming them, writing nothing.
  carve_prep.py bundle-prose PUBLISH_DIR TEMPLATE.md
      prose/<NAME>.md for every bundle: TEMPLATE with {NAME}, {MODULES} (the bundle's `-- module`
      markers), {IMPORTS} (its bundle imports) and {EXTRA} (extra_<NAME>.md beside the template).
  carve_prep.py prose-template DIR [--meta oai_meta.json] [--lean-root SRC/lean] [--force]
      after publish-prep, with no model call (p2mlib.prosetemplate): DIR/publish/prose/<slug>.md for
      every intermediate statement and prose/<NAME>.md for every bundle, explanations/<slug>.md
      for every piece proving an intermediate statement, from the plan, out/, work/decl_graph.jsonl
      and DIR/oai_meta.json ({"title", "date", "family", "commit" (full), "paper", "prefixes",
      optional "lean_root"}). The goal and every `forced` node are skipped and listed as needing
      written prose. A file that exists and is not an unchanged template (prose front matter
      `template:`, sha1 in .template.json) is kept unless --force. Run check-text after.
  carve_prep.py name-check CONFIG.json
      right after `carve.py gen`: every planned bundle and statement name already live on prove2.me
      with other text, looked up as split_run's dry run does (read-only); exits 1 listing them, so a
      clash costs minutes, not the hours of measuring before publish (oaiq-068, oaiq-074). With config
      `proves`, each published statement a target proves must be live, under the id of `proves_ids`.
  carve_prep.py check-text PUBLISH_DIR [--search FILE ...] [--allow NAME ...] [--kinds bundle,statement]
      explanation rules (p2mlib.explanation) for explanations/*.md; every Lean-looking name in
      backticks in prose/ and explanations/ must occur in out/, the --search files, Mathlib or Lean
      core (a dotted name also passes by its last component; the workspace modules the files
      import are searched too; --allow names a prose mention of a name this Mathlib lacks, such as
      OpenAI's original that a port replaced); a stub (out/lib/Thm_*.lean) may hold
      no comment (the platform refuses one, and a statement's text freezes); with PUBLISH_DIR/run.json,
      every item still to send must have its prose/<slug>.md or explanations/<slug>.md (MISSING:
      the goal's and forced items' are written by hand). --kinds limits the check to those items
      (without `piece`, explanations/ is not read; with only `piece`, prose/ is not). Exit 1 on a problem.
"""
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from p2mlib import oaiport as O  # noqa: E402

COMPAT = os.path.join(os.path.dirname(HERE), 'lean', 'compat_4_34.lean')

KEEP_KEYS = ('patches', 'external_theorems', 'frozen', 'pinned', 'extra_olean_modules', 'repaired',
             'instance_names', 'measured', 'bundles_import_statements', 'literal_patches', 'collapse_mathlib', 'library_namespaces')


def opt(argv, name, default=None):
    return argv[argv.index(name) + 1] if name in argv else default


def opts(argv, name):
    """Every value after each `name`, up to the next option."""
    out = []
    for i, a in enumerate(argv):
        if a == name:
            for b in argv[i + 1:]:
                if b.startswith('--'):
                    break
                out.append(b)
    return out


def positional(argv, valued, multi=()):
    skip = set()
    for i, a in enumerate(argv):
        if a in valued:
            skip.add(i + 1)
        if a in multi:
            for j in range(i + 1, len(argv)):
                if argv[j].startswith('--'):
                    break
                skip.add(j)
    return [a for i, a in enumerate(argv) if not a.startswith('--') and i not in skip]


def ws_of(argv):
    from p2mlib.workspace import workspace
    return opt(argv, '--ws') or workspace()


# ---------------------------------------------------------------- config

def merged_build_log(d, overhead):
    times = {}
    for f in sorted(glob.glob(os.path.join(d, 'build_elab*.log'))):
        for l in open(f, encoding='utf-8'):
            m = re.search(r'Built (\S+) \(([0-9.]+)s\)', l)
            if m:
                times[m.group(1)] = float(m.group(2))
    return ''.join('✔ [1/1] Built %s (%.1fs)\n' % (m, max(t - overhead, 0.1)) for m, t in times.items())


GENERATED = ('Compat.lean', O.STDSIMPLEX_MODULE + '.lean', O.STDSIMPLEX_TOP_MODULE + '.lean')


def port_modules(ws, folder):
    root = os.path.join(ws, 'Solutions', folder)
    return {'Solutions.%s.%s' % (folder, os.path.relpath(os.path.join(dp, f), root)[:-5].replace(os.sep, '.'))
            for dp, _, fs in os.walk(root) for f in fs if f.endswith('.lean') and f not in GENERATED}


def cached_build_lines(d, ws, folder, overhead):
    """Build-log lines for the port's modules the build logs lack, from the compile time LeanInfo cached
    (less oai_build_modules' 3 s import overhead, as --elab-log takes it off): a build before 2026-10-29
    kept only its last round's modules (oaiq-047: 37 of 1258; the cache had 1221 of the rest)."""
    import oai_build_modules as BM
    have = set(re.findall(r'Built (\S+) \(', merged_build_log(d, overhead)))
    cached, out = BM.cached_build_secs(ws, folder), []
    for m in sorted(port_modules(ws, folder) - have):
        secs = cached(m)
        if secs:
            out.append('✔ [1/1] Built %s (%.1fs)\n' % (m, max(secs - 3.0 - overhead, 0.1)))
    return ''.join(out)


def check_build_log_coverage(adj, ws, folder, least=0.5, small=20):
    """Exit when the merged build log times fewer than `least` of the port's modules: the cost model takes 2 s
    for a module it has no time for, so the plan is blind (oaiq-092: modules built in place had none; three
    bundles measured 98-266 s against 55 s and calibrate re-planned twice to the same plan). Ports under
    `small` modules are left alone."""
    mods = port_modules(ws, folder)
    if len(mods) < small:
        return
    timed = set(re.findall(r'Built (\S+) \(', adj)) & mods
    if len(timed) < least * len(mods):
        sys.exit('build_elab*.log and the LeanInfo cache time only %d of %d modules of Solutions.%s, so the cost model would take 2 s '
                 'for the rest and plan blind (oaiq-092). Rebuild through the pipeline: `--redo build` (after '
                 'repairs made in place, first delete .lake/build/lib/lean/Solutions/%s and '
                 '.lake/build/ir/Solutions/%s so every module is built and timed)'
                 % (len(timed), len(mods), folder, folder, folder))


def bundle_names(ws, defmods):
    """{full name: module} of what each bundle declares, parsed from its source."""
    ext = {}
    for m in defmods:
        names, _ = O.bundle_decl_names(open(os.path.join(ws, *m.split('.')) + '.lean', encoding='utf-8').read())
        for n in names:
            ext[n] = m
    return ext


def bundle_constants(ws, defmods):
    """bundle_names, plus, for a bundle with an anonymous instance, every constant Lean lists for
    it: an anonymous instance's name is Lean's to generate (DiamondDistortion 2026-10-19: the
    published bundle's `instance : Nonempty T.Family` is SegmentSystem.instNonemptyFamily, which
    the port also declares). A `deriving` clause or `deriving instance` command names its instances
    the same way (q361: Def_EditApproximation's instDecidableEqTargetInterval, re-derived in our
    bundle, broke simp lemmas over the published instance)."""
    ext = {}
    for m in defmods:
        text = open(os.path.join(ws, *m.split('.')) + '.lean', encoding='utf-8').read()
        names, anon = O.bundle_decl_names(text)
        for n in names:
            ext[n] = m
        if anon or re.search(r'\bderiving\b', text):
            for n in lean_constants(ws, m):
                ext.setdefault(n, m)
    return ext


def make_config(d, folder, root, target, defmods=(), bundle_prefix=None, forced=(), budget=37,
                overhead=0.0, ws=None, old=None):
    d = os.path.abspath(d)
    defmods = list(defmods)
    # the port carries the StdSimplex shim (oai_port_modules.py) and the shim is published: its
    # declarations are external, so the carve imports the bundle instead of re-publishing them
    shim_bundle = os.path.join(ws, *O.STDSIMPLEX_BUNDLE.split('.')) + '.lean'
    if (os.path.exists(os.path.join(ws, 'Solutions', folder, O.STDSIMPLEX_MODULE + '.lean'))
            and os.path.exists(shim_bundle) and O.STDSIMPLEX_BUNDLE not in defmods):
        print('the port uses the StdSimplex shim: external definitions from', O.STDSIMPLEX_BUNDLE)
        defmods.append(O.STDSIMPLEX_BUNDLE)
    top_bundle = os.path.join(ws, *O.STDSIMPLEX_TOP_BUNDLE.split('.')) + '.lean'
    if (os.path.exists(os.path.join(ws, 'Solutions', folder, O.STDSIMPLEX_TOP_MODULE + '.lean'))
            and os.path.exists(top_bundle) and O.STDSIMPLEX_TOP_BUNDLE not in defmods):
        print('the port uses the StdSimplexTop shim: external definitions from', O.STDSIMPLEX_TOP_BUNDLE)
        defmods.append(O.STDSIMPLEX_TOP_BUNDLE)
    adj = merged_build_log(d, overhead) + cached_build_lines(d, ws, folder, overhead)
    check_build_log_coverage(adj, ws, folder)
    open(os.path.join(d, 'build_adj.log'), 'w', encoding='utf-8').write(adj)
    cfg = {'src': ws, 'roots': ['Solutions.%s.%s' % (folder, root)], 'prefix': 'Solutions.' + folder,
           'targets': [target], 'forced': list(forced), 'external': [target],
           'external_defs': dict(sorted(bundle_names(ws, defmods).items())),
           'work': d + '/work', 'out': d + '/out',
           'bundle_prefix': bundle_prefix or re.sub(r'\W', '', folder.upper())[:10],
           'budget': budget, 'piece_size': 700000, 'bundle_budget': budget, 'bundle_size': 650000,
           # measured -j1 piece time / estimate with these logs: 1.09-1.37 on WeakPinned's five
           # pieces and DiamondDistortion's (2026-10-19)
           # OpenAI's own Mathlib imports (q153 2026-11-08: `import Mathlib` alone peaks at 6,551 MiB of the verifier's
           # ~7 GiB); a carve configured before keeps its value (KEEP_KEYS)
           'time_scale': 1.2, 'collapse_mathlib': False, 'chunker': 'schedule', 'statement_suffix': '',
           'build_logs': [d + '/build_adj.log'], 'jobs': 1}
    for k in KEEP_KEYS:
        if old and k in old:
            cfg[k] = old[k]
    return cfg


def cmd_config(argv):
    multi = ('--def', '--forced')
    pos = positional(argv, ('--bundle-prefix', '--budget', '--overhead', '--ws'), multi)
    if len(pos) != 4:
        sys.exit(__doc__)
    d, folder, root, target = pos
    ws = ws_of(argv)
    p = os.path.join(d, 'config.json')
    old = json.load(open(p)) if os.path.exists(p) else None
    cfg = make_config(d, folder, root, target, opts(argv, '--def'), opt(argv, '--bundle-prefix'),
                      opts(argv, '--forced'), float(opt(argv, '--budget', 37)),
                      float(opt(argv, '--overhead', 0.0)), ws, old)
    json.dump(cfg, open(p, 'w'), indent=1, ensure_ascii=False)
    print('%s: %d external definitions, budget %s' % (p, len(cfg['external_defs']), cfg['budget']))


# ---------------------------------------------------------------- external definitions

LEAN_NAMES = '''import {m}
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{m} | throwError "no module"
  for (n, _) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then IO.println n
'''


def lean_constants(ws, m):
    """Every non-internal constant module `m` declares: one Lean run, waiting its turn in the machine's Lean
    queue, whose answer is kept by the hash of the compiled module (a published bundle's never changes, and
    every carve that extends one asked again)."""
    kept = None
    olean = os.path.join(ws, '.lake', 'build', 'lib', 'lean', *m.split('.')) + '.olean'
    if os.path.exists(olean):
        h = hashlib.sha256((LEAN_NAMES + m + '\n').encode())
        with open(olean, 'rb') as f:
            h.update(f.read())
        kept = os.path.join(os.path.expanduser('~/.cache/p2m/lean_constants'), h.hexdigest() + '.json')
        if os.path.exists(kept):
            return json.load(open(kept, encoding='utf-8'))
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write(LEAN_NAMES.format(m=m))
    try:
        r = subprocess.run(['lake', 'env', 'lean', f.name], cwd=ws, capture_output=True, text=True)
    finally:
        os.remove(f.name)
    if r.returncode:
        sys.exit('listing %s failed:\n%s' % (m, (r.stdout + r.stderr)[-1500:]))
    names = [l.strip() for l in r.stdout.split('\n') if l.strip() and 'lean-cap' not in l]
    if kept and names:
        os.makedirs(os.path.dirname(kept), exist_ok=True)
        _atomic_write(kept, json.dumps(names, ensure_ascii=False))
    return names


def graph_external_defs(names, owner, nodes):
    """{name: module} -> {graph node: module}: a child name maps to its owner node."""
    ext = {}
    for n, m in names.items():
        k = owner.get(n, n)
        if k in nodes:
            ext[k] = m
    for k in nodes:
        # a `private` declaration is the node `_private.<module>.<n>.<name>`; the published bundle
        # (the carver drops `private`) declares plain `<name>`
        mm = re.match(r'_private\.(?:\w+\.)+?\d+\.(.+)$', k) if k.startswith('_private.') else None
        if mm and mm.group(1) in names and k not in ext:
            ext[k] = names[mm.group(1)]
    return dict(sorted(ext.items()))


def cmd_ext_defs(argv):
    import importlib.util
    pos = positional(argv, ('--names', '--ws'), ('--def',))
    if len(pos) != 1:
        sys.exit(__doc__)
    spec = importlib.util.spec_from_file_location('carve_cli', os.path.join(HERE, 'carve.py'))
    cv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cv)
    cfg = cv.load_config(pos[0])
    defmods = opts(argv, '--def') or sorted(set((cfg.get('external_defs') or {}).values()))
    if '--names' in argv:
        names = {}
        for l in open(opt(argv, '--names'), encoding='utf-8'):
            w = l.split()
            if w:
                names[w[0]] = w[1] if len(w) > 1 else defmods[0]
    elif '--lean' in argv:
        names = {n: m for m in defmods for n in lean_constants(cfg['src'], m)}
    else:
        names = bundle_constants(cfg['src'], defmods)
    g = cv.load_graph(cfg)
    raw = json.load(open(pos[0]))
    raw['external_defs'] = graph_external_defs(names, g.owner, g.nodes)
    json.dump(raw, open(pos[0], 'w'), indent=1, ensure_ascii=False)
    print(len(raw['external_defs']), 'external definitions')


# ---------------------------------------------------------------- a native tree (carve_pipeline --native)

def native_graph(cfg):
    import importlib.util
    spec = importlib.util.spec_from_file_location('carve_cli', os.path.join(HERE, 'carve.py'))
    cv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cv)
    return cv.load_graph(cfg)


def native_secs(ws):
    """module -> the seconds LeanInfo recorded when `carve.py graph` elaborated it (the per-module
    measurement: one module at a time with config `jobs` 1), or None."""
    import oai_build_modules as BM
    return BM.cached_build_secs(ws, None)


def cmd_native_prep(argv):
    from p2mlib import carve as C, nativecarve as NC
    pos = positional(argv, ('--ws', '--times'))
    if len(pos) != 1:
        sys.exit(__doc__)
    raw = json.load(open(pos[0], encoding='utf-8'))
    cfg = dict(raw, src=os.path.expanduser(raw['src']), work=os.path.expanduser(raw['work']))
    g = native_graph(cfg)
    prefix = cfg['prefix']
    mods = [m for m in g.modules if m == prefix or m.startswith(prefix + '.')]
    cached = native_secs(cfg['src'])
    measured = NC.read_times(argv[argv.index('--times') + 1]) if '--times' in argv else {}
    text, missing = NC.build_lines(mods, lambda m: measured.get(m) or cached(m))
    if measured:
        print('times: %d from %s, %d from LeanInfo' % (sum(1 for m in mods if m in measured),
                                                       argv[argv.index('--times') + 1],
                                                       sum(1 for m in mods if m not in measured and m not in missing)))
    if missing:
        sys.exit('%d of %d modules have no recorded elaboration time (%s%s): the cost model would take 2 s for each '
                 'and plan blind (oaiq-092). `carve.py graph` records them as it elaborates each module; a module '
                 'changed or rebuilt since is not in the LeanInfo cache: resume with `--redo graph`'
                 % (len(missing), len(mods), ', '.join(missing[:5]), ', ...' if len(missing) > 5 else ''))
    log = os.path.expanduser((cfg.get('build_logs') or [os.path.join(os.path.dirname(os.path.abspath(pos[0])),
                                                                     'build_adj.log')])[0])
    _atomic_write(log, text)
    total = sum(C.parse_build_log(text).values())
    print('%s: %d modules timed, %.0f s net of the %.0f s import each' % (log, len(mods), total, NC.IMPORT_OVERHEAD))
    keep = NC.target_no_promote(g, cfg.get('proves') or {}, C.target_users)
    if keep:
        raw['no_promote'] = sorted(set(raw.get('no_promote') or ()) | set(keep))
        print('no_promote: %d theorem(s) rest on a published target and stay inside its piece: %s'
              % (len(keep), ', '.join(keep[:20]) + (', ...' if len(keep) > 20 else '')))
    raw['external_defs'] = raw.get('external_defs') or {}
    _atomic_write(pos[0], json.dumps(raw, indent=1, ensure_ascii=False))


def proves_id_problems(cfg, existing):
    """Problems with a native carve's `proves` on the live platform: each published statement must be live,
    and its id must begin with the one given (`proves_ids`, from --proves LOCAL=PUBLISHED@ID): the goal's
    piece is submitted against that theorem and no other. `existing(kind, name)` is splitrun's lookup."""
    out = []
    ids = cfg.get('proves_ids') or {}
    for local, name in sorted((cfg.get('proves') or {}).items()):
        rec = existing('statement', name)
        if not rec:
            out.append('%s: the statement %s it is to prove is not live on prove2.me' % (local, name))
        elif ids.get(name) and not str(rec.get('id') or '').startswith(ids[name]):
            out.append('%s: the live statement %s has id %s, not %s (--proves): the wrong statement, or a stale id'
                       % (local, name, rec.get('id'), ids[name]))
    return out


# ---------------------------------------------------------------- patches

_IDENT = re.compile(r"[\w'!?\u2080-\u209c]")    # a character that continues a Lean identifier


def cut_identifier(old, texts):
    """An occurrence of `old` that starts or ends inside a longer identifier, as a short snippet, or
    None. oaiq-040: `... hpos` also matched the start of `hpositive`, and the port wrote `hpos 3itive`."""
    head, tail = bool(_IDENT.match(old[:1])), bool(_IDENT.match(old[-1:]))
    if not (head or tail):
        return None
    for t in texts:
        i = t.find(old)
        while i >= 0:
            j = i + len(old)
            if (tail and _IDENT.match(t[j:j + 1])) or (head and i and _IDENT.match(t[i - 1])):
                return t[max(i - 10, 0):j + 12].replace('\n', ' ')
            i = t.find(old, i + 1)
    return None


def filter_patches(patches, texts, detail=None):
    """(kept, [(count, patch)] dropped): a patch is kept when its `old` occurs exactly `count`
    times over the texts (a list, or {name: text}), after the kept patches before it are applied
    (a later patch may amend an earlier one's output). A single-file-only patch
    (oaiport.single_file_only: `"route": "single"`, or a universe-list reordering for merge.py's
    `universe` line) is dropped as ('single-file only', patch). `detail`, a list, gets
    (patch, {module: occurrences}) for each patch dropped for its count (modules numbered 0.. for a
    plain list), counted at the same point as the drop. A patch whose `old` starts or ends inside a
    longer identifier somewhere is dropped as ('cuts an identifier: SNIPPET', patch): end it at a
    delimiter."""
    names = list(texts) if isinstance(texts, dict) else list(range(len(texts)))
    texts = list(texts.values()) if isinstance(texts, dict) else list(texts)
    keep, drop = [], []
    for p in patches:
        if O.single_file_only(p):
            drop.append(('single-file only', p))
            continue
        at = [O.in_module(p, k) for k in names]
        cut = cut_identifier(p['old'], [t for t, a in zip(texts, at) if a])
        if cut is not None:
            drop.append(('cuts an identifier: ...%s...' % cut, p))
            continue
        n = sum(t.count(p['old']) for t, a in zip(texts, at) if a)
        if n == p.get('count', 1):
            keep.append(p)
            texts = [t.replace(p['old'], p['new']) if a else t for t, a in zip(texts, at)]
        else:
            drop.append((n, p))
            if detail is not None:
                detail.append((p, {k: t.count(p['old']) for k, t, a in zip(names, texts, at) if a and t.count(p['old'])}))
    return keep, drop


def port_filter_patches(patches, sources, compat_text, compat_ns='OAI', header='', stdsimplex='auto', detail=None,
                        folder='FilterPatches', notes=None, unifint='off', privacy='off', aux='off'):
    """filter_patches against the text oai_port_modules.py patches: the modules after its import,
    header, core and compat rewrites (oaiport.module_texts), never OpenAI's raw source
    (ComparatorModel 2026-10-24: the `| zero` case core_rewrites then added counted 0 there and was
    dropped; CubeShuffle: a patch the compat aliases made redundant was kept). `folder` is the port's
    Solutions folder: the rewritten imports name it, and a patch mkpatches anchored on the header
    (`import Solutions.<FOLDER>.X` + the linter lines) counted 0 under a placeholder (oaiq-116). `notes`, a dict,
    gets {patch old: oaiport.patch_drop_note} for each patch dropped for its count with fewer occurrences
    than it says (oaiq-090: which port rule now rewrites its site, or that the site's text changed)."""
    pre = {}
    texts = O.module_texts(sources, 'Solutions.' + folder, compat_text, compat_ns, header, stdsimplex, pre=pre,
                           unifint=unifint, privacy=privacy, aux=aux)
    det = [] if detail is None else detail
    keep, drop = filter_patches(patches, texts, det)
    if notes is not None:
        for p, per in det:
            if sum(per.values()) < p.get('count', 1):
                notes[p['old']] = O.patch_drop_note(p['old'], pre, texts)
    return keep, drop


def cmd_filter_patches(argv):
    pos = positional(argv, ('--compat-ns', '--compat', '--header', '--stdsimplex', '--compat-imports', '--folder',
                            '--unif-integrable', '--module-privacy', '--aux-proofs'))
    if len(pos) < 4:
        sys.exit(__doc__)
    src, lean_root, out, prefixes = pos[0], pos[1], pos[2], pos[3:]
    srcs = O.module_sources(lean_root, prefixes)
    compat = open(opt(argv, '--compat', COMPAT), encoding='utf-8').read()
    ns = None if '--root-compat' in argv else opt(argv, '--compat-ns', 'OAI')
    header = open(opt(argv, '--header'), encoding='utf-8').read() if '--header' in argv else ''
    detail, notes = [], {}
    try:
        keep, drop = port_filter_patches(json.load(open(src)), srcs, compat, ns, header,
                                         opt(argv, '--stdsimplex', 'auto'), detail,
                                         opt(argv, '--folder', 'FilterPatches'), notes,
                                         opt(argv, '--unif-integrable', 'off'), opt(argv, '--module-privacy', 'off'),
                                         opt(argv, '--aux-proofs', 'off'))
    except O.PortError as e:
        sys.exit(str(e))
    for n, p in drop:
        print('dropped (%s): %r' % (n if isinstance(n, str) else '%d occurrences' % n, p['old'][:70]))
        if p['old'] in notes:
            print('  why: ' + notes[p['old']])
    print('kept', len(keep), 'of', len(keep) + len(drop))
    # a patch dropped for its count is a patch the port would silently lack (six batches ran an
    # unpatched port that way): fail unless the patch says it may drop ("allow_drop": true).
    # Single-file-only drops are deliberate and stay quiet.
    cuts = [(n, p) for n, p in drop if isinstance(n, str) and n.startswith('cuts an identifier') and not p.get('allow_drop')]
    for n, p in cuts:
        print('PATCH CUTS AN IDENTIFIER: %r\n  %s; end `old` at a delimiter' % (p['old'][:200], n), file=sys.stderr)
    bad = [(p, per) for p, per in detail if not p.get('allow_drop')]
    if cuts and not bad:
        sys.exit('%d patch(es) would rewrite part of a longer identifier. Nothing written.' % len(cuts))
    if bad:
        for p, per in bad:
            print('PATCH DROPPED: %r\n  expected count %s, found %s\n  occurrences per module: %s%s' % (
                p['old'][:200], p.get('count', 1), sum(per.values()),
                ', '.join('%s: %d' % kv for kv in sorted(per.items())) or 'none in any module',
                '\n  why: ' + notes[p['old']] if p['old'] in notes else ''), file=sys.stderr)
        sys.exit('%d patch(es) dropped for their count; fix the patch (old/count) or mark it "allow_drop": true. '
                 'Nothing written.' % len(bad))
    json.dump(keep, open(out, 'w'), ensure_ascii=False, indent=1)


# ---------------------------------------------------------------- publishing

def _atomic_write(path, data):
    """Write bytes or text to path through a temporary file and os.replace: a reader (a running
    publisher) sees the old file or the new one, never a half-written one."""
    tmp = '%s.tmp%d' % (path, os.getpid())
    with open(tmp, 'wb') as f:
        f.write(data.encode('utf-8') if isinstance(data, str) else data)
    os.replace(tmp, path)


def published_drift(lib, published_lib):
    from p2mlib.carvepipeline import published_drift as drift
    return drift(lib, published_lib)


PUBLISH_JOBS = 48   # bundles and statements in flight at once (was 4; q153, 2026-11-07: 177 bundles and 79
                    # statements ready waited for 4 slots, ~1.75 bundles live a minute; dbenbenn: no rate limits).
                    # 12 -> 48 on 2026-12-16 (q841 ZagierMZV, dbenbenn): with 12, ~228 ready statements waited and
                    # ~1.8 a minute went live; with 48 the server compiled 10 of ours at once, ~13 a minute went
                    # live, the time from submit to live did not grow (median 4.4 min) and no new failures came.


def publish_prep(d, source, tags, sync=False):
    d = os.path.abspath(d)
    P = os.path.join(d, 'publish')
    for x in ('prose', 'explanations'):
        os.makedirs(os.path.join(P, x), exist_ok=True)
    for f in ('plan.json', 'times.json'):
        if not os.path.exists(os.path.join(d, 'work', f)):
            sys.exit('no work/%s: run carve.py plan/gen and carve_measure.py first' % f)
    release = os.path.join(P, 'release.json')
    if sync and os.path.isdir(os.path.join(P, 'out')):
        # only what is published or being published is frozen: publish/out/lib also keeps the files of
        # earlier plans the publisher never sent (oaiq-122: 9 of 227 refused a re-plan reusing their names)
        from p2mlib.carvepipeline import locked_files, publisher_running_at
        locked = locked_files(d, publisher_running_at(d))
        drift = [f for f in published_drift(os.path.join(d, 'out', 'lib'), os.path.join(P, 'out', 'lib')) if f in locked]
        if drift:
            sys.exit('publish-prep --sync: %d bundle/statement file(s) of publish/out/lib would change or vanish: %s.\n'
                     'They are published or being published, so they are frozen: undo what changed them (a '
                     'carve patch must not touch a bundle or statement once it publishes; a re-plan keeps '
                     'them with config `frozen` and `forced`). Nothing was written.' % (len(drift), ', '.join(drift[:20])))
        writes = []
        for sub in ('lib', 'solutions'):
            src, dst = os.path.join(d, 'out', sub), os.path.join(P, 'out', sub)
            os.makedirs(dst, exist_ok=True)
            for f in sorted(os.listdir(src)):
                data = open(os.path.join(src, f), 'rb').read()
                q = os.path.join(dst, f)
                if not os.path.exists(q) or open(q, 'rb').read() != data:
                    writes.append((q, data))
        old_plan = os.path.join(P, 'plan.json')
        same_plan = os.path.exists(old_plan) and \
            open(old_plan, 'rb').read() == open(os.path.join(d, 'work', 'plan.json'), 'rb').read()
        # nothing is sent while files change under it: the pipeline releases it again after its checks. A
        # sync that changes nothing keeps the release (the streaming publisher goes on: carve_pipeline)
        if (writes or not same_plan) and os.path.exists(release):
            os.remove(release)
        for q, data in writes:
            _atomic_write(q, data)
    else:
        if os.path.exists(release):
            os.remove(release)
        if os.path.exists(os.path.join(P, 'out')):
            shutil.rmtree(os.path.join(P, 'out'))
        shutil.copytree(os.path.join(d, 'out'), os.path.join(P, 'out'))
    for f in ('plan.json', 'times.json'):
        _atomic_write(os.path.join(P, f), open(os.path.join(d, 'work', f), 'rb').read())
    # the publish order, from the plan itself (HenonLaneEmden 2026-10-19: carve.py order had not
    # run, and a stale order.json could disagree with the plan)
    from p2mlib import carve as C
    plan = json.load(open(os.path.join(d, 'work', 'plan.json')))
    _atomic_write(os.path.join(P, 'order.json'), json.dumps(C.publish_order(plan, plan.get('external', ())), indent=1))
    base = {'plan': P + '/plan.json', 'out': P + '/out', 'prose': P + '/prose',
            'explanations': P + '/explanations', 'state': P + '/run_state.json',
            'log': P + '/PROGRESS.log', 'source': source, 'tags': tags, 'jobs': PUBLISH_JOBS,
            'frozen_lib': os.path.join(d, 'published', 'lib')}   # a heartbeat raise updates the frozen copy too
    conf = os.path.join(d, 'config.json')
    parents = (json.load(open(conf, encoding='utf-8')) if os.path.exists(conf) else {}).get('parents')
    if parents:                                     # an extension: the parent's publisher sends its own items
        base['parents'] = parents
    _atomic_write(os.path.join(P, 'run.json'), json.dumps(base, indent=1, ensure_ascii=False))
    for i, k, nm in ((1, 'bundle', 'bundles'), (2, 'statement', 'statements'), (3, 'piece', 'pieces')):
        _atomic_write(os.path.join(P, 'run_%d_%s.json' % (i, nm)), json.dumps(dict(base, kinds=[k]), indent=1,
                                                                              ensure_ascii=False))
    # carve_pipeline's overlap mode: bundles and statements go while pieces are measured; the pieces
    # wait for release.json, written for this plan once they are measured and checked
    _atomic_write(os.path.join(P, 'run_early.json'), json.dumps(dict(base, release=release), indent=1,
                                                                ensure_ascii=False))
    # with --publish, bundles and statements stream too: each goes once measured and calibrated, as
    # release.json `items` lists it (dbenbenn 2026-11-07: catch problems earlier)
    _atomic_write(os.path.join(P, 'run_stream.json'), json.dumps(dict(base, release=release, gate_items=True),
                                                                 indent=1, ensure_ascii=False))
    files = sorted('out/lib/' + f for f in os.listdir(os.path.join(P, 'out', 'lib'))) + \
        sorted('out/solutions/' + f for f in os.listdir(os.path.join(P, 'out', 'solutions')))
    import hashlib
    man = ''.join('%s  %s\n' % (hashlib.sha1(open(os.path.join(P, f), 'rb').read()).hexdigest(), f)
                  for f in files)
    _atomic_write(os.path.join(P, 'MANIFEST.sha1'), man)
    return P, man


def bundle_prose(plan, lib, template, extra_dir):
    """{bundle name: prose text}."""
    out = {}
    for b in plan['bundles']:
        n = b['name']
        txt = open(os.path.join(lib, 'Def_%s.lean' % n), encoding='utf-8').read()
        mods = sorted(set(m.split('.')[-1] for m in re.findall(r'^-- module (\S+)', txt, re.M)) - {'Compat'})
        imps = b['imports']
        imp = ('It also imports the bundle%s %s of this split.' % (
            's' if len(imps) > 1 else '', ', '.join('`%s`' % i for i in imps))) if imps \
            else 'It imports no other bundle of this split.'
        ex = os.path.join(extra_dir, 'extra_%s.md' % n)
        extra = open(ex, encoding='utf-8').read() if os.path.exists(ex) else ''
        out[n] = template.replace('{NAME}', n).replace('{MODULES}', ', '.join('`%s`' % m for m in mods)) \
            .replace('{IMPORTS}', imp).replace('{EXTRA}', extra)
    return out


def cmd_bundle_prose(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    P, tp = argv
    plan = json.load(open(os.path.join(P, 'plan.json')))
    for n, t in bundle_prose(plan, os.path.join(P, 'out', 'lib'), open(tp, encoding='utf-8').read(),
                             os.path.dirname(os.path.abspath(tp))).items():
        open(os.path.join(P, 'prose', n + '.md'), 'w', encoding='utf-8').write(t)
        print(n)


# ---------------------------------------------------------------- checking the text

IDENT = re.compile(r"[A-Za-z_][\w'.₀-₉ᵢ]*")
SKIP = {'theorem', 'lemma', 'def', 'fun', 'by', 'sorry', 'axiom', 'import', 'Type', 'Prop', 'True', 'False',
        'solution', 'type_of', 'set_option', 'rfl', 'simp', 'true', 'false'}


def rg_exe():
    # rg is the claude binary run with argv[0] = rg here; else a real rg on PATH
    for p in (os.environ.get('CLAUDE_CODE_EXECPATH'), os.path.expanduser('~/.local/bin/claude')):
        if p and os.path.exists(p):
            return p
    return shutil.which('rg')


def library_lookup(ws, roots, rg, path):
    """in_library(name) for check-text: is `name` a word in Mathlib's or Lean's sources (rg)? Answers persist in `path`
    while the workspace's lake-manifest.json is unchanged; `.save()` writes them. q153 (2026-11-08): check_text re-ran
    ~22 min after every split round, one rg over Mathlib per name, and releases waited for it each time."""
    try:
        key = hashlib.sha1(open(os.path.join(ws, 'lake-manifest.json'), 'rb').read() + repr(roots).encode()).hexdigest()
    except OSError:
        key = None
    try:
        old = json.load(open(path))
        seen = old['seen'] if key and old.get('key') == key else {}
    except (OSError, ValueError, KeyError):
        seen = {}

    def in_library(name):
        if name not in seen:
            seen[name] = bool(rg) and any(subprocess.run(['rg', '-q', '-w', '-F', name, r], executable=rg).returncode == 0
                                          for r in roots)
        return seen[name]

    def save():
        if key:
            tmp = path + '.tmp'
            json.dump({'key': key, 'seen': seen}, open(tmp, 'w'))
            os.replace(tmp, path)
    in_library.save = save
    return in_library


def library_roots(ws):
    roots = [os.path.join(ws, '.lake', 'packages', 'mathlib', 'Mathlib')]
    try:
        tc = open(os.path.join(ws, 'lean-toolchain')).read().strip().replace('/', '--').replace(':', '---')
        roots.append(os.path.expanduser('~/.elan/toolchains/%s/src/lean' % tc))
    except OSError:
        pass
    return [r for r in roots if os.path.isdir(r)]


def stub_comments(texts):
    """Names of the stubs ({name: text}) holding a comment."""
    return sorted(n for n, t in texts.items() if re.search(r'/-|--', t))


_WORD = re.compile(r'\w')


def _word_at(text, i):
    return 0 <= i < len(text) and _WORD.match(text[i]) is not None


_RUN = re.compile(r"[\w'.]+")
_NUMERAL = re.compile(r"[\d.]+$")


def word_index(texts):
    r"""The distinct maximal runs of [\w'.] in `texts`, one per line, pure numerals left out: has_word and has_word_p
    answer on it as on the texts themselves (a name is made of these characters, so each match lies inside one run,
    and its boundaries are decided there; a numeral holds no name). q153 (2026-11-08): check_text scanned 567 MB of
    generated Lean up to four times per distinct name, over 30 min after every split round."""
    seen = set()
    for t in texts:
        seen.update(r for r in _RUN.findall(t) if not _NUMERAL.match(r))
    return '\n'.join(sorted(seen))


def has_word(text, x):
    r"""Does `x` occur in `text` as a whole name: not after a word character, not before one or a
    prime. Same answer as `re.search(r"(?<![\w])x(?![\w'])", text)`, but `str.find` runs at memory
    speed where the lookbehind regex does not: check-text over 400 MB of generated Lean took 4 h in
    one regex scan per name (oaiq-106)."""
    i, n = text.find(x), len(x)
    while i >= 0:
        j = i + n
        if not _word_at(text, i - 1) and not _word_at(text, j) and text[j:j + 1] != "'":
            return True
        i = text.find(x, i + 1)
    return False


def has_word_p(text, x):
    r"""`re.search(r"(?<![\w])x_p\d+(?![\w'])", text)`, by `str.find` (see has_word)."""
    key = x + '_p'
    i = text.find(key)
    while i >= 0:
        j = i + len(key)
        k = j
        while k < len(text) and text[k] in '0123456789':
            k += 1
        if k > j and not _word_at(text, i - 1) and not _word_at(text, k) and text[k:k + 1] != "'":
            return True
        i = text.find(key, i + 1)
    return False


def missing_names(md_text, local, in_library, skip=(), suffix='', cache=None):
    """The Lean-looking names in backticks found neither in `local` text nor by `in_library`.
    `cache` (a dict kept by the caller for one `local`) memoizes the lookup per name: a carve with
    thousands of prose files otherwise rescans the whole text once per name (oaiq-050)."""
    md_text = re.sub(r'^---\n.*?\n---\n', '', md_text, flags=re.S)      # front matter: source URLs
    md_text = re.sub(r'^```.*?^```[ \t]*$', '', md_text, flags=re.M | re.S)   # fenced Lean: verbatim code
    bad = []
    for span in sorted(set(re.findall(r'`([^`\n]+)`', md_text))):
        if '/' in span or span.endswith('.lean'):
            continue
        for nm in IDENT.findall(span):
            nm = nm.rstrip('.')
            if len(nm) < 3 or nm in SKIP or nm in skip or nm in bad:
                continue
            last = nm.split('.')[-1]
            if re.match(r'inst[A-Z]', last):     # an anonymous instance's generated name is never in the source text
                continue
            key = (nm, suffix)
            if cache is not None and key in cache:
                hit = cache[key]
            else:
                hit = any(has_word(local, x) for x in {nm, last}) \
                    or (suffix and has_word(local, last + suffix)) \
                    or has_word_p(local, last) \
                    or in_library(last)
                if cache is not None:
                    cache[key] = hit
            if not hit:
                bad.append(nm)
    return bad


def imported_workspace_files(ws, files):
    """The workspace's Definitions/ and Theorems/ modules the files import (the published bundles
    and statements, an external target's among them) that are not among the files."""
    names = {os.path.basename(f) for f in files}
    out = []
    for f in files:
        mods = re.findall(r'^import ((?:Definitions|Theorems)\.\S+)', open(f, encoding='utf-8').read(), re.M)
        b = os.path.basename(f)
        if b.startswith('Sol_'):          # a solution's own statement (the external target's is published)
            mods.append('Theorems.Thm_' + b[4:-5])
        for m in mods:
            p = os.path.join(ws, *m.split('.')) + '.lean'
            if os.path.basename(p) not in names and p not in out and os.path.exists(p):
                out.append(p)
    return out


def missing_run_files(P, kinds=None):
    """{item: path} of the files missing for the items (of `kinds`, default all) still to send of
    P/run.json ({} without one)."""
    rj = os.path.join(P, 'run.json')
    if not os.path.exists(rj):
        return {}
    from p2mlib import splitrun as R
    cfg = json.load(open(rj, encoding='utf-8'))
    for k in ('plan', 'out', 'prose', 'explanations', 'state', 'log'):
        cfg[k] = os.path.expanduser(cfg[k])
    if kinds:
        cfg['kinds'] = list(kinds)
    return {x: why[len('missing '):] for x, why in R.Runner(cfg, None).unsendable().items()
            if why.startswith('missing ')}


def cmd_check_text(argv):
    from p2mlib import explanation as E
    pos = positional(argv, ('--ws', '--kinds'), ('--search', '--allow'))
    if len(pos) != 1:
        sys.exit(__doc__)
    P = pos[0]
    kinds = [k for k in (opt(argv, '--kinds') or '').split(',') if k] or None
    gen = glob.glob(P + '/out/lib/*.lean') + glob.glob(P + '/out/solutions/*.lean')
    ws = ws_of(argv)
    extra = opts(argv, '--search') + imported_workspace_files(ws, gen)
    local = word_index(open(f, encoding='utf-8').read() for f in gen + extra)
    skip = {re.sub(r'^(Def|Thm|Sol)_', '', os.path.basename(f)[:-5]) for f in gen + extra}
    skip |= set(opts(argv, '--allow'))
    roots, rg = library_roots(ws), rg_exe()
    in_library = library_lookup(ws, roots, rg, os.path.join(P, '.library_lookups.json'))
    suffix = ''
    try:        # a suffixed split (statement_suffix) publishes OpenAI's name with it appended
        suffix = json.load(open(os.path.join(P, '..', 'config.json'))).get('statement_suffix') or ''
    except (OSError, ValueError):
        pass

    bad, name_cache = 0, {}
    expl = glob.glob(P + '/explanations/*.md') if kinds is None or 'piece' in kinds else []
    prose = glob.glob(P + '/prose/*.md') if kinds is None or {'bundle', 'statement'} & set(kinds) else []
    for f in sorted(prose + expl):
        t = open(f, encoding='utf-8').read()
        if '/explanations/' in f:
            for pr in E.problems(t):
                bad += 1
                print('EXPLANATION %s: %s' % (os.path.basename(f), pr))
        for nm in missing_names(t, local, in_library, skip, suffix, cache=name_cache):
            bad += 1
            print('NOT FOUND %s: %s' % (os.path.basename(f), nm))
    # every item still to send needs its prose or explanation file (oaiq-047: 12 forced statements had
    # none; this said 0 problems and the live run blocked them all); read from the run, which knows
    # what is live already
    for x, why in sorted(missing_run_files(P, kinds).items()):
        bad += 1
        print('MISSING %s: %s' % (x, why))
    stubs = {os.path.basename(f): open(f, encoding='utf-8').read() for f in glob.glob(P + '/out/lib/Thm_*.lean')}
    for n in stub_comments(stubs):
        bad += 1
        print('COMMENT IN STUB', n)
    if not rg:
        print('warning: no rg found, Mathlib and core not searched')
    in_library.save()
    print('%d problems' % bad)
    sys.exit(1 if bad else 0)


NAME_CHECK_WORKERS = 4     # concurrent read-only lookups (a small pool: the platform is shared)


def prefetch_names(lookup, keys, workers=NAME_CHECK_WORKERS, say=None, every=10.0, save=None, save_every=300.0):
    """{(kind, name): lookup(kind, name)} for every key, `workers` lookups at a time, with a progress
    line about every `every` seconds and a last one (oaiq-088: ~110 names one at a time took 30 min
    with no output). A failed lookup is left out (reconcile asks for it again and reports it).
    `save(got)`, if given, is called about every `save_every` seconds and at the end, so a run stopped
    part way keeps its lookups (q259 2026-11-15: 18,194 lookups took 9.5 h and were saved only at the end)."""
    import concurrent.futures as cf
    import time
    say = say or (lambda m: print(m, flush=True))
    keys = list(dict.fromkeys(keys))
    got, t0, last = {}, time.time(), time.time()
    saved = t0
    if not keys:
        return got
    say('names: looking up %d planned bundle and statement names, %d at a time' % (len(keys), workers))
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(lookup, k, n): (k, n) for k, n in keys}
        for i, f in enumerate(cf.as_completed(futs), 1):
            try:
                got[futs[f]] = f.result()
            except Exception as e:          # noqa: BLE001 -- reconcile looks it up again
                say('names: lookup of %s %s failed (%s); asked again below' % (futs[f][0], futs[f][1], e))
            if time.time() - last >= every or i == len(keys):
                last = time.time()
                say('names: %d/%d looked up (%.0f s)' % (i, len(keys), last - t0))
            if save and (time.time() - saved >= save_every or i == len(keys)):
                saved = time.time()
                save(got)
    return got


NAMES_CACHE_HOURS = 24   # a lookup this young is reused by the next name-check (work/names_cache.json)
# ... and a lookup that found the name live is reused at any age: a live statement or bundle is frozen and
# keeps its name and author (q259 2026-11-15: the 24 h expiry re-asked all 18,194 names, ~2 s each, and the
# driver sat in `names` for 9.5 h; it would have again every day). The publisher's reconcile still checks.


def name_check(cfg):
    """(ok, message): the carve's planned bundles and statements against what is live under their
    names, by splitrun's own reconcile (read-only, nothing written). The lookups run first, a few at
    a time with progress lines (prefetch_names); reconcile then reads them."""
    import tempfile
    from p2mlib import splitrun as R
    tmp = tempfile.mkdtemp(prefix='name-check-')
    work = os.path.expanduser(cfg.get('work') or '')
    run = {'plan': os.path.expanduser(cfg.get('plan') or os.path.join(work, 'plan.json')),
           'out': os.path.expanduser(cfg['out']), 'prose': os.path.join(tmp, 'prose'),
           'explanations': os.path.join(tmp, 'explanations'), 'state': os.path.join(tmp, 'state.json'),
           'log': os.path.join(tmp, 'log')}
    live = R.LiveApi()
    known = {}

    class Names:   # names only: without live_proofs, reconcile skips the pieces (one lookup each, minutes)
        def existing(self, kind, name):
            if (kind, name) in known:
                return known[(kind, name)]
            return live.existing(kind, name)
    api = R.ReadOnly(Names())
    runner = R.Runner(run, api)
    keys = []
    for x in getattr(runner, 'items', None) or ():
        if x.split(':', 1)[0] in ('bundle', 'statement'):
            f = runner.info(x)
            if os.path.exists(f['file']):
                keys.append((f['kind'], f['name']))
    # q153 (2026-11-08): a piece split mid-measure re-runs this step, and 4,591 lookups took 21 min; only the new
    # names need asking. A name someone else took since is still caught by the publisher's own reconcile
    import time
    cpath = os.path.join(work, 'names_cache.json') if work else None
    try:
        cache = json.load(open(cpath)) if cpath else {}
    except (OSError, ValueError):
        cache = {}
    now = time.time()
    for k, n in keys:
        c = cache.get('%s:%s' % (k, n))
        if c and (c.get('v') is not None or now - c.get('t', 0) < NAMES_CACHE_HOURS * 3600):
            known[(k, n)] = c.get('v')
    ask = [x for x in keys if x not in known]
    if len(ask) < len(keys):
        print('names: %d of %d from earlier lookups (live names at any age, free ones of the last %d h)'
              % (len(keys) - len(ask), len(keys), NAMES_CACHE_HOURS), flush=True)

    def save(got):
        if not cpath:
            return
        cache.update({'%s:%s' % kn: {'t': now, 'v': v} for kn, v in got.items()})
        tmpf = cpath + '.tmp'
        json.dump(cache, open(tmpf, 'w'))
        os.replace(tmpf, cpath)
    got = prefetch_names(lambda k, n: live.existing(k, n), ask, save=save)
    known.update(got)
    adopted, bad = runner.reconcile(write=False)
    if bad:
        return False, ('%d planned name(s) are live on prove2.me with other text:\n%s\nFresh names: pipeline.json '
                       'config_set {"statement_suffix": "_sNN"} then --from plan; or extend the earlier carve '
                       '(frozen + external_theorems, references/openai-ports.md "After publishing")'
                       % (len(bad), R.mismatch_message(bad)))
    return True, 'names: %d live with our text (adopted at publish), no clash' % len(adopted)


def cmd_name_check(argv):
    pos = positional(argv, ())
    if len(pos) != 1:
        sys.exit(__doc__)
    cfg = json.load(open(pos[0], encoding='utf-8'))
    ok, msg = name_check(cfg)
    print(msg)
    if not ok:
        sys.exit(1)
    if cfg.get('proves'):
        from p2mlib import splitrun as R
        bad = proves_id_problems(cfg, R.LiveApi().existing)
        for b in bad:
            print('PROVES', b)
        if bad:
            sys.exit(1)
        print('proves: %s' % ', '.join('%s -> %s%s' % (k, v, ' (%s)' % cfg['proves_ids'][v]
                                                        if v in (cfg.get('proves_ids') or {}) else '')
                                       for k, v in sorted(cfg['proves'].items())))


def cmd_prose_template(argv):
    from p2mlib import prosetemplate as T
    pos = positional(argv, ('--meta', '--lean-root'))
    if len(pos) != 1:
        sys.exit(__doc__)
    meta = json.load(open(opt(argv, '--meta'), encoding='utf-8')) if '--meta' in argv else None
    if '--lean-root' in argv:
        # the fetched sources map each module to its path; without them the paths are guessed from
        # flattened names, which doubled a directory (oaiq-035). oai_meta.json's own lean_root wins
        meta = meta if meta is not None else T.load_meta(pos[0])
        if not meta.get('lean_root') and os.path.isdir(opt(argv, '--lean-root')):
            meta['lean_root'] = opt(argv, '--lean-root')
    rep = T.write_templates(pos[0], meta, force='--force' in argv)
    for r in rep['written']:
        print('wrote', r)
    for r in rep['kept']:
        print('kept (written prose; --force to replace)', r)
    for r in rep['needs_written']:
        print('needs written prose:', r)
    print('%d written, %d kept, %d need written prose; next: carve_prep.py check-text %s/publish' % (
        len(rep['written']), len(rep['kept']), len(rep['needs_written']), pos[0].rstrip('/')))


CMDS = {'config': cmd_config, 'ext-defs': cmd_ext_defs, 'native-prep': cmd_native_prep,
        'filter-patches': cmd_filter_patches,
        'publish-prep': lambda a: print(publish_prep(a[0], a[1], a[2].split(','), sync='--sync' in a)[1])
        if len([x for x in a if x != '--sync']) == 3 else sys.exit(__doc__),
        'bundle-prose': cmd_bundle_prose, 'prose-template': cmd_prose_template, 'name-check': cmd_name_check,
        'check-text': cmd_check_text}


def main(argv):
    if not argv or argv[0] not in CMDS:
        sys.exit(__doc__)
    CMDS[argv[0]](argv[1:])


if __name__ == '__main__':
    main(sys.argv[1:])
