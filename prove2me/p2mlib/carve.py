"""The carver: split a large ported Lean development into prove2.me Definitions bundles, published
intermediate statements and one carved proof piece per statement (scripts/carve.py is its command
line; read its docstring for the workflow and the lessons behind each rule).

Inputs, both from Lean:
* lean/DeclGraph.lean on the compiled development: every constant, its declaration range, and the
  project constants its type and value use (`load_decl_graph`);
* lean/LeanInfo.lean --idents, elaborating each module (`module_info`): its commands, scopes,
  every identifier with its role, and what Lean resolved: each identifier token's constant (or a
  local), and the instances each command's elaboration used (`Graph.reading`, `Node.ideps`).

`Graph` joins them. A node is a declaration COMMAND (its constants: a structure with its fields,
constructor and recursor, a def with its equation lemmas). Its dependencies are the owners of the
constants its constants use (`term`), plus every project constant Lean resolved an identifier of
its source to (`simp only [h]` with an `rfl` lemma `h` leaves no trace in the term), plus the
instances instance search used (a `Fact` instance is a theorem used silently), plus what the
`local notation`s in force before it name. Every question "what does this identifier mean" is
answered from Lean's record; the text reading (namespaces and opens) is only the fallback for a
token Lean recorded nothing for, and those are logged (`Graph.fallbacks`). `make_plan` chooses
bundles (every reachable non-theorem and its closure, cut along the module DAG under time and size
budgets) and nodes (targets, plus theorems promoted bottom-up until each piece fits). `Carver`
cuts module text by Lean's own command ranges (p2mlib.leanedit) and rewrites the context commands
the cut affects (`variable` groups, `include`/`omit`, `attribute`, `open`, notation, empty
namespace blocks). `generate` writes lib/Def_*.lean, lib/Thm_*.lean and solutions/Sol_*.lean;
`publish_order` gives the import DAG as waves of items that may publish concurrently.
"""
import array
import bisect
import collections
import collections.abc
import gc
import hashlib
import json
import os
import pickle
import re
import subprocess
import sys
from dataclasses import dataclass, field

from . import leanedit, leaninfo
from .leantext import import_names, wrap_long_lines
from . import letchains as LC
from . import repair as RP
from .leantext import guard_message, guard_problems, strip

HERE = os.path.dirname(os.path.abspath(__file__))
DECLGRAPH = os.path.join(os.path.dirname(HERE), 'lean', 'DeclGraph.lean')
SIZE_CAP = 1 << 20                     # prove2.me refuses a solution or statement over 1 MiB

NOTATION = {'notation', 'mixfix', 'notation3'}
# `seal X` / `unseal X` (Lean.Parser.commandSeal__/commandUnseal__): name declarations, like an attribute
SEAL_COMMANDS = {'commandSeal__', 'commandUnseal__'}
# the platform refuses these in any submitted file (prove2me SKILL: "notation ok, macros refused")
REFUSED = {'macro', 'syntax', 'macro_rules', 'elab', 'elab_rules', 'syntaxAbbrev', 'syntaxCat',
           'declare_syntax_cat'}
COERCION_CLASSES = {'Coe', 'CoeTC', 'CoeOut', 'CoeOTC', 'CoeHead', 'CoeHTC', 'CoeTail', 'CoeHTCT', 'CoeDep',
                    'CoeT', 'CoeFun', 'CoeSort'}
# attributes Lean lets only the file declaring the target set ("failed to set reducibility status
# … has not been defined in this file"; "Cannot add attribute `[inline]` … because it is in an
# imported module"), measured on Lean 4.33.1; simp, instance, ext, coe, default_instance are free
RESTRICTED_ATTRIBUTES = {'reducible', 'irreducible', 'semireducible', 'instance_reducible', 'inline',
                         'noinline', 'macro_inline', 'always_inline', 'specialize', 'nospecialize',
                         'never_extract', 'match_pattern', 'elab_as_elim', 'export', 'unbox',
                         'implemented_by', 'extern', 'computed_field'}


# the last name component of an auxiliary constant Lean declares under a declaration x (`x._proof_1`, the aux-lemma
# cache's `x._proof_1_2`, `x.proof_3`, `x.match_2`)
AUX_COMPONENT = re.compile(r'_proof_\d+(?:_\d+)*|proof_\d+|match_\d+')


def attribute_entries(txt):
    """The comma-separated entries of an `attribute [...] targets` command's list, or None."""
    m = re.search(r'\battribute\s*\[', txt)
    if not m:
        return None
    depth, start, out = 1, m.end(), []
    for j in range(m.end(), len(txt)):
        ch = txt[j]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
            if depth == 0:
                out.append(txt[start:j].strip())
                return [e for e in out if e]
        elif ch == ',' and depth == 1:
            out.append(txt[start:j].strip())
            start = j + 1
    return None


# attributes that declare new constants from their target (`foo_assoc`, `Foo.ext`, `bar_apply`,
# the additive copy): applied a second time, in a file importing the first application, Lean
# reports "has already been declared" (SimpleAmenable oaiq-065: `attribute [reassoc]
# Data.s₀_comp_δ₁` kept in a bundle importing Data's bundle)
GENERATING_ATTRIBUTES = {'reassoc', 'elementwise', 'simps', 'to_additive', 'to_dual', 'mk_iff', 'ext'}


def generating_attribute(txt):
    """Does an `attribute [...]` command set an attribute that declares new constants?"""
    return any(e.split()[0] in GENERATING_ATTRIBUTES for e in attribute_entries(txt) or ()
               if e.split())


def generating_entries(c):
    """The entries of attribute command c, bare or under `set_option … in`, that declare new constants (`attrs`; none for
    a declaration's own `@[…]` list)."""
    if c.decl_kind or c.names or c.short_kind not in ('attribute', 'in'):
        return []
    return [a for a in c.attrs or () if a.split() and a.split()[0] in GENERATING_ATTRIBUTES]


def _wrapped_attribute(info, c):
    """The text offset (bytes) of the attribute command under `set_option … in` or `open private … in` heads, or None: a
    command of kind `in` that declares nothing and whose last part is `attribute [...]`."""
    if c.short_kind != 'in' or c.decl_kind or c.names:
        return None
    a = max((h['end'] for h in c.heads or ()), default=c.start.byte)
    a = _skip_ws(info.text_bytes, a)
    return a if re.match(rb'attribute\s*\[', info.text_bytes[a:c.end.byte]) else None


def attribute_targets(c):
    """The constants Lean resolved the names of attribute command c to, less those it declares."""
    return {x[2] for x in c.resolved or () if x[2] and not (len(x) > 3 and x[3] == 'b')}


def restricted_attribute(txt):
    """Does an `attribute [...]` command set, globally, an attribute only the declaring file may?"""
    return any(e.split()[0] in RESTRICTED_ATTRIBUTES for e in attribute_entries(txt) or ()
               if e.split())
DIAGNOSTIC = {'check', 'eval', 'print', 'printAxioms', 'printSorriesStx', 'reduce', 'check_failure', 'synth',
              'evalBang', 'exit',
              'runCmd', 'runElab', 'runMeta'}   # q151: OpenAI's `run_cmd Lean.modifyEnv …` deny-list lines
OPENERS = {'namespace', 'section', 'noncomputableSection'}


# a simp attribute entry (`simp`, `local simp`, `simp ←`; not `-simp`, `simps`)
_SIMP_ATTR = re.compile(r'(?:(?:local|scoped)\s+)?simp(?![\w\-])')
# a proof by `rfl`: `:= rfl`, `:= by rfl`, `:= by exact rfl`, `:= Eq.refl _`
_RFL_VALUE = re.compile(r'\s*(?::=)?\s*(?:by\s+(?:exact\s+)?)?(?:rfl|Eq\.refl\b[^\n]*|\(rfl\))\s*$')
# a tactic using the default simp set, and what follows it up to its lemma list or line end
_SIMP_CALL = re.compile(r"(?<![\w.'])(?:simp|simpa|simp_all|dsimp|simp_arith|norm_num|field_simp|aesop)"
                        r"[?!]*(?![\w'])([^\[\n]*)")


def _default_simp_call(text):
    """Does Lean source call simp with its default simp set (no `only`)?"""
    return any(not re.search(r'\bonly\b', mt.group(1)) for mt in _SIMP_CALL.finditer(text))


class CarveError(Exception):
    pass


class Unpublishable(CarveError):
    """Statements whose own bundles wait for their proofs (`names`): `plan` leaves them out and plans again."""

    def __init__(self, msg, names):
        super().__init__(msg)
        self.names = names


def pubname(n):
    """`_private.M.0.A.b` -> `A.b`; other names unchanged."""
    return n.split('.0.', 1)[1] if n.startswith('_private.') else n


def slug(n):
    return pubname(n).replace('.', '_')


def prefixes(ns):
    """`A.B` -> ['A.B', 'A', ''] (innermost first, the root last)."""
    parts = ns.split('.') if ns else []
    return ['.'.join(parts[:i]) for i in range(len(parts), -1, -1)]


def ns_prefixes(name):
    """Proper prefixes of a name: `A.B.c` -> ['A', 'A.B']."""
    p = name.split('.')
    return ['.'.join(p[:i]) for i in range(1, len(p))]


def join(p, tok):
    return p + '.' + tok if p else tok


_REALIZED = re.compile(r'eq_\d+|eq_def|eq_unfold')


def namespace_prefixes(name):
    """The namespaces a constant's name makes exist: ns_prefixes(name), except that an equation
    lemma Lean realizes on demand (`X.eq_1`, `X.eq_def`, `X.eq_unfold`) creates no namespace `X`
    where it is not realized, as in a carved file (GRHLean 2026-11-27: `def Sat` owning
    `Sat.eq_1` kept `open _root_.GRHLean.Sat` in bundle GRHLeanT005, "unknown namespace")."""
    if _REALIZED.fullmatch(name.rsplit('.', 1)[-1]):
        name = name.rsplit('.', 1)[0]
    return ns_prefixes(name)


# ================================================================ Lean runs

def run_decl_graph(out, prefix, roots, ws=None, timeout=7200, also=()):
    """lean/DeclGraph.lean on the compiled ROOT modules (their .olean must be built). `also`:
    modules outside PREFIX whose constants are reported as nodes too (the Theorems modules of
    config `external_theorems`), so the carver sees which declarations use them."""
    ws = ws or leaninfo.workspace()
    extra = [a for m in also for a in ('--also', m)]
    r = subprocess.run(['lake', 'env', 'lean', '--run', DECLGRAPH] + extra + [out, prefix] + list(roots),
                       cwd=ws, capture_output=True, text=True, timeout=timeout)
    if r.returncode:
        raise CarveError('DeclGraph failed:\n' + (r.stdout + r.stderr)[-3000:])
    return out


def module_path(src_root, m):
    return os.path.join(src_root, *m.split('.')) + '.lean'


def module_info(src_root, m, ws=None, use_cache=True):
    """LeanInfo of module m under src_root, elaborated (its imports must be built), with its
    identifiers, what Lean resolved each to and the instances each command used; cached (usually
    already, by the build: oai_build_modules.py compiles through leaninfo.build_module with the
    same options, so the module is not elaborated twice)."""
    return leaninfo.run(module_path(src_root, m), idents=True, module=m, no_decls=True, ws=ws,
                        use_cache=use_cache, options=leaninfo.BUILD_OPTIONS)


def module_info_cached(src_root, m, ws=None):
    """Is module_info(src_root, m) in the LeanInfo cache?"""
    return leaninfo.is_cached(module_path(src_root, m), idents=True, module=m, no_decls=True, ws=ws,
                              options=leaninfo.BUILD_OPTIONS)


def read_modules(src_root, mods, jobs, say=print):
    """Fill the LeanInfo cache for `mods`, `jobs` at a time. No reading is kept: loading the graph reads them
    again, and holding them here too doubled its memory (q897)."""
    from concurrent.futures import ThreadPoolExecutor, as_completed

    def one(m):
        if not module_info_cached(src_root, m):
            module_info(src_root, m)
    with ThreadPoolExecutor(jobs) as ex:
        futs = {ex.submit(one, m): m for m in mods}
        for i, f in enumerate(as_completed(futs)):
            f.result()
            say('LeanInfo %d/%d %s' % (i + 1, len(mods), futs[f]))


def compile_file(path, module, olean_dir, ws=None, timeout=3000):
    """Compile one file with `lake env lean`, its imports found in olean_dir first; with `module`,
    write its .olean there so later files can import it (the tests' stand-in for publishing).
    The verifier has autoImplicit off; `lake env lean` ignores the lakefile's options, so say so."""
    ws = ws or leaninfo.workspace()
    env = dict(os.environ)
    # olean_dir must come FIRST: Lean resolves `Definitions.X` in the first search-path entry
    # holding a `Definitions` directory, and `lake env` would put the workspace's own first
    env['LEAN_PATH'] = olean_dir + ':' + _lake_lean_path(ws)
    args = ['lean', '-DautoImplicit=false']
    if module:
        out = os.path.join(olean_dir, *module.split('.')) + '.olean'
        os.makedirs(os.path.dirname(out), exist_ok=True)
        rel = os.path.join(*module.split('.')) + '.lean'
        p = os.path.abspath(path)
        root = p[:-len(rel)] if p.endswith(rel) else os.path.dirname(p)
        args += ['-R', root, '-o', out]
    r = subprocess.run(args + [os.path.abspath(path)], cwd=ws, env=env, capture_output=True,
                       text=True, timeout=timeout)
    if r.returncode or 'error' in r.stdout:
        raise CarveError('%s does not compile:\n%s' % (path, (r.stdout + r.stderr)[-4000:]))
    return r.stdout


_LAKE_PATH = {}


def _lake_lean_path(ws):
    if ws not in _LAKE_PATH:
        env = {k: v for k, v in os.environ.items() if k != 'LEAN_PATH'}
        r = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ws, env=env,
                           capture_output=True, text=True, timeout=600)
        _LAKE_PATH[ws] = r.stdout.strip()
    return _LAKE_PATH[ws]


def record_fixture(src_root, prefix, roots, olean_dir, out_dir, ws=None):
    """Compile a fixture development (core Lean only) into olean_dir, then record DeclGraph and
    every module's LeanInfo under out_dir (tests/record_fixtures.py carve). Returns the recorded
    paths, relative to out_dir."""
    mods, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for imp in import_names(open(module_path(src_root, m)).read()):
            if imp.split('.')[0] == prefix.split('.')[0] and os.path.exists(module_path(src_root, imp)):
                visit(imp)
        mods.append(m)
    for r in roots:
        visit(r)
    for m in mods:
        compile_file(module_path(src_root, m), m, olean_dir, ws)
    os.makedirs(out_dir, exist_ok=True)
    old = os.environ.get('LEAN_PATH')
    os.environ['LEAN_PATH'] = olean_dir + (':' + old if old else '')
    try:
        dg = os.path.join(out_dir, 'decl_graph.jsonl')
        run_decl_graph(dg, prefix, roots, ws)
        # one line per declaration, sorted, so the recording diffs
        lines = open(dg, encoding='utf-8').read().split('\n')
        decls = sorted(l for l in lines if l.startswith('{') and '"n":' in l)
        rest = [l for l in lines if l and l not in decls]
        open(dg, 'w', encoding='utf-8').write('\n'.join(decls + sorted(rest[:-1]) + rest[-1:]) + '\n')
        out = ['decl_graph.jsonl']
        for m in mods:
            data = leaninfo.raw(module_path(src_root, m), ws=ws, idents=True, module=m, no_decls=True)
            data.pop('build_ms', None)        # a timing: never the same twice, so never recorded
            data['file'] = os.path.relpath(module_path(src_root, m), src_root)
            rel = os.path.relpath(module_path(src_root, m), src_root)[:-5] + '.info.json'
            os.makedirs(os.path.dirname(os.path.join(out_dir, rel)), exist_ok=True)
            with open(os.path.join(out_dir, rel), 'w', encoding='utf-8') as f:
                json.dump(data, f, ensure_ascii=False, indent=1, sort_keys=True)
            out.append(rel)
    finally:
        if old is None:
            os.environ.pop('LEAN_PATH', None)
        else:
            os.environ['LEAN_PATH'] = old
    return out


# ================================================================ the graph

@dataclass
class Node:
    key: str                  # the env name of its primary constant
    module: str
    cmd: int                  # index of its command in the module's LeanInfo
    names: list               # every constant it owns (env names)
    kind: str                 # DeclGraph kind of the primary constant
    theorem: bool
    instance: bool
    sorry: bool
    univ: list
    size: int                 # bytes of the command with its trailing trivia
    private: bool
    attributed: bool = False  # attributes on it, or named by an `attribute` command
    term: set = field(default_factory=set)    # owners of what its constants' types and values use
    tdeps: set = field(default_factory=set)   # owners of what its declared constants' types use
    sdeps: set = field(default_factory=set)   # what its source names (resolved)
    ndeps: set = field(default_factory=set)   # what the notations in force before it name
    ideps: set = field(default_factory=set)   # the project instances its elaboration used
    sig: set = field(default_factory=set)     # what its statement needs: tdeps + names before `:=`
    deps: set = field(default_factory=set)    # term | sdeps | ndeps | ideps


def load_decl_graph(path, dups=None):
    """(constants, module imports, external namespaces) of a DeclGraph recording. A `dup` record
    (another module's copy of a theorem two modules declare) goes into the list `dups` if given,
    never over the environment's record of the name. Every name is one shared string: json makes a
    new one per use, and an expanded port's graph has tens of millions of uses (q897: 4.3 GB)."""
    consts, imports, ext = {}, {}, set()
    names = {}
    one = lambda s: names.setdefault(s, s)
    for line in open(path, encoding='utf-8'):
        if not line.strip():
            continue
        x = json.loads(line)
        for k in ('n', 'm', 'k'):
            if type(x.get(k)) is str:
                x[k] = one(x[k])
        for k in ('t', 'v'):
            if x.get(k):
                x[k] = [one(y) for y in x[k]]
        if x.get('dup'):
            if dups is not None:
                dups.append(x)
        elif 'n' in x:
            consts[x['n']] = x
        elif 'module' in x:
            imports[x['module']] = list(dict.fromkeys(x['imports']))
        elif 'ext_namespaces' in x:
            ext = set(x['ext_namespaces'])
    return consts, imports, ext


def _is_decl_command(c):
    # `variable … in deriving instance …` is an `in` command wrapping the deriving: its instances are
    # its declarations too (GRHLean AmaxStructure, 2026-11-27: they belonged to no node, so the command
    # was copied into every file of its module, without the variables it needs)
    return bool(c.decl_kind) and c.decl_kind != 'example' or c.short_kind in ('mutual', 'alias', 'aliasLR', 'deriving') or \
        (c.short_kind == 'in' and (getattr(c, 'inner_kind', None) or '').rsplit('.', 1)[-1] == 'deriving') or \
        (bool(c.names) and c.short_kind not in NOTATION | REFUSED)


SCOPED_NS = re.compile(r'\s*(?:/--.*?-/\s*)?scoped\[\s*(?:_root_\.)?([^\]\s]+)\s*\]', re.S)
SCOPED_CORE = re.compile(r'\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?scoped\s', re.S)


def scoped_scope(text, namespace, short_kind):
    """The namespace a scoped notation lives in, or None for any other command: Mathlib's
    `scoped[X] cmd` names X from the root, core `scoped notation` uses the current namespace."""
    if short_kind == 'scopedNS':
        m = SCOPED_NS.match(text)
        return m.group(1) if m else None
    if short_kind in NOTATION and SCOPED_CORE.match(text):
        return namespace
    return None


def _is_local(text):
    """A `local`/`scoped` notation, or an `attribute [local …]`: it lasts to the end of its scope."""
    return bool(re.match(r'\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:local|scoped)\b', text, re.S)) or \
        '[local ' in text or '[scoped ' in text


def _scoped_attribute(text):
    """An `attribute [scoped …] X` command: in force wherever its namespace is opened, so it outlives its block."""
    return bool(re.match(r'\s*attribute\s*\[\s*scoped\b', text))


# a declaration's modifiers, in any order: Lean writes `private noncomputable` (q359: the patterns read only
# `noncomputable private`, so no `private noncomputable instance` was taken for one)
MODIFIERS = rb'(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec)\s+)*'

# what may stand before a declaration in its command: `set_option maxHeartbeats 2000000 in`, `omit [Foo X] in`
IN_PREFIX = rb'(?:(?:set_option|omit|include|open|open\s+scoped)\s[^\n]*?\sin\s+)*'

# a `local instance` command, anonymous when the next token opens its binders or type (q895: a `set_option … in
# private local instance : Nonempty (c.Slot × Slice c)` was none, and its users in a later bundle went without it)
LOCAL_INSTANCE = re.compile(IN_PREFIX + rb'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?' + MODIFIERS +
                            rb'local\s+instance(?:\s*\(priority\s*:=[^)]*\))?', re.S)


_PRIORITY = re.compile(rb'\binstance\s*\(priority\s*:=\s*([^)]*?)\s*\)')


def _instance_priority(text):
    """The `(priority := p)` an instance command's text gives (bytes), as text, else None."""
    mt = LOCAL_INSTANCE.match(text)
    mp = _PRIORITY.search(text, 0, mt.end()) if mt else None
    return mp.group(1).decode('utf-8') if mp else None


def _local_instance(info, c):
    """(is a `local instance`, byte offset where an anonymous one's name goes or None)."""
    t = info.text_bytes
    mt = LOCAL_INSTANCE.match(t, c.start.byte, c.end.byte)
    if not mt:
        return False, None
    nxt = t[_skip_ws(t, mt.end()):_skip_ws(t, mt.end()) + 3].decode('utf-8', 'ignore')[:1]
    return True, (mt.end() if nxt in ':([{⦃' else None)


def _once_per_module(name):
    """Memoize f(info) -> list on the module's info: gen asked these of every command, for every kept declaration
    (q855, 2026-12-23: de-meta'd modules have thousands of commands and few local instances; gen took 6.5 h)."""
    def deco(f):
        def g(info):
            got = info.__dict__.get(name)
            if got is None or got[0] is not info.text_bytes:
                got = info.__dict__[name] = (info.text_bytes, f(info))
            return got[1]
        return g
    return deco


@_once_per_module('_carve_local_instances')
def _local_instances(info):
    """The indices of the module's `local instance` commands, in order."""
    return [c.index for c in info.commands if _local_instance(info, c)[0]]


@_once_per_module('_carve_local_attrs')
def _local_attr_commands(info):
    """[(index, local attributes)] of the module's declarations with a `@[local X]` attribute, in order."""
    out = []
    for c in info.commands:
        locs = [a.split(None, 1)[1].strip() for a in c.attrs or ()
                if a.split() and a.split()[0] == 'local' and len(a.split()) > 1]
        if not locs or not _is_decl_command(c) or c.short_kind == 'attribute':
            continue
        # LeanInfo's attrs of `attribute [local instance] X in lemma Y` hold the head's attribute, which
        # is X's: Y was re-activated as an instance ("should not be an instance"; q841, q844, q857)
        stop = c.value_start.byte if c.value_start else c.end.byte
        if re.search(r'@\[[^\]]*\blocal\b', strip(info.text_bytes[c.start.byte:stop].decode('utf-8', 'replace'))):
            out.append((c.index, locs))
    return out


@_once_per_module('_carve_split_ifs')
def _split_ifs_at(info):
    """The byte offsets of `split_ifs` in the module's text, in order."""
    return [x.start() for x in re.finditer(rb'split_ifs', info.text_bytes)]


ANY_INSTANCE = re.compile(rb'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?' + MODIFIERS +
                          rb'(?:(?:local|scoped)\s+)?instance(?:\s*\(priority\s*:=[^)]*\))?', re.S)


def _anonymous_instance(info, c):
    """Byte offset where an anonymous `instance` command's name goes, else None."""
    t = info.text_bytes
    start = c.start.byte
    for h in getattr(c, 'heads', None) or ():       # `attribute [local simp] x in instance : C` (q848, q857)
        start = max(start, _skip_ws(t, h['end']))
    mt = ANY_INSTANCE.match(t, start, c.end.byte)
    if not mt:
        return None
    nxt = t[_skip_ws(t, mt.end()):_skip_ws(t, mt.end()) + 3].decode('utf-8', 'ignore')[:1]
    return mt.end() if nxt in ':([{⦃' else None


def _notation_tokens(text):
    """The literal tokens a notation command declares (`local notation "O" => …` -> {'O'})."""
    head = text.split('=>', 1)[0]
    return {x.strip() for x in re.findall(r'"((?:[^"\\]|\\.)*)"', head) if x.strip()}


def _needed_tokens(text):
    """The tokens every use of a notation command's notation writes: all but a separator (`(xs ", "* => …)`)."""
    toks = _notation_tokens(text)
    return toks - {x.strip() for x in re.findall(r'"((?:[^"\\]|\\.)*)"\s*\*', text)} or toks


def _uses_notation(text, toks):
    """May text be written with the notation of these `_needed_tokens`? Only with all of them: one of
    `"bt(" x ", " u ")"` is a `)`, which stands nearly everywhere."""
    return bool(toks) and all(_uses_token(text, tk) for tk in toks)


def _in_scope(info, vi, c):
    """Is command vi (a notation, a local instance) still in force at command c: earlier, and
    its enclosing scopes all still open there?"""
    if vi >= c.index:
        return False
    a, b = info.commands[vi].context, c.context
    return len(a) <= len(b) and all(x[0] == y[0] for x, y in zip(a, b))


def _unhygienic(info, c):
    """Is `set_option hygiene false` in force at command c?"""
    for o in reversed(info.commands[:c.index]):
        if o.short_kind == 'set_option' and _in_scope(info, o.index, c):
            v = re.match(r'\s*set_option\s+hygiene\s+(true|false)\b', leanedit.text(info, o.index))
            if v:
                return v[1] == 'false'
    return False


# the characters Lean reads inside an identifier (Lean.isIdRest: ASCII letters and digits, `_ ' ! ?`,
# letter-like symbols, subscripts). Not Python's `\w`, which takes modifier letters too: `Cᵐᵒᵖ` is the
# token `C` and the postfix `ᵐᵒᵖ` (Auslander–Reiten oaiq-031: a bundle whose first declarations were
# written `Cᵐᵒᵖ` lost `local notation "C"`)
_ID = (r"A-Za-z0-9_'!?\u03b1-\u03ba\u03bc-\u03c9\u0391-\u03a0\u03a2-\u03a9\u03ca-\u03fb"
       r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c")


def _uses_token(text, tok):
    if re.match(r"^[%s.]+$" % _ID, tok):
        return re.search(r"(?<![%s.])%s(?![%s])" % (_ID, re.escape(tok), _ID), text) is not None
    return tok in text


def local_attr_wanted(attr, text, short):
    """Is the local attribute `attr` (what follows `local` in `@[local …]`: `simp`, `gcongr`,
    `grind! .`, `instance 100`) needed in front of command text `text`, which names the attributed
    declaration as `short` or not? `instance` always; `simp` by a default simp call; any by the
    attribute's own name used as a token, its modifiers dropped (`grind! .` and `grind =` are used by
    the tactic `grind`: GRHLean top-down level 1, `@[local grind! .] instance instHeegD` in a bundle,
    and `grind` in the piece's `dvd_norm_c₀` failed without it), or by the declaration's name."""
    head = attr.split()[0]
    if head == 'instance' or (head == 'simp' and _default_simp_call(text)):
        return True
    return _uses_token(text, head.rstrip('!?')) or _uses_token(text, short)


def decl_ns(c):
    """The namespace a command's body is read in: declaring `A.B.f` in namespace N reads the body
    in N.A.B (Erdős 3 v2 B188: `simp only [tensorPower_eval]` inside
    `NativeMultidegreeNilcharacter.mixedPermutationProduct_tensorPower`, declared in namespace
    Erdos3, named NativeMultidegreeNilcharacter.tensorPower_eval)."""
    if c.names and '.' in c.names[0]:
        p = c.names[0].rsplit('.', 1)[0]
        if not c.namespace or p == c.namespace or p.startswith(c.namespace + '.'):
            return p
    return c.namespace


def is_field(info, idn):
    """Is identifier idn (a LeanInfo ident) a field, `(e).f`, `e |>.f` or `.f`? Lean's tokenizer
    reads `a.b` as one identifier, so an identifier starting right after a `.` is the field part
    of a projection (or a dot-identifier): it names `T.f` for a type T, never what the bare token
    reads as lexically."""
    return info.text_bytes[idn['start'] - 1:idn['start']] == b'.'


def _head_kind(h):
    return h['kind'].rsplit('.', 1)[-1]


@dataclass
class Reading:
    """What Lean resolved one identifier token to, from the elaborated port (LeanInfo `resolved`).
    `head`: the constants the token's name part denotes (empty for a local: a bound or section
    variable, a hypothesis), `span` its byte range; `consts`: every constant recorded inside the
    token, fields included (`A.coord_eq` with `A : Space`: head local, consts {Space.coord_eq});
    `entries`: [(start, end, name)] ('' for a local)."""
    head: tuple
    span: tuple
    consts: set
    entries: list
    field: bool = False       # the head is a structure-instance field name (`{ w := 0 }`)
    binder: bool = False      # the token declares or binds its name (a declId, a constructor)

    @property
    def local(self):
        return not self.head


def _alternative_name(info, idn):
    """Is identifier idn the name of a case alternative (`| zero =>` or `| @inv h … =>` of
    `induction … with`, `case succ =>`), where Lean accepts no qualified name ("Invalid
    alternative name")? Also true of a `match` pattern's head, which `_match_pattern_head` tells apart."""
    before = info.text_bytes[max(0, idn['start'] - 40):idn['start']].rstrip()
    if before.endswith(b'@'):          # `| @inv h a … =>` (RationalHitting list_hits)
        before = before[:-1].rstrip()
    return before.endswith(b'|') or re.search(rb'(?:^|\s)(?:case|next)$', before) is not None


_ALT_HEAD = re.compile(rb"(?<![\w.'])(match|fun|induction|cases|rcases|induction'|cases')(?![\w.'])")


def _match_pattern_head(info, idn):
    """Is identifier idn the head of a `match` (or `fun`) alternative's pattern, `| some s =>`, rather
    than a tactic's case name (`induction … with | some s`)? A pattern is read by name resolution, so
    a shadowing declaration captures it and a pin is needed (q135 VertexCover: `| some s` in
    `def Poly.finite` read `Poly.some`, "Invalid pattern"); a case name takes only the constructor's
    short name. Decided by the keyword before the `with` that opens the alternatives: on the `|`'s
    own line, else on the first line above at a smaller indent (or the same, not an alternative)."""
    t = info.text_bytes
    ls = t.rfind(b'\n', 0, idn['start']) + 1
    bar = t.rfind(b'|', ls, idn['start'])
    if bar < 0:
        return False
    head = t[ls:bar]
    if not head.strip():
        col, end, head = bar - ls, ls - 1, b''
        while end > 0:
            start = t.rfind(b'\n', 0, end) + 1
            line, end = t[start:end], start - 1
            body = line.lstrip()
            ind = len(line) - len(body)
            if not body or ind > col or (ind == col and body.startswith(b'|')):
                continue
            head = line
            break
    w = list(re.finditer(rb"(?<![\w.])with(?![\w.'])", head))
    if not w:
        return False
    head, was = head[:w[-1].start()], None
    while head != was:         # a `fun` in brackets opened nothing: `cases h : f (fun i => g i) with` (q685 2026-12-30, BP928)
        head, was = re.sub(rb'\([^()]*\)|\[[^\[\]]*\]|\{[^{}]*\}|\xe2\x9f\xa8[^\xe2]*\xe2\x9f\xa9', b' ', head), head
    kws = _ALT_HEAD.findall(head)
    return bool(kws) and kws[-1] in (b'match', b'fun')


def _tactic_binder_name(info, idn):
    """Is identifier idn a name `split_ifs … with a b c` binds? It is no reference, and Lean accepts
    no qualified name there (q535: `split_ifs with H` under `open Law` was pinned to `Law.H`)."""
    at = _split_ifs_at(info)
    k = bisect.bisect_left(at, idn['start'])
    t = info.text_bytes
    # only a line with a `split_ifs` before it is read: a de-meta'd term is one line of up to 900 KB (q840)
    if not k or t.find(b'\n', at[k - 1], idn['start']) >= 0:
        return False
    line = t[t.rfind(b'\n', 0, idn['start']) + 1:idn['start']].decode('utf-8', 'replace')
    return re.search(r"(?<![\w.])split_ifs(?:\s+at(?:\s+[\w'⊢]+)+)?\s+with(?:\s+[\w'_]+)*\s+$", line) is not None


def _included_variable(info, idn):
    """Is identifier idn a variable that `include S W H` or `omit S` names? It is no reference, and Lean accepts no
    qualified name there (q900: `include S W H in` beside an opened `Igneous.W`). An `omit [C a]` holds references."""
    t = info.text_bytes
    line = t[t.rfind(b'\n', 0, idn['start']) + 1:idn['start']].decode('utf-8', 'replace')
    tail = re.search(r"(?<![\w.])(?:include|omit)\s([^\[\]()]*)$", line)
    return tail is not None and 'in' not in tail[1].split()


def last_component(text_bytes, a, b):
    """Byte range of the last component of the name written at [a, b) (`Space.size_eq` ->
    `size_eq`; a `«…»` component may contain dots). Of `@name` the name alone: in `type_of% @f` Lean records f
    at the whole of `@f`, and a rename ate the `@` (q685)."""
    t = text_bytes[a:b]
    stop = t.rfind(b'\xc2\xab') if t.endswith(b'\xc2\xbb') else len(t)
    i = t.rfind(b'.', 0, stop if stop >= 0 else len(t))
    if i < 0 and t.startswith(b'@'):
        i = len(t) - len(t[1:].lstrip()) - 1
    return a + i + 1, b


def _lifted_from(text_bytes, a, b, n):
    """(a, b, n) of a use of a lifted proof `x._proof_1` cut back to x: its place in the text and its name.
    Unchanged when n is no such auxiliary, or the text does not end in the same components."""
    a0, b0, n0 = a, b, n
    while True:
        head, _, last = n.rpartition('.')
        if not head or not AUX_COMPONENT.fullmatch(last):
            return (a, b, n) if b > a else (a0, b0, n0)
        if not text_bytes[a:b].endswith(b'.' + last.encode()):
            return a0, b0, n0
        n, b = head, b - len(last.encode()) - 1


READINGS_KEPT = 400000       # entries of Graph._readings
GRAPH_MODULES = 1000         # from this many modules on, a built graph is kept on disk
GRAPH_FOLDER = os.environ.get('P2M_GRAPHS') or os.path.expanduser('~/.cache/p2m/graphs')     # q904: a huge carve keeps its own
GRAPHS_KEPT = 2              # the newest ones (q895, 5,642 modules: a few GB each), of all carves sharing the folder


def mem_available():
    """Bytes of memory the machine can still give out."""
    with open('/proc/meminfo') as fh:
        return next(int(x.split()[1]) * 1024 for x in fh if x.startswith('MemAvailable:'))


def _graph_file(decl_graph, src_root, ws, modules):
    """Where the graph built from these inputs is kept: named by the hash of all it follows from, the code that
    builds it, the declaration graph and each module's source and record (its LeanInfo cache key)."""
    h = hashlib.sha256(sys.version.encode())
    here = os.path.dirname(os.path.abspath(__file__))
    for f in [os.path.join(here, x + '.py') for x in ('carve', 'leaninfo', 'leantext', 'leanedit', 'repair')] + [decl_graph]:
        with open(f, 'rb') as fh:
            h.update(hashlib.sha256(fh.read()).digest())
    ws = ws or leaninfo.workspace()
    for m in modules:
        src = module_path(src_root, m)
        rec = src[:-5] + '.info.json'
        h.update(('\0%s\0%s\0' % (m, src)).encode())
        if os.path.exists(rec):
            for f in (src, rec):
                with open(f, 'rb') as fh:
                    h.update(hashlib.sha256(fh.read()).digest())
        else:
            h.update(leaninfo._key(src, False, ws, [], True, m, True, leaninfo.BUILD_OPTIONS).encode())
    return os.path.join(GRAPH_FOLDER, h.hexdigest() + '.pickle')


def _keep_graph(g, path):
    """Write g to `path` (Graph.load reads it back), unless the machine is short of the memory pickling takes."""
    with open('/proc/self/statm') as fh:
        rss = int(fh.read().split()[1]) * os.sysconf('SC_PAGE_SIZE')
    if mem_available() < rss:
        return
    os.makedirs(GRAPH_FOLDER, exist_ok=True)
    tmp = '%s.%d.tmp' % (path, os.getpid())
    try:
        with open(tmp, 'wb') as fh:
            pickle.dump(g, fh, protocol=5)
        os.replace(tmp, path)
    except (OSError, MemoryError) as e:                     # a full disk: the graph itself is fine
        print('graph not kept on disk: %s' % e, file=sys.stderr, flush=True)
        if os.path.exists(tmp):
            os.remove(tmp)
        return
    kept = sorted((os.path.join(GRAPH_FOLDER, f) for f in os.listdir(GRAPH_FOLDER) if f.endswith('.pickle')),
                  key=os.path.getmtime)
    for f in kept[:-GRAPHS_KEPT]:
        os.remove(f)


class Graph:
    """The declaration graph of a development: nodes (declaration commands), module DAG, name
    resolution. `Graph.load(decl_graph.jsonl, src_root)` reads the module infos (recorded
    `<module>.parse.json` beside the source if present, else LeanInfo, cached)."""

    def __init__(self, consts, imports, ext_ns, infos, dups=()):
        self.consts, self.imports, self.ext_ns, self.infos = consts, imports, ext_ns, infos
        self.modules = sorted(infos)
        self._closure_cache = {}
        self._readings, self._reading_size = {}, 0
        self._inst_problems = {}
        # local instances a kept declaration used that a carved file could not put back in force
        # (they name a declaration the file lacks): (module, instance line, declaration line)
        self.lost_instances = []
        self.left_out = self.unreached = None    # sets while `generate` writes a file: (module, line, name)
        # identifier tokens read from text because Lean recorded nothing for them, that the
        # text-based reading took for project constants: (module, line, token)
        self.fallbacks = []
        self.attribute_modules = {}     # node -> modules whose `attribute` commands name it
        self._build_modules()
        self._split_duplicates(dups)
        self._build_nodes()
        self._build_names()
        self._add_coercion_instances()
        self._build_deps()

    @classmethod
    def load(cls, decl_graph, src_root, ws=None):
        # The collector scans the growing graph again and again and finds nothing to free: a third of the
        # load's CPU (q840: 83 s with it, 56 s without, same memory). Frozen, the graph is not scanned later.
        on = gc.isenabled()
        gc.disable()
        try:
            return cls._load(decl_graph, src_root, ws)
        finally:
            if on:
                gc.freeze()
                gc.enable()

    @classmethod
    def _load(cls, decl_graph, src_root, ws):
        dups = []
        consts, imports, ext = load_decl_graph(decl_graph, dups)
        path = _graph_file(decl_graph, src_root, ws, list(imports)) if len(imports) >= GRAPH_MODULES else None
        if path and os.path.exists(path):
            del consts, dups                                # the kept graph has its own
            try:
                with open(path, 'rb') as fh:
                    g = pickle.load(fh)
                os.utime(path)
                return g
            except Exception as e:                          # cut short, or removed meanwhile: build it again
                print('kept graph not readable (%s: %s): building it' % (type(e).__name__, e), file=sys.stderr, flush=True)
                dups = []
                consts, imports, ext = load_decl_graph(decl_graph, dups)
        infos = {}
        todo = [m for m in imports if not os.path.exists(module_path(src_root, m)[:-5] + '.info.json')]
        # oaiq-047: after LeanInfo.lean changed (the cache is keyed by it), loading the graph re-ran
        # LeanInfo on 1259 modules one at a time, ~3 h with no output: say so, and count
        miss = {m for m in todo if not module_info_cached(src_root, m, ws)}
        if miss:
            print('%d of %d modules are not in the LeanInfo cache (LeanInfo.lean changed, or their imports were '
                  'rebuilt): elaborating them one at a time, about their build time each (`carve.py graph` '
                  'does it in parallel)' % (len(miss), len(imports)), file=sys.stderr, flush=True)
        done = 0
        for m in imports:
            rec = module_path(src_root, m)[:-5] + '.info.json'
            if os.path.exists(rec):
                infos[m] = leaninfo.parse(json.load(open(rec, encoding='utf-8')),
                                          open(module_path(src_root, m), 'rb').read())
            else:
                infos[m] = module_info(src_root, m, ws)
                if m in miss:
                    done += 1
                    print('LeanInfo %d/%d %s' % (done, len(miss), m), file=sys.stderr, flush=True)
        g = cls(consts, imports, ext, infos, dups)
        if path:
            g._readings, g._reading_size = {}, 0
            _keep_graph(g, path)
        return g

    # ---------------------------------------------------------- modules
    def _build_modules(self):
        self.mod_index = {m: i for i, m in enumerate(self.modules)}
        self.order = self.topo(self.modules)
        mask = {}
        for m in self.order:       # imports first
            k = 1 << self.mod_index[m]
            for imp in self.imports.get(m, []):
                if imp in mask:
                    k |= mask[imp]
            mask[m] = k
        self.closure_mask = mask

    def importers(self, d):
        """How many project modules see module d (d included)."""
        bit = self.mod_index[d]
        return sum(1 for m in self.modules if self.closure_mask[m] >> bit & 1)

    def _split_duplicates(self, dups):
        """A theorem two modules declare under the same full name: Lean imports both into the root
        when their types agree, and keeps one constant, so DeclGraph saw one, and a carved piece
        holding modules that used the other copy failed "Unknown identifier" at measure (oaiq-088
        `blockSlope_mul_gap`, oaiq-090 `lineConvolution_bound`, oaiq-095 `additiveFourier_conj`,
        oaiq-096: three more; each renamed by a port patch, hours later). Each copy becomes a node:
        the one most modules see keeps the name, every other one is `<name>_dup<i>` (DeclGraph's
        `dup` records give its own value's dependencies; a recording without them is read from the
        commands, value dependencies unknown), and in a module that sees a renamed copy but not the
        kept one, what Lean resolved to the name means the renamed copy (its references, its
        constants' dependencies, its instance records). `collision_renames` renames the declaration
        and those references in every carved file. Sets `duplicates` [(name, kept module,
        [(module, new name)], guessed modules)] and `dup_alias` {module: {name: new name}}."""
        self.duplicates, self.dup_alias = [], {}
        self.instance_copies = {}                    # instance -> the other modules declaring it
        copies = collections.defaultdict(dict)       # name -> {module: record}
        for x in dups or ():
            if x['m'] in self.infos and x['n'] in self.consts and x['m'] != self.consts[x['n']]['m']:
                copies[x['n']][x['m']] = dict(x)
        guessed = collections.defaultdict(list)
        for m, info in self.infos.items():
            for c in info.commands:
                if not _is_decl_command(c) or c.private:
                    continue
                for nm in c.names or ():
                    x = self.consts.get(nm)
                    if x and x['m'] != m and x['m'] in self.infos and x['k'] in ('theorem', 'axiom') \
                            and m not in copies.get(nm, {}):
                        copies[nm][m] = dict(x, m=m, v=[], r=None, dup=True)
                        guessed[nm].append(m)
        renamed = {}                                 # name -> {module: new name}
        for nm in sorted(copies):
            env_m = self.consts[nm]['m']
            # only theorems a command declares by name: identical anonymous (or named) local
            # instances of a Prop class in sibling modules share one constant too (Problem340:
            # `local instance : Fact ((0 : ℝ) < 100)` in 28 modules), and the carver emits another
            # module's copy again where it is used (Carver._reactivate), so they stay one node
            if not all(self._declaring_command(d, nm) for d in set(copies[nm]) | {env_m}):
                self.instance_copies[nm] = set(copies[nm])
                continue
            mods = sorted(set(copies[nm]) | {env_m},
                          key=lambda d: (-self.importers(d), d != env_m, d))
            keep, others = mods[0], mods[1:]
            recs = dict(copies[nm])
            recs[env_m] = self.consts[nm]
            if keep != env_m:
                self.consts[nm] = self._dup_record(recs[keep], nm, keep, nm)
            new, i = {}, 1
            for d in others:
                while nm + '_dup%d' % i in self.consts:
                    i += 1
                new[d] = nm + '_dup%d' % i
                self.consts[new[d]] = self._dup_record(recs[d], new[d], d, nm)
                i += 1
            renamed[nm] = new
            self.duplicates.append((nm, keep, sorted(new.items()), sorted(guessed.get(nm, ()))))
        if not renamed:
            return
        for m in self.infos:
            alias = {}
            for nm, new in renamed.items():
                keep = self.consts[nm]['m']
                if m == keep or self.sees(m, keep):
                    continue
                seen = [d for d in sorted(new) if d == m or self.sees(m, d)]
                if seen:
                    alias[nm] = new[seen[0]]
            if alias:
                self.dup_alias[m] = alias
        by_m = collections.defaultdict(list)
        for x in self.consts.values():
            if x['m'] in self.dup_alias:
                by_m[x['m']].append(x)
        for m, alias in self.dup_alias.items():
            a = lambda n, alias=alias: alias.get(n, n)
            for x in by_m[m]:
                x['t'] = [a(y) for y in x['t']]
                x['v'] = [a(y) for y in x['v']]
            for c in self.infos[m].commands:
                c.names = [a(n) for n in c.names or ()]
                if c.resolved:
                    c.resolved = [[x[0], x[1], a(x[2])] + list(x[3:]) for x in c.resolved]
                if c.insts:
                    c.insts = [a(n) for n in c.insts]
                if c.sig_insts:
                    c.sig_insts = [a(n) for n in c.sig_insts]
                if c.declares:
                    c.declares = [[a(x[0])] + list(x[1:]) for x in c.declares]

    def _declaring_command(self, m, nm):
        """The declaration command of module m that declares `nm` by name and is not an instance."""
        info = self.infos[m]
        for c in info.commands:
            if _is_decl_command(c) and nm in (c.names or ()):
                if c.decl_kind == 'instance' or ANY_INSTANCE.match(info.text_bytes, c.start.byte, c.end.byte):
                    return None
                return c
        return None

    def _dup_record(self, rec, name, m, orig):
        """Copy `rec` of a duplicated theorem `orig` as constant `name` of module m, its range that of
        the command of m declaring `orig` when the recording has none for this copy."""
        rec = dict(rec, n=name, m=m)
        rec.pop('dup', None)
        if not rec.get('r'):
            for c in self.infos[m].commands:
                if _is_decl_command(c) and orig in (c.names or ()):
                    rec['r'] = [c.start.line, c.start.col, c.end.line, c.end.col]
                    break
        return rec

    def project_imports(self, m):
        return [x for x in self.imports.get(m, []) if x in self.infos]

    def sees(self, m, d):
        """Was module d imported (transitively) by m, or is it m?"""
        return bool(self.closure_mask[m] >> self.mod_index[d] & 1)

    def topo(self, mods):
        """mods in import order (DFS, sorted, so deterministic)."""
        out, seen = [], set()
        for r in sorted(mods):
            if r in seen:
                continue
            seen.add(r)
            stack = [(r, iter(sorted(self.project_imports(r))))]
            while stack:
                m, it = stack[-1]
                nx = next(it, None)
                if nx is None:
                    out.append(m)
                    stack.pop()
                elif nx not in seen:
                    seen.add(nx)
                    stack.append((nx, iter(sorted(self.project_imports(nx)))))
        want = set(mods)
        return [m for m in out if m in want]

    def ext_imports(self, mods):
        """Non-project imports of mods and of the project modules they import. An external
        theorem's module (`Theorems.…`, reported by DeclGraph through --also) is neither walked
        nor listed: files import it only where they use the theorem (the external map).

        With `stub_definitions` set (config `carry_stub_definitions`; carve_pipeline's native mode sets
        it), the `Definitions.*` imports of such a theorem module are listed for the module importing
        it, as that module's own direct imports are: a native tree's module can reach a published
        bundle only through the theorem stubs it imports and still `open` its namespaces, and a
        carved file that keeps the `open` line imports a stub only where it uses the theorem (Artin
        KP 2026-11-16: "unknown namespace `M4aHerbrand`", then `HeckeCharacter`, in two bundles
        carved from `C0ZA`). Off by default: an OpenAI port re-declares its bundles' material, and
        there the same imports leaked a theorem's bundle into Mathlib-only statements
        (CrouzeixHilbert 2026-10-19)."""
        seen, out, todo = set(), [], list(mods)
        carry = getattr(self, 'stub_definitions', False)
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            seen.add(m)
            for x in self.imports.get(m, []):
                if x in self.infos and x.startswith('Theorems.'):
                    if carry:
                        for y in self.imports.get(x, []):
                            if y.startswith('Definitions.') and y not in out:
                                out.append(y)
                    continue
                if x in self.infos:
                    todo.append(x)
                elif x not in out and x != 'Init':
                    out.append(x)
        return sorted(out)

    # ---------------------------------------------------------- nodes
    def _build_nodes(self):
        self.nodes, self.owner, self.cmd_node = {}, {}, {}
        starts = {}
        for m, info in self.infos.items():
            starts[m] = [(c.start.line, c.start.col) for c in info.commands]
        ranged = collections.defaultdict(list)          # (module, cmd) -> constants
        made = collections.defaultdict(list)            # the same, for an `attribute` command that declares constants
        for n, x in self.consts.items():
            m = x['m']
            if m not in self.infos or not x.get('r'):
                continue
            pos = (x['r'][0], x['r'][1])
            i = bisect.bisect_right(starts[m], pos) - 1
            if i < 0:
                continue
            c = self.infos[m].commands[i]
            if (c.end.line, c.end.col) >= pos and generating_entries(c):
                made[(m, i)].append(n)
                continue
            if (c.end.line, c.end.col) < pos or not _is_decl_command(c):
                continue                                 # a notation's parser constants, …
            ranged[(m, i)].append(n)
        for (m, i), ns in ranged.items():
            info = self.infos[m]
            c = info.commands[i]
            want = c.names[0] if c.names else None
            prim = next((n for n in sorted(ns) if pubname(n) == want), None) or \
                min(ns, key=lambda n: (self.consts[n]['r'][0], self.consts[n]['r'][1], n))
            x = self.consts[prim]
            a, b = info.command_span(i)
            node = Node(prim, m, i, sorted(ns), x['k'], x['k'] == 'theorem', x['i'],
                        any(self.consts[n]['s'] for n in ns), x['u'], b - a,
                        prim.startswith('_private.'), attributed=bool(c.attrs))
            self.nodes[prim] = node
            self.cmd_node[(m, i)] = prim
            for n in ns:
                self.owner[n] = prim
        self._own_made_constants(made)
        # generated constants without a range (`foo.proof_1`, `Foo.mk.injEq`): their name's owner
        for n, x in self.consts.items():
            if n in self.owner or x['m'] not in self.infos:
                continue
            p = n
            while '.' in p:
                p = p.rsplit('.', 1)[0]
                if p in self.owner and self.consts.get(p, {}).get('m') == x['m']:
                    self.owner[n] = self.owner[p]
                    self.nodes[self.owner[p]].names.append(n)
                    self.nodes[self.owner[p]].sorry |= x['s']
                    break
        # Mathlib's `derive_fintype% _` (`instance : Fintype T := derive_fintype% _`) names its helpers after T, not after the
        # instance it runs in; one whose recorded constants include a later command's declaration was made by that command.
        # Owned by T, `T.proxyTypeEquiv` made T need its own instance: "bundle dependency cycle" (q685 2026-12-29, 54 types)
        for n in [n for n in self.owner if n.endswith(('.proxyType', '.proxyTypeEquiv')) and not self.consts[n].get('r')]:
            x, old = self.consts[n], self.nodes[self.owner[n]]
            new = max((self.nodes[self.owner[d]] for d in x['t'] + x['v'] if d in self.owner and self.consts[d]['m'] == x['m']),
                      key=lambda nd: nd.cmd, default=old)
            if new.cmd > old.cmd:
                old.names.remove(n)
                new.names.append(n)
                new.sorry |= x['s']
                self.owner[n] = new.key
        # a scoped notation is a node of its own: it must sit in exactly one bundle, which every
        # file opening its scope imports (Erdős 3 v2, 2026-10-16: "unknown namespace `Indicator`")
        self.scoped = {}                                 # pseudo-node key -> scope namespace
        for m, info in self.infos.items():
            for c in info.commands:
                x = scoped_scope(leanedit.text(info, c.index), c.namespace, c.short_kind)
                if x is None:
                    continue
                key = '«notation»:%s:%d' % (m, c.index)
                a, b = info.command_span(c.index)
                self.nodes[key] = Node(key, m, c.index, [], 'notation', False, False, False, [],
                                       b - a, False)
                self.cmd_node[(m, c.index)] = key
                self.scoped[key] = x
        self._scoped_cmds = {(self.nodes[k].module, self.nodes[k].cmd) for k in self.scoped}
        # so is an `export`: a declaration naming one of its aliases depends on it, and a module made
        # only of an export block is then carried too (q142 JointDickman_Counting_BilinearEnergy:
        # `namespace … / export Problem337.VaughanBilinear (energy_identity …) / end`, never pulled
        # into the pieces calling `BilinearEnergy.energy_identity`, "Unknown identifier")
        self.exports = {}                                # pseudo-node key -> export command
        self.export_alias = {}                           # full name of an alias -> [(export key, the names it may stand for)]
        for m, info in self.infos.items():
            for c in info.commands:
                if c.short_kind != 'export' or len([i for i in c.idents or [] if i['role'] == 'ref']) < 2:
                    continue
                key = '«export»:%s:%d' % (m, c.index)
                a, b = info.command_span(c.index)
                self.nodes[key] = Node(key, m, c.index, [], 'export', False, False, False, [], b - a, False)
                self.cmd_node[(m, c.index)] = key
                self.exports[key] = c
        self.by_module = collections.defaultdict(list)
        for k, nd in self.nodes.items():
            self.by_module[nd.module].append(k)
        for m in self.by_module:
            self.by_module[m].sort(key=lambda k: self.nodes[k].cmd)

    def _own_made_constants(self, made):
        """The constants an `attribute [...]` line declares (`made`: {(module, command): [name]}). Lean gives them that line's
        range, so no declaration command owned them and their users got no edge (q685 2026-12-29: 26 of 27 copies).
        * `attribute [to_additive C] X`: the line is a node of its own, C, resting on X: the copy is elaborated anew, so
          that a plan may keep the two apart. Never a published statement (its proof would copy the stub's `sorry`), so
          not a `theorem` node. So is a line whose targets are another module's or the library's.
        * `reassoc`, `simps`, `ext`, …: they join their target's node; the target's file applies the line."""
        self.copies = {}                                 # (module, cmd) -> node
        for (m, i), ns in sorted(made.items()):
            info = self.infos[m]
            c = info.commands[i]
            here = {self.owner[t] for t in attribute_targets(c) if t in self.owner and self.consts[t]['m'] == m}
            if here and not any(e.split()[0] in ('to_additive', 'to_dual') for e in generating_entries(c)):
                for n in ns:
                    x = self.consts[n]
                    uses = {self.owner.get(d) for d in x['t'] + x['v']} & here
                    k = min(uses or here, key=lambda k: (not pubname(n).startswith(pubname(k)), k))
                    self.owner[n] = k
                    self.nodes[k].names.append(n)
                continue
            prim = min(ns, key=lambda n: (len(pubname(n)), n))
            x = self.consts[prim]
            a, b = info.command_span(i)
            self.nodes[prim] = Node(prim, m, i, sorted(ns), x['k'], False, x['i'], any(self.consts[n]['s'] for n in ns),
                                    x['u'], b - a, prim.startswith('_private.'))
            self.cmd_node[(m, i)] = prim
            self.copies[(m, i)] = prim
            for n in ns:
                self.owner[n] = prim

    # ---------------------------------------------------------- names and namespaces
    def _build_names(self):
        self.pub = collections.defaultdict(list)       # public form -> env names
        self.short = collections.defaultdict(list)     # last component -> env names
        for n in self.owner:
            self.pub[pubname(n)].append(n)
            self.short[pubname(n).rsplit('.', 1)[-1]].append(n)
        self.all_pub = set(self.pub)
        # project namespaces, with the modules that bring each into existence
        nsmods = collections.defaultdict(int)
        first = {}                          # (module, namespace) -> first command creating it

        def note(m, p, i):
            if i < first.get((m, p), 1 << 30):
                first[(m, p)] = i
        for n in self.owner:
            m = self.consts[n]['m']
            bit = 1 << self.mod_index[m]
            i = self.nodes[self.owner[n]].cmd
            for p in ns_prefixes(pubname(n)):
                nsmods[p] |= bit
                note(m, p, i)
        for m, info in self.infos.items():
            bit = 1 << self.mod_index[m]
            for c in info.commands:
                if c.short_kind == 'namespace':
                    tok = leanedit.text(info, c.index).split()[1]
                    full = join(c.namespace, tok)
                    for p in ns_prefixes(full + '.x'):
                        nsmods[p] |= bit
                        note(m, p, c.index)
        for k, x in self.scoped.items():
            for p in ns_prefixes(x + '.x'):
                nsmods[p] |= 1 << self.mod_index[self.nodes[k].module]
                note(self.nodes[k].module, p, self.nodes[k].cmd)
        self.ns_mask = dict(nsmods)
        self.ns_first = first
        self.proj_ns = set(nsmods)
        # every namespace a project or external namespace lies under (proj_ns is prefix-closed,
        # ext_ns need not be): a reading outside these cannot lead an `open` to either (Carver._open)
        self.ns_stems = self.proj_ns | {p for x in self.ext_ns for p in ns_prefixes(x + '.x')}

    def ns_existed(self, ns, m, before=None):
        """Did project namespace ns exist when module m was elaborated (from m's imports or m)?
        With `before` (a command index of m): at that command, so m's own contribution counts only
        if made earlier (Erdős 3 v2 B172: `open MvPolynomial` came before the module's own
        `namespace OAI.MvPolynomial`, and meant only Lean's)."""
        mask = self.ns_mask.get(ns, 0) & self.closure_mask[m]
        if before is None:
            return bool(mask)
        own = 1 << self.mod_index[m]
        return bool(mask & ~own) or self.ns_first.get((m, ns), 1 << 30) < before

    def visible(self, n, m):
        """May module m name constant n (a private one only in its own module)?"""
        d = self.consts[n]['m']
        return d == m if n.startswith('_private.') else self.sees(m, d)

    def open_targets(self, tok, ns, m, opened=()):
        """The project namespaces `open tok`, written in namespace ns of module m with `opened`
        already open, opened."""
        if tok.startswith('_root_.'):
            cands = [tok[len('_root_.'):]]
        else:
            cands = list(dict.fromkeys([join(p, tok) for p in prefixes(ns)] + [join(o, tok) for o in opened]))
        return [c for c in cands if self.ns_existed(c, m)]

    def scope_opens(self, info, c, m):
        """The project namespaces open at command c: the `open` commands in its scopes and its own
        `open … in` heads, resolved as Lean resolved them in module m."""
        out = []
        cmds = [info.commands[i] for _, cs in c.context for i in cs]
        for oc in cmds:
            if oc.short_kind == 'open':
                for idn in oc.idents or []:
                    if idn['role'] == 'open':
                        out += self.open_targets(idn['name'], oc.namespace, m, out)
        for h in c.heads or []:
            if _head_kind(h) == 'open':
                for idn in c.idents or []:
                    if idn['role'] == 'open' and h['start'] <= idn['start'] < h['end']:
                        out += self.open_targets(idn['name'], c.namespace, m, out)
        return list(dict.fromkeys(out))

    def scope_vars(self, info, c):
        """The names the `variable` commands in force at command c bind; for a notation under `set_option hygiene false` also
        those of its scope's later ones: its body is read where the notation is used (q685 2026-12-29: `local notation
        "nW" => Nat.succ wid` before `variable (wid : Nat)`, read as a project constant `wid`, needed that constant's
        bundle, and a statement without it lost the notation: "Unknown identifier `nW`")."""
        key = ('vars', info.path, c.index)
        if key not in self._readings:
            out = set()
            late = [vc.index for vc in info.commands[c.index + 1:] if vc.short_kind == 'variable' and _in_scope(info, c.index, vc)] \
                if c.short_kind in NOTATION and _unhygienic(info, c) else []
            for cs in [cs for _, cs in c.context] + [late]:
                for vi in cs:
                    vc = info.commands[vi]
                    if vc.short_kind == 'variable':
                        out.update(n for grp in vc.binders or () for n in grp['names'])
            self._readings[key] = out
        return self._readings[key]

    def reading(self, info, c, idn):
        """What Lean resolved identifier idn of command c to (a Reading), or None when the
        elaborated port recorded nothing there (a module read without elaborating, a command
        that failed, a token that is not a term: then the text-based reading is the fallback).
        In a notation's body, a token whose head is a section variable in force is that local:
        LeanInfo resolves the body without the section's variables (oaiq-081: `local notation
        "seeded" => … run.output`, recorded as the theorem `run` of an opened namespace, so the
        statement's stub dropped the notation and the `run_oai` rename gave `run.run_oai`)."""
        if c.resolved is None:
            return None
        if c.short_kind in NOTATION and idn['name'].split('.')[0] in self.scope_vars(info, c):
            a = idn['start']
            return Reading((), (a, a + len(idn['name'].split('.')[0].encode('utf-8'))), set(), [])
        key = (info.path, c.index)
        idx = self._readings.get(key)
        if idx is None:
            # [a, b, name] for a term, + 'f' for a structure-instance field, 'b' for a binder
            ents = sorted((x[0], x[1], x[2], x[3] if len(x) > 3 else '') for x in c.resolved)
            self._reading_size += len(ents)
            if self._reading_size > READINGS_KEPT:      # read again when needed: all of q840's took 236 MB
                self._readings.clear()
                self._reading_size = len(ents)
            idx = self._readings[key] = ([(a, b, n) for a, b, n, _ in ents], [a for a, _, _, _ in ents],
                                         {(a, b): k for a, b, _, k in ents if k})
        ents, starts, kinds = idx
        s0, e0 = idn['start'], idn['end']
        lo = bisect.bisect_left(starts, s0 - 1)
        hi = bisect.bisect_left(starts, e0)
        mine = [x for x in ents[lo:hi] if x[1] <= e0 and x[1] > s0]
        if not mine:
            return None
        # a name the token declares or binds is not a use of it: read the uses when there are any
        uses = [x for x in mine if kinds.get((x[0], x[1])) != 'b']
        binder = not uses
        if uses:
            mine = uses
        at = [x for x in mine if x[0] <= s0]
        # `-W` is recorded as Neg.neg, ending where W ends: the operator before a token is not what the token
        # names (q900: `W` was then left unpinned, and a bundle read another project `W`)
        if self_named := [x for x in at if x[0] == s0]:
            at = self_named
        if not at:
            return None
        hb = min(b for _, b, _ in at)
        hs = min(a for a, b, _ in at if b == hb)
        head = tuple(sorted({n for a, b, n in at if b == hb and n}))
        return Reading(head, (hs, hb), {n for _, _, n in mine if n} if not binder else set(), mine,
                       kinds.get((hs, hb)) == 'f', binder)

    def is_project(self, n):
        return n in self.owner

    def project_name(self, n):
        """n when it is a project name; for an auxiliary constant Lean declares under a project declaration
        (`x._proof_1`, `x._proof_1_2`, `x.match_2`), which DeclGraph leaves out of the nodes' names, x; else None.
        A command naming the auxiliary (`attribute [to_additive self] x._proof_1`, q685 2026-12-26) needs x:
        without it the command counted as naming nothing of the project and went into every part of a split
        bundle, and the part without x failed with "Unknown constant"."""
        if n in self.owner:
            return n
        parts = n.split('.')
        while len(parts) > 1 and AUX_COMPONENT.fullmatch(parts[-1]):
            parts.pop()
            x = '.'.join(parts)
            if x in self.owner:
                return x
        return None

    def note_fallback(self, info, c, idn):
        self.fallbacks.append((info.path, c.start.line, idn['name']))

    def resolve(self, tok, ns, opens, m, used=None, field=False):
        """The project constants (env names) identifier `tok` may denote in module m, namespace ns,
        with project namespaces `opens` open. Over-approximates: every reading Lean could take,
        and when none, the reading with trailing fields (`h.mp`, `foo.1`) stripped. `field`: the
        token is a field (`(e).f`, `e |>.f`, `.f`; see is_field), never read lexically."""
        root = tok.startswith('_root_.')
        body = tok[len('_root_.'):] if root else tok
        for strip in range(0 if field else 3):
            # strip the token's own trailing fields, never the namespace's: inside namespace
            # `…Niltest`, `T.UnitIntervalValued` stripped as a whole name read as the structure
            # `Niltest` itself, so a binder needing a gone declaration looked satisfied (Erdős 3
            # v2 B109, B170)
            parts = body.split('.')
            if strip and len(parts) <= strip:
                break
            t = '.'.join(parts[:len(parts) - strip])
            cands = [t] if root else [join(p, t) for p in prefixes(ns)] + [join(o, t) for o in opens]
            alias = self.dup_alias.get(m, {})
            hits = [n for c in cands for n in self.pub.get(alias.get(c, c), ()) if self.visible(n, m)]
            if hits:
                return list(dict.fromkeys(hits))
        # dot notation on a local (`A.coord_eq` with `A : Space`, Erdős 3 B024), or a field
        # (`(E.rules ω).fixed_quadratic_memory`): read by its short name when that is (nearly)
        # unambiguous. `x.f` means `T.f` for the head T of x's type, so with `used` (the
        # declaration's compiled constants) a reading needs T.f or T among them (UniversalFInfinity
        # 2026-10-18: `w.support` read as Higman.RecognizingStack.support, `Subtype.val` as a
        # project structure's field `val`). That holds in a namespace shared with an external
        # bundle too (PosteriorReplicas 2026-10-23: OAI.PosteriorRegression was one, and the field
        # `fixed_quadratic_memory` became a false import of the theorem of that name); a project
        # lemma about a Mathlib type (`Finset.foo` on `s : Finset α`) has its type in the term
        if field or ('.' in tok and not tok.startswith('_root_.')):
            hits = [n for n in self.short.get(tok.rsplit('.', 1)[-1], ()) if self.visible(n, m)]
            if used is not None:
                hits = [n for n in hits if '.' in n and (n in used or n.rsplit('.', 1)[0] in used)]
            if 0 < len(hits) <= 2:
                return hits
        return []

    def resolve_lean(self, tok, ns, opens, m):
        """The reading Lean itself takes (ResolveName.resolveGlobalName): a match in the current
        namespace or an enclosing one, innermost first, wins over the root and the open namespaces;
        only without one are the root and the opens read together. Used to decide whether a
        context line still means what it meant (Hecke 7/8 B000, 2026-10-08: `variable (p : ι → O)`
        in namespace SecondPassArithmetic meant its own `O`; with it carved away, the opened
        `EisensteinEmbedding.O` and `ActualEisensteinCubic.O` became an ambiguous reading)."""
        if tok.startswith('_root_.'):
            return self.resolve(tok, ns, opens, m)
        hits, _ = self.lean_hits(tok, ns, opens, lambda n: self.visible(n, m))
        return hits or self.resolve(tok, ns, opens, m)

    def final_names(self):
        """The names the generated files give the project's declarations (`collision_renames` applied)."""
        ren = self.collision_renames()
        got = self.__dict__.get('_final_names')
        if got is None or got[0] is not ren:
            got = self.__dict__['_final_names'] = (ren, {instance_ref(n, {}, ren) for n in self.consts})
        return got[1]

    def lean_hits(self, tok, ns, opens, ok):
        """resolve_lean's search over the constants n with ok(n): (hits, fields stripped)."""
        for strip in range(3):
            parts = tok.split('.')
            if strip and len(parts) <= strip:
                break
            t = '.'.join(parts[:len(parts) - strip])
            for p in prefixes(ns)[:-1]:
                hits = [n for n in self.pub.get(join(p, t), ()) if ok(n)]
                if hits:
                    return hits, strip
            hits = [n for c in [t] + [join(o, t) for o in opens]
                    for n in self.pub.get(c, ()) if ok(n)]
            if hits:
                return list(dict.fromkeys(hits)), strip
        return [], 0

    # ---------------------------------------------------------- dependencies
    def _owners(self, names, self_key):
        out = set()
        for n in names:
            o = self.owner.get(n)
            if o and o != self_key:
                out.add(o)
        return out

    def _source_refs(self, info, c, m, me):
        return self._source_and_sig_refs(info, c, m, me)[0]

    def _source_and_sig_refs(self, info, c, m, me, before=None):
        """(all, those written before byte `before`; None: all): owners of the project names command c's source refers to (role `ref`), restricted to
        what module m could see: imported modules, or earlier commands of m."""
        opens = self.scope_opens(info, c, m)
        out, sig = set(), set()
        # a notation under hygiene false: `Fintype.card` in a body Lean could not read yet is no field of a local, so not the
        # project's only `….card` (q685); what its fields mean is in the terms that use it
        used = set() if c.short_kind in NOTATION and _unhygienic(info, c) else None
        if me in self.nodes:
            used = set()
            for n in self.nodes[me].names:
                x = self.consts.get(n)
                if x:
                    used.update(x['t'])
                    used.update(x['v'])
        for idn in c.idents or []:
            if idn['role'] not in ('ref', 'dot'):
                continue
            in_sig = before is None or idn['start'] < before
            r = self.reading(info, c, idn)
            if r is not None:
                names = sorted(r.consts)
            elif idn['role'] != 'ref':
                continue
            else:
                names = self.resolve(idn['name'], decl_ns(c), opens, m, used,
                                     field=is_field(info, idn))
                if names:
                    self.note_fallback(info, c, idn)
            for n in names:
                o = self.owner.get(n)
                if not o or o == me:
                    continue
                on = self.nodes[o]
                if on.module == m and on.cmd >= c.index:
                    continue
                out.add(o)
                if in_sig:
                    sig.add(o)
        return out, sig

    def _build_deps(self):
        self._variable_insts = {m: [(c.index, c.insts) for c in info.commands
                                    if c.short_kind == 'variable' and c.insts]
                                for m, info in self.infos.items()}
        for k, nd in self.nodes.items():
            info = self.infos[nd.module]
            c = info.commands[nd.cmd]
            if k in self.scoped:
                nd.sdeps = nd.sig = self._source_refs(info, c, nd.module, k)
                continue
            if k in self.exports:
                continue                                 # _build_export_deps
            declared = set(c.names)
            for n in nd.names:
                x = self.consts[n]
                nd.term |= self._owners(x['t'] + x['v'], k)
                if n == k or pubname(n) in declared:
                    nd.tdeps |= self._owners(x['t'], k)
            nd.sdeps, sig = self._source_and_sig_refs(info, c, nd.module, k,
                                                      before=c.value_start.byte if c.value_start else None)
            nd.sig = nd.tdeps | sig
            # the instances instance search used (a Prop instance such as `Fact`/`NeZero` is a
            # theorem whose use need not show anywhere else)
            nd.ideps = self.inst_owners(c.insts or (), k, nd.module, c.index)
            nd.sig |= self.inst_owners(c.sig_insts or (), k, nd.module, c.index)
            # a `variable` binder in scope stays in the carved file even when this declaration does
            # not use it, and elaborating it may need an instance that nothing else names
            # (Kirchberg–Rørdam: `variable (h0 : W.x 0 0 * v = v)` needs `NeZero rankNum`)
            for vi, vnames in self._variable_insts.get(nd.module, ()):
                if vi < c.index and _in_scope(info, vi, c):
                    owners = self.inst_owners(vnames, k, nd.module, vi)
                    nd.ideps |= owners
                    nd.sig |= owners
        # `attribute [simp] foo` marks foo; a notation in force is a dependency of what follows
        # that uses it: by Lean's record, the commands whose syntax contains the notation's kind
        # (and, through a notation written with another, that one's too); without a record, of
        # everything that follows in its scope (a false `import Theorems.*` edge when the piece
        # never used it: `local notation "DE" => double_eq` made size_zero, after it, need
        # double_eq, 2026-10-24)
        for m, info in self.infos.items():
            notations = []              # (opener, refs, kinds or None)
            by_kind = {}                # kind -> refs, transitively through notations it uses
            for c in info.commands:
                if c.short_kind == 'attribute':
                    for o in self._source_refs(info, c, m, None):
                        self.nodes[o].attributed = True
                        # the modules whose `attribute` commands name o (or its lifted proofs):
                        # private_theorems_kept
                        self.attribute_modules.setdefault(o, set()).add(m)
                elif c.short_kind in NOTATION and (m, c.index) not in self._scoped_cmds:
                    inner = c.context[-1][0] if c.context else None
                    refs = self._source_refs(info, c, m, None)
                    for kd in c.kinds_used or ():
                        refs |= by_kind.get(kd, set())
                    kinds = set(c.declares_kinds) if c.declares_kinds is not None else None
                    for kd in kinds or ():
                        by_kind[kd] = refs
                    notations.append((inner, refs, kinds))
                key = self.cmd_node.get((m, c.index))
                if key:
                    openers = {o for o, _ in c.context}
                    used = set(c.kinds_used) if c.kinds_used is not None else None
                    for inner, refs, kinds in notations:
                        if inner is not None and inner not in openers:
                            continue
                        if kinds is not None and used is not None and not kinds & used:
                            continue
                        self.nodes[key].ndeps |= refs - {key}
        self._cross_module_notation_deps()
        self._add_default_simp_deps()
        for k, nd in self.nodes.items():
            nd.deps = nd.term | nd.sdeps | nd.ndeps | nd.ideps
        self._build_scoped_deps()
        self._build_export_deps()

    def _cross_module_notation_deps(self):
        """A global (not local, not scoped) notation of a module m imported by m2 is a dependency of
        the declarations of m2 that use its tokens: the carved bundle of m2's declarations otherwise
        leaves the notation behind with its module, which nothing else draws from (q249: Sphere
        Eversion's `Notations` module, `notation "𝒞" => ContDiff ℝ` and `notation:70 u " ⬝ " φ:65 =>
        …`, used by every later module: "unknown identifier" at the first use). Lean's record of
        syntax kinds names only a file's own notations, so the use is read from the text, as for a
        local notation without a record. The dependency is on the first declaration of the notation's
        module, whose bundle then carries the module's global notations (keep_global)."""
        glob = []                       # (module, node key, tokens)
        for m, info in self.infos.items():
            keys = self.by_module.get(m) or []
            first = next((k for k in keys if k not in self.scoped and k in self.nodes), None)
            for c in info.commands:
                if c.short_kind not in NOTATION or (m, c.index) in self._scoped_cmds:
                    continue
                txt = leanedit.text(info, c.index)
                if _is_local(txt):
                    continue
                toks = _notation_tokens(txt)
                if not toks:
                    continue
                if first is None:
                    # a module of notations alone has no declaration to depend on: its first global
                    # notation becomes a node of its own, which draws the module (and so every global
                    # notation in it) into a bundle
                    first = '«gnotation»:%s:%d' % (m, c.index)
                    a, b = info.command_span(c.index)
                    self.nodes[first] = Node(first, m, c.index, [], 'notation', False, False, False, [],
                                             b - a, False)
                    self.cmd_node[(m, c.index)] = first
                    self.by_module[m].append(first)
                glob.append((m, first, toks))
        if not glob:
            return
        for k, nd in list(self.nodes.items()):
            if k in self.scoped or k in self.exports or k.startswith('«gnotation»') or nd.module not in self.infos:
                continue
            info = self.infos[nd.module]
            text = strip(info.slice(*info.command_span(nd.cmd)))
            for gm, first, toks in glob:
                if gm != nd.module and first != k and self.sees(nd.module, gm) and \
                        any(_uses_token(text, tk) for tk in toks):
                    nd.ndeps.add(first)

    def _build_export_deps(self):
        """An export node depends on the project declarations it exports, and a node whose source
        names one of its aliases (`N.a` for `export X (a)` in namespace N, read through the namespaces
        and `open`s at the use, as Lean reads it) on the export: the carved file needs the alias, not
        only the declaration Lean recorded (q142). A use counts when Lean resolved the token to what
        the alias names, or recorded nothing there."""
        if not self.exports:
            return
        alias = self.export_alias = collections.defaultdict(list)
        for k, c in self.exports.items():
            nd = self.nodes[k]
            refs = [i for i in c.idents or [] if i['role'] == 'ref']
            tok = refs[0]['name']
            opens = self.scope_opens(self.infos[nd.module], c, nd.module)
            cands = [tok[len('_root_.'):]] if tok.startswith('_root_.') else \
                list(dict.fromkeys([join(p, tok) for p in prefixes(c.namespace)] + [join(o, tok) for o in opens]))
            for i in refs[1:]:
                targets = {join(x, i['name']) for x in cands}
                owners = {self.owner[n] for t in targets for n in self.pub.get(t, ()) if n in self.owner}
                nd.sdeps |= owners
                alias[join(c.namespace, i['name'])].append((k, targets))
            nd.sig = set(nd.sdeps)
            nd.deps = set(nd.sdeps)
        shorts = {a.rsplit('.', 1)[-1] for a in alias}
        for k, nd in self.nodes.items():
            if k in self.exports or k in self.scoped:
                continue
            info = self.infos[nd.module]
            c = info.commands[nd.cmd]
            opens = None
            vs = c.value_start.byte if c.value_start else None
            for idn in c.idents or []:
                if idn['role'] != 'ref' or idn['name'].rsplit('.', 1)[-1] not in shorts:
                    continue
                tok = idn['name']
                if opens is None:
                    opens = self.scope_opens(info, c, nd.module)
                cands = [tok[len('_root_.'):]] if tok.startswith('_root_.') else \
                    [join(p, tok) for p in prefixes(decl_ns(c))] + [join(o, tok) for o in opens]
                r = self.reading(info, c, idn)
                meant = {pubname(n) for n in r.consts} if r is not None else None
                for a in cands:
                    for ek, targets in alias.get(a, ()):
                        en = self.nodes[ek]
                        if not (en.module == nd.module and en.cmd < nd.cmd or
                                en.module != nd.module and self.sees(nd.module, en.module)):
                            continue
                        if meant is not None and not meant & targets:
                            continue
                        nd.sdeps.add(ek)
                        nd.deps.add(ek)
                        if vs is None or idn['start'] < vs:
                            nd.sig.add(ek)

    def _add_default_simp_deps(self):
        """A declaration whose proof calls the default simp set (`simp`, `simpa`, `simp_all`,
        `dsimp`, `norm_num`, … without `only`) depends on its module's earlier `@[simp]` lemmas
        proved by `rfl`: simp uses such a lemma by definitional rewriting, which leaves no constant
        in the term (a lemma proved otherwise shows in the term when simp uses it). PeriodicLattice
        oaiq-067: `@[simp] encode_int_ofNat : encode (n : ℤ) = 2 * n := rfl` (library constants
        only, so no implicit_deps link either) and `simp [Nat.bodd]` proofs, carved into a bundle
        that did not import the lemmas ("unsolved goals"). An over-estimate: every such lemma of
        the module counts for every such call after it.

        Such a lemma of an imported module counts when its statement mentions a project definition
        the calling declaration mentions (its type or value): q135 VertexCover, `@[simp]
        tableGraph_tail … := rfl` of Encoding/FinalCNFPattern closed `queryName_correct`'s
        `simp [...]` in Machines/FinalCNFBase, and the carved bundle lacked it."""
        calls = []                       # (module, command index, node) of each default simp call
        by_def = collections.defaultdict(set)   # project definition -> (module, rfl simp lemma)
        for m, info in self.infos.items():
            lemmas = []                  # (command index from which it is a simp lemma, node)
            for c in info.commands:
                k = self.cmd_node.get((m, c.index))
                if c.short_kind == 'attribute':
                    if any(_SIMP_ATTR.match(e) for e in attribute_entries(leanedit.text(info, c.index)) or ()):
                        lemmas += [(c.index, o) for o in self._source_refs(info, c, m, None)
                                   if self._rfl_theorem(o)]
                    continue
                if not k:
                    continue
                nd = self.nodes[k]
                if any(_SIMP_ATTR.match(a) for a in c.attrs or ()) and self._rfl_theorem(k):
                    lemmas.append((c.index, k))
                if _default_simp_call(strip(leanedit.text(info, c.index))):
                    calls.append((m, k))
                    if lemmas:
                        nd.sdeps |= {o for i, o in lemmas if i < c.index and o != k}
            for _, o in lemmas:
                for d in self._mentioned(o, ('t',)):
                    by_def[d].add((m, o))
        for m, k in calls:
            nd = self.nodes[k]
            for d in self._mentioned(k, ('t', 'v')):
                nd.sdeps |= {o for lm, o in by_def.get(d, ()) if lm != m and o != k and self.sees(m, lm)}

    def _mentioned(self, k, fields):
        """The project definitions (kind def/opaque) that node k's declarations mention in the
        decl-graph fields given ('t' type, 'v' value)."""
        out = set()
        for n in self.nodes[k].names:
            for f in fields:
                out.update(x for x in (self.consts.get(n) or {}).get(f, ())
                           if (self.consts.get(x) or {}).get('k') in ('def', 'opaque'))
        return out

    def _rfl_theorem(self, k):
        """Is node k a theorem whose proof is `rfl` (simp then uses it as a dsimp lemma)?"""
        nd = self.nodes.get(k)
        if nd is not None and (nd.module, nd.cmd) in self.copies:       # the copy of one
            return any(self._rfl_theorem(self.owner.get(t))
                       for t in attribute_targets(self.infos[nd.module].commands[nd.cmd]))
        if nd is None or not nd.theorem:
            return False
        info = self.infos[nd.module]
        c = info.commands[nd.cmd]
        if c.value_start is None:
            return False
        v = strip(info.text_bytes[c.value_start.byte:c.end.byte].decode('utf-8', 'replace'))
        return bool(_RFL_VALUE.match(v))

    def _add_coercion_instances(self):
        """Record the uses of coercion instances that elaborate away. `↑p` with `CoeSort Pack Type`
        becomes `p.carrier`, `f n` with a `CoeFun` instance `f.toFun n`: Lean unfolds the instance,
        so no constant and no `insts` entry names it (Kirchberg–Rørdam, batch 3: "Function
        expected" in the bundles). The coercion function stays, so a declaration whose constants
        name one that an instance of a coercion class wraps (its value's project constants other
        than its own type's) is taken to use that instance. An over-estimate when the function is
        also written out: the instance then comes along, which costs nothing."""
        wraps, libcoe = {}, {}
        for k, nd in self.nodes.items():
            # not only those DeclGraph calls instances: a `scoped instance` is none where it reads the environment
            # (q904: `scoped instance starCoeReal : CoeTail …`, in no bundle, and 007's `(x : *ℂ)` failed)
            cls = self.instance_class(k)
            if not cls or cls[0] not in COERCION_CLASSES or not nd.instance and self.is_local_instance(k):
                continue
            ts, vs = set(), set()
            for n in nd.names:
                x = self.consts.get(n) or {}
                ts.update(x.get('t', ()))
                vs.update(x.get('v', ()))
            w = vs - ts - set(nd.names)
            if not w:
                # the wrapped function is a projection of the type's own structure
                # (`⟨fun f => f.val⟩` on `abbrev Test := {f // …}`): the instance is then used by every
                # declaration that mentions the type (Elasticity, oaiq-006)
                w = {t for t in ts - set(nd.names) if t in self.owner}
            if w:
                wraps[k] = w
            if not (w & set(self.owner)) and \
                    not any(d in self.owner for n in nd.names for d in (self.consts.get(n) or {}).get('v', ())):
                # a coercion between library types wrapping library functions (`Coe Type (Φ → Type)`
                # by `fun n _ ↦ n`; a CoeFun on ValuationSubring): nothing of the project marks its
                # uses (GRHLean002/003 2026-11-27, "Application type mismatch", "Function expected").
                # Taken as used by every declaration of a module that sees it and mentions the
                # library constants of its type (all of them when its type names none)
                lib = set()
                for n in nd.names:
                    lib.update((self.consts.get(n) or {}).get('t', ()))
                lib -= set(self.owner) | set(nd.names)
                lib = {x for x in lib if x.split('.')[0] not in COERCION_CLASSES and x not in COERCION_CLASSES}
                libcoe[k] = lib
        for k, lib in libcoe.items():
            m0 = self.nodes[k].module
            for j, nd in self.nodes.items():
                if j == k or not self.sees(nd.module, m0) or \
                        (nd.module == m0 and nd.cmd < self.nodes[k].cmd):
                    continue
                c = self.infos[nd.module].commands[nd.cmd]
                if c.insts is None:
                    continue
                tt, tv = set(), set()
                for n in nd.names:
                    x = self.consts.get(n) or {}
                    tt.update(x.get('t', ()))
                    tv.update(x.get('v', ()))
                if lib and not lib & (tt | tv):
                    continue
                c.insts = list(c.insts) + [n for n in self.nodes[k].names if n not in c.insts]
                if not lib or lib & tt:
                    # a statement's own type may need it (`Function.Injective (g A)`, g a natural
                    # transformation: GRHLean stub mono_of_app_injective)
                    c.sig_insts = list(c.sig_insts or ()) + \
                        [n for n in self.nodes[k].names if n not in (c.sig_insts or ())]
        if not wraps:
            return
        for k, nd in self.nodes.items():
            c = self.infos[nd.module].commands[nd.cmd]
            if c.insts is None or k in wraps:
                continue
            tc, vc = set(), set()
            for n in nd.names:
                x = self.consts.get(n) or {}
                tc.update(x.get('t', ()))
                vc.update(x.get('v', ()))
            for ik, w in wraps.items():
                if w & set(nd.names):      # the declaration of the wrapped type needs no instance on it
                    continue
                if w & (tc | vc):
                    c.insts = list(c.insts) + [n for n in self.nodes[ik].names if n not in c.insts]
                    if w & tc:
                        c.sig_insts = list(c.sig_insts or ()) + \
                            [n for n in self.nodes[ik].names if n not in (c.sig_insts or ())]

    def is_local_instance(self, k):
        """Is node k a `local instance` (visible only in the rest of its own section)? Read from its
        command's text alone: DeclGraph's instance flag (Meta.isInstance on the compiled
        environment) is False for every local instance, whose attribute ends with its section, so
        requiring it made this always False (2026-10-27)."""
        nd = self.nodes[k]
        if nd.cmd is None:
            return False
        return _local_instance(self.infos[nd.module], self.infos[nd.module].commands[nd.cmd])[0]

    def inst_problems(self, k):
        """[(class, {argument heads})]: what instance search solved in node k's elaboration
        (LeanInfo `inst_keys`); None without a record."""
        if k not in self._inst_problems:
            nd = self.nodes[k]
            keys = self.infos[nd.module].commands[nd.cmd].inst_keys
            self._inst_problems[k] = None if keys is None else [(x.split()[0], set(x.split()[1:])) for x in keys]
        return self._inst_problems[k]

    def instance_class(self, k):
        """(class, [argument heads]) of instance node k's conclusion (LeanInfo `declares`), or None."""
        nd = self.nodes[k]
        names = set(nd.names)
        for x in self.infos[nd.module].commands[nd.cmd].declares or ():
            if x[0] in names and x[1]:
                return x[1], x[2]
        return None

    def inst_owners(self, names, me, m, idx):
        """The nodes of the instances `names` (LeanInfo `insts`) that command idx of module m
        could have used: earlier in m, or a global or scoped one of a module m imports. Sibling
        modules' identical anonymous local instances share one generated name and one node
        (Problem340); another module's local instance is never the one used: the command that
        declared it in m is emitted again by the carver instead (Carver._reactivate)."""
        out = set()
        own = set(self.nodes[me].names) if me in self.nodes else set()
        for n in names:
            o = self.owner.get(n)
            if not o or o == me or n in own:
                continue
            on = self.nodes[o]
            if on.module == m:
                if on.cmd < idx:
                    out.add(o)
            elif self.sees(m, on.module) and not self.is_local_instance(o):
                out.add(o)
        return out

    def _scope_targets(self, tok, ns):
        """The namespaces `open tok`, written in namespace ns, may name (no existence check: a
        scope holding only notations has no constants)."""
        if tok.startswith('_root_.'):
            return {tok[len('_root_.'):]}
        return {join(p, tok) for p in prefixes(ns)}

    def _build_scoped_deps(self):
        """Every node that opens a scoped notation's scope (an `open` in its scopes or block, an
        `open … in` head, being inside the namespace, or following a core `scoped notation` in its
        block) and can see its module depends on it, statement included: the carved file repeats
        the `open`, which fails without the notation's bundle."""
        if not self.scoped:
            return
        by_scope = collections.defaultdict(list)
        for s, x in self.scoped.items():
            by_scope[x].append(s)

        def reach(a):
            seen, todo = set(), [a]
            while todo:
                for d in self.nodes[todo.pop()].deps:
                    if d not in seen and d in self.nodes:
                        seen.add(d)
                        todo.append(d)
            return seen
        reaches = {s: reach(s) for s in self.scoped}

        def sees(k, s):
            a, b = self.nodes[k], self.nodes[s]
            return a.cmd > b.cmd if a.module == b.module else self.sees(a.module, b.module)
        for m, info in self.infos.items():
            keys = [k for k in self.by_module.get(m, []) if k not in self.scoped]
            if not keys:
                continue
            blocks = collections.defaultdict(set)        # opener -> scopes opened somewhere in it
            for c in info.commands:
                if c.short_kind != 'open':
                    continue
                inner = c.context[-1][0] if c.context else None
                for idn in c.idents or []:
                    if idn['role'] == 'open':
                        blocks[inner] |= self._scope_targets(idn['name'], c.namespace) & set(by_scope)
            for k in keys:
                nd = self.nodes[k]
                c = info.commands[nd.cmd]
                want = set()
                for o, _ in c.context:
                    want |= blocks.get(o, set())
                want |= blocks.get(None, set())
                for h in c.heads or []:
                    if _head_kind(h) == 'open':
                        for idn in c.idents or []:
                            if idn['role'] == 'open' and h['start'] <= idn['start'] < h['end']:
                                want |= self._scope_targets(idn['name'], c.namespace) & set(by_scope)
                want |= {x for x in by_scope if c.namespace == x or c.namespace.startswith(x + '.')}
                got = {s for x in want for s in by_scope[x]}
                openers = {o for o, _ in c.context}
                for s in self.scoped:
                    sn = self.nodes[s]
                    sc = self.infos[sn.module].commands[sn.cmd]
                    if sn.module == m and sc.short_kind != 'scopedNS' and sc.context and \
                            sc.context[-1][0] in openers:
                        got.add(s)
                got = {s for s in got if sees(k, s) and k not in reaches[s]}
                if got:
                    nd.ndeps |= got
                    nd.sig |= got
                    nd.deps |= got

    # ---------------------------------------------------------- queries
    def closure(self, roots, stop=()):
        """roots and everything they depend on, not entering `stop` (except roots)."""
        s, todo, roots = set(), list(roots), set(roots)
        while todo:
            c = todo.pop()
            if c in s:
                continue
            s.add(c)
            if c in stop and c not in roots:
                continue
            todo += self.nodes[c].deps
        return s

    def extra_roots(self, keep, avail, skip=(), before=False, quiet=()):
        """Instances and attributed declarations of the modules keep's modules see, whose
        dependencies are all present: typeclass search and `simp` use them with no trace in the
        term (Space.size_eq under `by simp`). Returns those to add. `skip`: statements of their own, never added;
        one not in `avail` counts as absent, so nothing resting on it is added either (q895: pair_warp came in on
        size_warp, a statement the piece neither kept nor imported). `before` (a proof
        piece): one declared after everything `keep` has of its module is left out (q900: a 160 kB instance after
        `menu` took its piece over 1 MiB). `quiet`: more to skip, the same set object every time (the private
        definitions of config `local_defs`: q904 has 1.09 million, too many to go through for each piece)."""
        have = set(keep)
        there = lambda k: k in have or k in avail         # avail is asked, not copied: planning's holds 500,000
        mask, last = 0, {}                        # modules imported by a kept one; a module's last kept command
        for k in keep:
            nd = self.nodes[k]
            last[nd.module] = max(last.get(nd.module, -1), nd.cmd)
        for m in last:
            mask |= self.closure_mask[m] & ~(1 << self.mod_index[m] if before else 0)
        got = self.__dict__.get('_silent')        # once per graph: planning asks for every piece
        if got is None or got[0] is not self.nodes or got[1] != len(self.nodes) or got[2] is not quiet:
            got = self._silent = (self.nodes, len(self.nodes), quiet,
                                  [(k, nd) for k, nd in self.nodes.items()
                                   if k not in quiet and (nd.instance or nd.attributed)])
        cand = [k for k, nd in got[3] if (mask >> self.mod_index[nd.module] & 1 or nd.cmd < last.get(nd.module, -1))
                and k not in skip and not there(k)]
        added, changed = set(), True
        while changed:
            changed = False
            for k in cand:
                if k not in have and all(map(there, self.nodes[k].deps)):
                    have.add(k)
                    added.add(k)
                    changed = True
        return added

    def quiet_private(self):
        """Private definitions that act only where a term names them: no instance, and no attribute but a
        reducibility one. What typeclass search and `simp` can never use by themselves (config `local_defs`)."""
        if getattr(self, '_quiet', None) is None:
            self._quiet = {k for k, nd in self.nodes.items() if nd.private and not nd.theorem and not nd.instance
                           and nd.kind == 'def' and all(
                               a.split()[-1] in ('reducible', 'semireducible', 'irreducible', 'inline', 'noinline', 'expose')
                               for a in self.infos[nd.module].commands[nd.cmd].attrs or ())}
        return self._quiet

    def collision_renames(self):
        if getattr(self, '_collision_renames', None) is None:
            self._collision_renames = collision_renames(self)
        return self._collision_renames

    def module_privates(self, m):
        """The private declarations of module m."""
        if getattr(self, '_module_privates', None) is None:
            self._module_privates = collections.defaultdict(list)
            for n in sorted(self.owner):
                if n == self.owner[n] and n.startswith('_private.'):
                    self._module_privates[self.consts[n]['m']].append(n)
        return self._module_privates.get(m, ())

    def have_names(self, keys):
        """The public names a set of nodes declares (what a file keeping or importing them has)."""
        out = {pubname(n) for k in keys for n in self.nodes[k].names}
        # a collided private declaration is deprivatized under its rename (`helper_p3`)
        ren = self.collision_renames()
        out |= {instance_ref(n, {}, ren) for k in keys for n in self.nodes[k].names if n in ren}
        # a scoped notation's scope exists where the notation does (`open scoped X` needs it)
        return out | {self.scoped[k] + '.«notation»' for k in keys if k in self.scoped}


def instance_ref(ik, inst_names, rename):
    """The name a file uses for the local instance node ik: the name Lean gave it in a bundle that
    kept it anonymous, else its public name under any collision rename."""
    if ik in inst_names:
        return inst_names[ik]
    pn = pubname(ik)
    if ik in rename:
        return pn.rsplit('.', 1)[0] + '.' + rename[ik] if '.' in pn else rename[ik]
    return pn


def instance_imported(ik, have, rename):
    """Does an imported file carry the local instance node ik as a plain constant? Not when its
    public name is shared by collided copies (rename): `have` holds public names, so another
    copy's bundle would stand in for this one; its renamed name is in `have` only with its own."""
    if ik in rename:
        return instance_ref(ik, {}, rename) in have
    return pubname(ik) in have


def collision_renames(g):
    """Private declarations whose public names collide (two modules' `private theorem helper`, in
    one carved file or deprivatized): {env name: new short name}, the same in every file. Also each
    renamed copy of a theorem two modules declare (`Graph._split_duplicates`): its declaration and
    the references meaning it get its new name (`bound_dup1`)."""
    out = {}
    for _, _, new, _ in getattr(g, 'duplicates', ()):
        for _, n in new:
            out[n] = n.rsplit('.', 1)[-1]
    for p, ns in g.pub.items():
        decl = sorted({g.owner[n] for n in ns if n == g.owner[n]})
        if len(decl) > 1 and any(n.startswith('_private.') for n in decl):
            for i, n in enumerate(sorted(decl, key=lambda n: (g.consts[n]['m'], n))):
                if n.startswith('_private.'):
                    out[n] = p.rsplit('.', 1)[-1] + '_p%d' % i
    return out


# ================================================================ costs

def parse_build_log(text):
    """{module: seconds} from `lake build` output (`✔ [3/9] Built M (1.5s)`, `(820ms)`)."""
    out = {}
    for m in re.finditer(r'Built (\S+) \(([\d.]+)(m?s)\)', text):
        out[m.group(1)] = float(m.group(2)) / (1000 if m.group(3) == 'ms' else 1)
    return out


_KERNEL_DECIDE = re.compile(r"(?<![\w.'])(?:decide|native_decide)(?![\w'])")


def kernel_decided(value_text):
    """Does a declaration's value (comments stripped) decide something by evaluation?"""
    return bool(_KERNEL_DECIDE.search(value_text))


def kernel_weights(g):
    """{node: bytes} for the declarations proved by `decide` (`+kernel`, `native_decide`): the
    sizes of what they name directly, which the kernel evaluates. Their own text is a hundred
    bytes, so shared by size alone they look free (oaiq-098: 3559 `decide +kernel` lemmas planned
    as one 55 s bundle took 2806 s)."""
    out = {}
    for k, nd in g.nodes.items():
        info = g.infos.get(nd.module)
        if info is None:
            continue
        c = info.commands[nd.cmd]
        if (nd.module, nd.cmd) in g.copies:              # elaborated anew: as dear as what it copies, whatever its text
            out[k] = max((g.nodes[g.owner[t]].size for t in attribute_targets(c) if t in g.owner), default=0)
        if c.value_start is None:
            continue
        if kernel_decided(strip(info.text_bytes[c.value_start.byte:c.end.byte].decode('utf-8', 'replace'))):
            out[k] = sum(g.nodes[d].size for d in nd.deps if d != k and d in g.nodes)
    return out


def module_costs(g, times, scale=1.5, default=2.0, overhead=0.5, kernel=None):
    """Each module's elaboration time (from build logs; `default` when unknown), times `scale`,
    less the import overhead, shared among its declarations by text size plus `kernel` weight
    (kernel_weights)."""
    kernel = kernel or {}
    cost = {}
    for m, keys in g.by_module.items():
        w = {k: g.nodes[k].size + kernel.get(k, 0) for k in keys}
        tot = sum(w.values()) or 1
        tm = max(times.get(m, default) * scale - overhead, 0.05)
        for k in keys:
            cost[k] = tm * w[k] / tot
    return cost


def bundle_time(times, name):
    """A bundle's measurement in a times.json: carve_measure.py keys it `bundle:<name>`; older
    files used the bare name."""
    return times.get('bundle:' + name) or times.get(name)


def slow_bundles(bundles, times, limit):
    """The bundles measured (and compiled) over `limit` seconds, in plan order."""
    out = []
    for b in bundles:
        t = bundle_time(times, b['name'])
        if t and t.get('ok') and t['secs'] > limit:
            out.append(b['name'])
    return out


def calibrate_costs(cost, bundles, times, scale=1.5, overhead=5.0, floor=0.5):
    """Estimates corrected by measurement: each bundle built locally at -j1 in `secs` gets its
    declarations' costs rescaled (shares kept) to (secs - overhead) * scale, the import overhead
    being what an empty file of the same imports takes. Failed or unmeasured bundles keep their
    estimates. A re-plan on these costs splits exactly what measured heavy (Erdős 3 v2: build-log
    estimates put every bundle at 60 s; measured, 5 of 132 ran over 40 s local, up to 69 s)."""
    out = dict(cost)
    for b in bundles:
        t = bundle_time(times, b['name'])
        if not t or not t.get('ok'):
            continue
        est = sum(cost.get(k, 0.0) for k in b['nodes'])
        target = max(t['secs'] - overhead, floor) * scale
        for k in b['nodes']:
            if est > 0:
                out[k] = cost.get(k, 0.0) * target / est
            else:
                out[k] = target / len(b['nodes'])
    return out


def size_costs(g, bytes_per_second=2000):
    """Cost by size alone, when there are no build times."""
    return {k: nd.size / bytes_per_second for k, nd in g.nodes.items()}


# ================================================================ the plan

def ascii_ok(n):
    p = pubname(n)
    return all(ord(ch) < 128 for ch in p) and "'" not in p and '«' not in p


def bundle_name(prefix, i):
    return '%s%03d' % (prefix, i)


def _reduce(g_imports, ks, reach=None):
    """Drop bundles implied by importing another one of ks. `reach`: a dict the caller keeps while
    `g_imports` does not change, so what each bundle reaches is worked out once (q895: 1,600 bundles,
    a set rebuilt for each of them in each of 9,000 calls, was 85% of the plan). It holds bit masks."""
    reach = {} if reach is None else reach

    def r(k):
        if k not in reach:
            reach[k] = 0
            for j in g_imports[k]:
                reach[k] |= 1 << j | r(j)
        return reach[k]
    ks = set(ks)
    below = 0
    for k in ks:
        below |= r(k)
    return {k for k in ks if not below >> k & 1}


def chunk_bundles(g, B, cost, bundle_budget, bundle_size, band_width=4.0, frozen=()):
    """Cut bundle material B into bundles that can publish in parallel.

    A unit is one module's bundle material (it keeps the module's scopes, variables and notations
    together). Units are layered by depth in the unit dependency DAG; consecutive layers form a
    band of cost about bundle_budget * band_width, and each band is split into bundles of cost at
    most bundle_budget along the connected components of its internal dependencies (the Erdős 3
    split's scheme, 2026-10-08). `frozen`: bundles already published, [[node, ...], ...], kept
    first and unchanged. Returns [[node, ...], ...] in an order where imports come first."""
    chunks = [list(f) for f in frozen]
    done = {k for f in frozen for k in f}
    rest = set(B) - done
    U = collections.defaultdict(list)
    for k in rest:
        U[g.nodes[k].module].append(k)
    ucost = {m: sum(cost[k] for k in ks) for m, ks in U.items()}
    usize = {m: sum(g.nodes[k].size for k in ks) for m, ks in U.items()}
    udeps = {m: set() for m in U}
    for m, ks in U.items():
        for k in ks:
            for d in g.nodes[k].deps:
                if d in rest and g.nodes[d].module != m:
                    udeps[m].add(g.nodes[d].module)
    lv = {}
    for m in g.topo(list(U)):
        lv[m] = 1 + max([lv[d] for d in udeps[m] if d in lv], default=0)
    bylv = collections.defaultdict(list)
    for m in U:
        bylv[lv[m]].append(m)
    bands, cur, c = [], [], 0.0
    for level in sorted(bylv):
        lc = sum(ucost[m] for m in bylv[level])
        if cur and c + lc > bundle_budget * band_width:
            bands.append(cur)
            cur, c = [], 0.0
        cur += bylv[level]
        c += lc
    if cur:
        bands.append(cur)
    for band in bands:
        bs = set(band)
        parent = {m: m for m in band}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for m in band:
            for d in udeps[m]:
                if d in bs:
                    parent[find(m)] = find(d)
        comps = collections.defaultdict(list)
        for m in band:
            comps[find(m)].append(m)
        packs = []
        for comp in sorted(comps.values(), key=lambda cc: (-sum(ucost[m] for m in cc), sorted(cc))):
            cc = sum(ucost[m] for m in comp)
            if cc > bundle_budget:
                part, pc = [], 0.0
                for m in sorted(comp, key=lambda m: (lv[m], m)):
                    if part and pc + ucost[m] > bundle_budget and lv[m] > lv[part[-1]]:
                        packs.append(part)
                        part, pc = [], 0.0
                    part.append(m)
                    pc += ucost[m]
                if part:
                    packs.append(part)
                continue
            for p in packs:
                if sum(ucost[m] for m in p) + cc <= bundle_budget and \
                        sum(usize[m] for m in p) + sum(usize[m] for m in comp) <= bundle_size:
                    p += comp
                    break
            else:
                packs.append(list(comp))
        # a pack's own order: by level, so a pack never precedes one it depends on
        packs.sort(key=lambda p: min(lv[m] for m in p))
        chunks += [sorted(k for m in p for k in U[m]) for p in packs]
    return _order_chunks(g, chunks, len(frozen))


def _bits(mask):
    """The numbers of the bits set in mask, in order."""
    bits = bin(mask)[:1:-1]
    i = bits.find('1')
    while i >= 0:
        yield i
        i = bits.find('1', i + 1)


class _Implicit(collections.abc.Mapping):
    """implicit_deps' answer: {declaration: set of declarations}, each set held as a bit mask over the
    attributed declarations and unpacked when read. q840's plan has 18 million pairs, and as sets they took
    more memory than the graph. Every read returns a new set."""
    def __init__(self, names, masks):
        self.names, self.masks = names, masks

    def __getitem__(self, k):
        return {self.names[i] for i in _bits(self.masks[k])}

    def __iter__(self):
        return iter(self.masks)

    def __len__(self):
        return len(self.masks)

    def __contains__(self, k):
        return k in self.masks

    def drop(self, k):
        self.masks.pop(k, None)


def _implicit_index(g):
    """What implicit_deps asks of the whole graph, once per graph (plan calls it for every piece, and indexed all
    bundle material each time: 69% of q840's plan, 2026-12-23). With the attributed declarations numbered, and
    every set of them a bit mask: their names; {name: number}; {declaration: those whose statement mentions it};
    {module: its own}; and those from which a dependency path can lead to a later declaration (a later module, or
    later in the same one): one outside that set cannot need a declaration that comes after it. Last, a memo of
    {module: those of the modules it imports}, filled as asked."""
    got = g.__dict__.get('_implicit')
    if got is None:
        # by module and command: `the module's own, before command c` is then one range of bits
        # not the private definitions that act only where a term names them (q897: 98% of the attributed ones)
        quiet = g.quiet_private()
        names = sorted((a for a, nd in g.nodes.items() if nd.attributed and not nd.instance and a not in quiet),
                       key=lambda a: (g.nodes[a].module, g.nodes[a].cmd))
        num = {a: i for i, a in enumerate(names)}
        about, attributed = collections.defaultdict(int), collections.defaultdict(int)
        for a, i in num.items():
            attributed[g.nodes[a].module] |= 1 << i
            for x in g.nodes[a].sig:
                about[x] |= 1 << i
        ahead = 0
        if names:
            depth = {m: x.bit_count() for m, x in g.closure_mask.items()}   # an importer sees strictly more
            at = {k: (depth[nd.module], nd.module, nd.cmd) for k, nd in g.nodes.items()}
            users, todo = collections.defaultdict(list), []
            for c, nd in g.nodes.items():
                for d in nd.deps:
                    if d in at:
                        users[d].append(c)
                        if d != c and at[d] >= at[c]:
                            todo.append(c)
            later = set(todo)
            while todo:
                for u in users.get(todo.pop(), ()):
                    if u not in later:
                        later.add(u)
                        todo.append(u)
            for a in later & num.keys():
                ahead |= 1 << num[a]
        got = g._implicit = (names, num, dict(about), dict(attributed), ahead, {})
    return got


def implicit_deps(g, keys, B):
    """{k: attributed bundle declarations k may use with no trace in its term}: those of B visible
    from k's module (an imported module, or earlier in its own) whose statement mentions a constant
    k uses, and that do not themselves need k. `simp`/`dsimp` use rfl lemmas and `@[simps]` lemmas
    silently, so list scheduling by recorded dependencies alone could put such a lemma where k's
    bundle cannot see it (Erdős 3 v2: six bundles failed with "simp made no progress")."""
    B = B if isinstance(B, (set, frozenset)) else set(B)
    names, num, about, attributed, ahead, visible = _implicit_index(g)
    # kept while the same set B is asked with (planning: once per piece), each closure as a bit mask over B
    kept = g.__dict__.get('_needs_in_b')
    if kept is None or kept[0] is not B or kept[1] != len(B):
        kept = g._needs_in_b = (B, len(B), {}, {})
    at, needs = kept[2:]

    def needs_in_b(a, k):
        """Does the bundle declaration a need k through bundle material?"""
        if k not in B:
            return False
        if a not in needs:
            if not at:
                at.update((x, i) for i, x in enumerate(B))
            seen, todo, mask = set(), [a], bytearray(len(B) // 8 + 1)
            while todo:
                c = todo.pop()
                for d in g.nodes[c].deps:
                    if d in B and d not in seen:
                        seen.add(d)
                        todo.append(d)
                        mask[at[d] >> 3] |= 1 << (at[d] & 7)
            needs[a] = mask
        return needs[a][at[k] >> 3] >> (at[k] & 7) & 1
    if not names:
        return _Implicit(names, {})
    cands, every = {}, 0
    for k in keys:
        nd = g.nodes[k]
        cand = 0
        for x in nd.deps | nd.sig:
            cand |= about.get(x, 0)
        if cand:
            cands[k] = cand
            every |= cand
    inb = bytearray(len(names) // 8 + 1)
    for i in _bits(every):
        if names[i] in B:
            inb[i >> 3] |= 1 << (i & 7)
    inb = int.from_bytes(inb, 'little')
    found = {}
    for k, cand in cands.items():
        cand &= inb
        if not cand:
            continue
        nd = g.nodes[k]
        m = nd.module
        if m not in visible:
            mask, v = g.closure_mask[m], 0
            for d, x in attributed.items():
                if d != m and mask >> g.mod_index[d] & 1:
                    v |= x
            visible[m] = v
        got = cand & visible[m]
        own = cand & attributed.get(m, 0)
        if own:
            first = bisect.bisect_left(names, (m, nd.cmd), key=lambda a: (g.nodes[a].module, g.nodes[a].cmd))
            got |= own & ((1 << first) - 1)
        used = 0
        for d in nd.deps:
            if d in num:
                used |= 1 << num[d]
        if k in num:
            used |= 1 << num[k]
        got &= ~used
        back = got & ahead                        # a comes before k and still needs it: rarely any
        while back:
            low = back & -back
            back ^= low
            if needs_in_b(names[low.bit_length() - 1], k):
                got ^= low
        if got:
            found[k] = got
    return _Implicit(names, found)


def _packed_deps(g, over, within, extra):
    """A function: read(k) lists the dependencies in `within` of k (one of `over`), recorded and implicit,
    without k itself, sorted. Kept as arrays of numbers: there are tens of millions of them."""
    names = sorted(within)
    num = {k: i for i, k in enumerate(names)}
    packed = {}
    for k in over:
        packed[k] = array.array('I', sorted(num[d] for d in g.nodes[k].deps | extra.get(k, set()) if d in num and d != k))
    return lambda k: [names[i] for i in packed[k]] if k in packed else []


def chunk_bundles_schedule(g, B, cost, bundle_budget, bundle_size, frozen=(), extra=None):
    """Cut bundle material B into bundles by list scheduling at the declaration level.

    Declarations go in DFS post-order (a dependency first, and a module's material mostly
    together). A declaration joins the bundle of its dependencies when they all sit in one bundle
    of the highest level that still has room; otherwise it goes one level up, into the fullest
    bundle there with room, or a new one. A bundle's level is its import depth, so the depth stays
    near the dependency critical path divided by the budget instead of following the module DAG
    (Erdős 3: bands over modules gave depth 92; this gives about 16 on the same material,
    2026-10-16). `frozen` bundles come first, unchanged."""
    chunks = [list(f) for f in frozen]
    done = {k for f in frozen for k in f}
    rest = set(B) - done
    extra = extra or {}
    deps = _packed_deps(g, rest, rest, extra)
    order, seen = [], set()
    for r in sorted(rest):
        if r in seen:
            continue
        seen.add(r)
        stack = [(r, iter(deps(r)))]
        while stack:
            n, it = stack[-1]
            nx = next(it, None)
            if nx is None:
                order.append(n)
                stack.pop()
            elif nx not in seen:
                seen.add(nx)
                stack.append((nx, iter(deps(nx))))
    level, bcost, bsize, members = [], [], [], []
    where = {}
    room = collections.defaultdict(list)          # level -> bundles that may still take more
    for k in order:
        c, sz = cost.get(k, 0.0), g.nodes[k].size
        ds = {where[d] for d in deps(k) if d in where}
        top = max((level[b] for b in ds), default=0)
        tops = [b for b in ds if level[b] == top]
        b = None
        if len(tops) == 1 and bcost[tops[0]] + c <= bundle_budget and bsize[tops[0]] + sz <= bundle_size:
            b = tops[0]
        if b is None:
            lv = top + 1
            fits = [x for x in room[lv] if bcost[x] + c <= bundle_budget and bsize[x] + sz <= bundle_size]
            if fits:
                b = max(fits, key=lambda x: (bcost[x], -x))
            else:
                level.append(lv); bcost.append(0.0); bsize.append(0); members.append([])
                b = len(level) - 1
                room[lv].append(b)
        where[k] = b
        bcost[b] += c
        bsize[b] += sz
        members[b].append(k)
    for b in sorted(range(len(members)), key=lambda b: (level[b], b)):
        chunks.append(sorted(members[b]))
    return _order_chunks(g, chunks, len(frozen))


def chunk_bundles_closure(g, B, cost, bundle_budget, bundle_size, frozen=(), extra=None, slack=None):
    """Cut bundle material B into bundles grouped by what their members depend on.

    Importing a bundle brings everything it imports, so a bundle mixing declarations with unrelated
    dependencies makes every importer pay for all of them (q149, MutuallyUnbiased: bundle D228's chain
    was 1.64 GB of .olean while its own declarations needed 0.05 GB; the verifier's cold workers build
    or load an item's whole chain, and chains near 0.9 GB time out). Declarations go in DFS post-order;
    each joins the open bundle (one holding a dependency, or one whose import closure is exactly what
    it needs) that costs least: what the bundle's importers would newly pay plus what the
    declaration's importers would pay beyond its own need, in planned seconds. Over `slack` (default
    a tenth of the budget), it starts a bundle of its own. `frozen` chunks come first, unchanged."""
    slack = 0.1 * bundle_budget if slack is None else slack
    extra = extra or {}
    chunks = [list(f) for f in frozen]
    where = {k: i for i, ch in enumerate(chunks) for k in ch}
    rest = set(B) - set(where)
    deps = _packed_deps(g, B, B, extra)
    bcost = [sum(cost.get(k, 0.0) for k in ch) for ch in chunks]
    bsize = [sum(g.nodes[k].size for k in ch) for ch in chunks]
    imports = [{where[d] for k in ch for d in deps(k) if d in where and where[d] != i}
               for i, ch in enumerate(chunks)]
    nfz = len(chunks)
    clos = []
    for i in range(nfz):                   # frozen and pinned chunks come imports-first
        c = 1 << i
        for j in imports[i]:
            c |= clos[j] if j < i else 1 << j
        clos.append(c)
    importers = collections.defaultdict(set)
    bykey = collections.defaultdict(set)   # import closure (without the bundle itself) -> open bundles

    def weight(bits):
        w = 0.0
        while bits:
            low = bits & -bits
            w += bcost[low.bit_length() - 1]
            bits ^= low
        return w

    def key(b):
        return clos[b] & ~(1 << b)

    def grow(b, add):
        todo = [b]
        while todo:
            x = todo.pop()
            if clos[x] | add == clos[x]:
                continue
            bykey[key(x)].discard(x)
            clos[x] |= add
            bykey[key(x)].add(x)
            todo += importers[x]

    order, seen = [], set()
    for r in sorted(rest):
        if r in seen:
            continue
        seen.add(r)
        stack = [(r, iter([d for d in deps(r) if d in rest]))]
        while stack:
            n, it = stack[-1]
            nx = next(it, None)
            if nx is None:
                order.append(n)
                stack.pop()
            elif nx not in seen:
                seen.add(nx)
                stack.append((nx, iter([d for d in deps(nx) if d in rest])))
    for k in order:
        c, sz = cost.get(k, 0.0), g.nodes[k].size
        ds = {where[d] for d in deps(k) if d in where}
        need = 0
        for d in ds:
            need |= clos[d]
        best = None
        for b in [x for x in ds if x >= nfz] + sorted(bykey.get(need, ())):
            if bcost[b] + c > bundle_budget or bsize[b] + sz > bundle_size:
                continue
            others = 0
            for d in ds:
                if d != b:
                    others |= clos[d]
            if others >> b & 1:
                continue                   # b would import a bundle that imports b
            score = (weight(need & ~clos[b]) + weight(key(b) & ~need), -bcost[b], b)
            if best is None or score < best:
                best = score
        if best is not None and best[0] <= slack:
            b = best[2]
            add = need & ~clos[b]
            new = ds - {b} - imports[b]
            for d in new:
                importers[d].add(b)
            imports[b] |= new
            if add:
                grow(b, add)
        else:
            b = len(chunks)
            chunks.append([]); bcost.append(0.0); bsize.append(0)
            imports.append(set(ds)); clos.append(need | (1 << b))
            for d in ds:
                importers[d].add(b)
            bykey[key(b)].add(b)
        chunks[b].append(k)
        bcost[b] += c
        bsize[b] += sz
        where[k] = b
    return _order_chunks(g, [chunks[i] for i in range(nfz)] + [sorted(ch) for ch in chunks[nfz:]], nfz)


def bundle_chains(plan):
    """{bundle: frozenset of the plan's bundles importing it brings, itself included, transitively}."""
    B = {b['name']: b for b in plan.get('bundles') or ()}
    memo = {}

    def chain(n):
        if n not in memo:
            c = {n}
            for i in B[n].get('imports', []):
                if i in B:
                    c |= chain(i)
            memo[n] = frozenset(c)
        return memo[n]
    for n in B:                      # in plan order (imports first), so the recursion stays shallow
        chain(n)
    return memo


def import_closures(plan):
    """{item: frozenset of items} for every bundle, statement and piece of the plan ('bundle:B', 'statement:S',
    'piece:P'): the bundle and statement modules importing the item builds, transitively, and the item itself.
    A bundle imports bundles and statements (`statements`), a statement bundles, a piece bundles and statements
    (`imports`); external statements count as modules too (a cold worker builds them as well)."""
    B = {b['name']: b for b in plan.get('bundles') or ()}
    S = plan.get('stubs') or {}
    deps = {'bundle:' + n: ['bundle:' + i for i in b.get('imports') or () if i in B] +
            ['statement:' + s for s in b.get('statements') or () if s in S] for n, b in B.items()}
    deps.update({'statement:' + n: ['bundle:' + i for i in s.get('bundles') or () if i in B] for n, s in S.items()})
    memo = {}

    def clo(k):
        # a stack of its own, so that the plan's order does not matter and a cycle is named: q902's plan, merged from
        # two parents, kept a stale statement on a parent's bundle, and the recursion only said 'maximum recursion
        # depth exceeded' (1,225 verdicts missing from the outcome log)
        todo, path = [k], set()
        while todo:
            x = todo[-1]
            wait = [] if x in memo else [d for d in deps.get(x, ()) if d not in memo]
            if wait:
                path.add(x)
                if path.intersection(wait):
                    raise ValueError('import cycle through %s' % x)
                todo.extend(wait)
                continue
            if x not in memo:
                memo[x] = frozenset({x}.union(*(memo[d] for d in deps.get(x, ()))))
            path.discard(x)
            todo.pop()
        return memo[k]
    out = {k: clo(k) for k in deps}
    for n, p in (plan.get('pieces') or {}).items():
        c = {'piece:' + n}
        for i in p.get('bundles') or ():
            if i in B:
                c |= out['bundle:' + i]
        for s in p.get('imports') or ():
            if s in S:
                c |= out['statement:' + s]
        out['piece:' + n] = frozenset(c)
    return out


CHAIN_WARN = 150        # s: a chain over this is a defect to re-plan before publish_early (q154)
SERVER_COLD = 300       # s: the verifier's limit, which a cold worker spends building the whole chain


def chain_verdict(secs):
    """A bundle chain's verdict against the server's 300 s cold build. A verifier worker without the
    imported bundles' .olean builds them all inside the item's 300 s ("Module compilation timed out
    after 300s"): q154's plan said 369 s and its measured chains ran 1.5x the plan, up to 576 s local;
    E004 (3 s of its own, 244 s of chain) took 9 tries. Retries on warm workers cleared chains up to
    about 340 s local (q172), so this warns, never stops. That model may be out of date: in the GRHLean (⋆)
    carve (2026-11-28) all 380 bundles went live, the deepest (373-bundle chain, 14,578 s planned, 9,356 s
    measured local, 1.82 GB of .olean) on its first try in 9 min; 42 bundles hit one or two cold timeouts,
    uncorrelated with depth (openai-ports.md, "Closure chains")."""
    if secs <= CHAIN_WARN:
        return 'fits'
    if secs <= SERVER_COLD:
        return 'WARN over %d s: expect cold-worker retries' % CHAIN_WARN
    return ('WARN over the %d s cold build (pre-2026-11-28 data; GRHLean chains to 14,578 s went live): '
            'watch the retry rate in publish_early before re-planning' % SERVER_COLD)


def chain_report(g, plan, top=5):
    """The `top` bundles with the heaviest import chains: [{bundle, chain, needs, bundles}], chain and
    needs in planned seconds. `chain` is what importing the bundle brings (itself and everything it
    imports, transitively); `needs` is the part its own members' dependencies reach. A chain well over
    its need is mixing, which `"chunker": "closure"` removes (q149: MutuallyUnbiased's longest chain fell
    from 3,433 s to 601 s); a chain that is all need is the development's own weight (q153's aggregate
    tables). Verifier workers start failing near 0.75-0.9 GB of chain .olean (q149)."""
    B = {b['name']: b for b in plan['bundles']}
    where = {k: b['name'] for b in plan['bundles'] for k in b['nodes']}
    chains = bundle_chains(plan)
    chain = chains.__getitem__
    cost = lambda names: sum(B[x].get('cost', 0.0) for x in names)
    worst = sorted(B, key=lambda n: (-cost(chain(n)), n))[:top]
    rows = []
    for n in worst:
        seen, todo, reach = set(), list(B[n]['nodes']), {n}
        while todo:
            x = todo.pop()
            if x in seen or x not in g.nodes:
                continue
            seen.add(x)
            if x in where:
                reach.add(where[x])
            todo += [d for d in g.nodes[x].deps if d in where]
        rows.append({'bundle': n, 'chain': round(cost(chain(n)), 1), 'needs': round(cost(reach), 1),
                     'bundles': len(chain(n))})
    return rows


ENTRY_RATIO = 4.0       # bundled theorems this many times the definitions' planned cost: definitions pull the
ENTRY_MIN = 300.0       # development into bundles (and at least this many s of theorems). q257 `tr`: 5,420 s vs 300 s


def definition_entries(g, plan, cost, top=None):
    """The theorems the plan's (unfrozen) bundles hold because definitions need them: {'theorems', 'theorem_cost',
    'definitions', 'definition_cost', 'entries': [{entry, chain, theorems, users}], 'warn'}. An entry is a bundled
    theorem a bundled non-theorem uses directly, or one the type of a statement or of a declaration a piece keeps
    names (`sig:<name>` among its users); its chain is the bundled theorems it reaches through theorems only (itself included), costed in
    planned seconds, heaviest first. `warn` when the bundled theorems cost ENTRY_RATIO times the definitions and
    at least ENTRY_MIN s. q250/q257 `tr` (2026-11-11): a structure-valued def with proof fields and operator defs
    using kernel-bound theorems made 184 bundles and 0 statements, whose closures outgrew what the verifier builds;
    forcing the heavy entries made them statements."""
    frozen = set(plan.get('frozen') or ())
    B = {k for b in plan.get('bundles') or () if b['name'] not in frozen for k in b.get('nodes') or () if k in g.nodes}
    th = {k for k in B if g.nodes[k].theorem}
    users = {}
    for k in sorted(B - th):
        for d in g.nodes[k].deps:
            if d in th:
                users.setdefault(d, set()).add(k)
    stated = set(plan.get('stubs') or {}) | {k for p in (plan.get('pieces') or {}).values() for k in p.get('keep') or ()}
    for s in sorted(stated):
        if s in g.nodes:
            for d in g.nodes[s].sig:
                if d in th:
                    users.setdefault(d, set()).add('sig:' + s)

    def chain(e):
        seen, todo = {e}, [e]
        while todo:
            for d in g.nodes[todo.pop()].deps:
                if d in th and d not in seen:
                    seen.add(d)
                    todo.append(d)
        return seen
    rows = []
    for e, us in users.items():
        c = chain(e)
        rows.append({'entry': e, 'chain': round(sum(cost.get(x, 0.0) for x in c), 1), 'theorems': len(c),
                     'users': sorted(us)})
    rows.sort(key=lambda r: (-r['chain'], r['entry']))
    tc = round(sum(cost.get(k, 0.0) for k in th), 1)
    dc = round(sum(cost.get(k, 0.0) for k in B - th), 1)
    return {'theorems': len(th), 'theorem_cost': tc, 'definitions': len(B - th), 'definition_cost': dc,
            'entries': rows[:top] if top else rows, 'warn': tc >= ENTRY_MIN and tc >= ENTRY_RATIO * dc}


def _order_chunks(g, chunks, nfrozen):
    """Chunks topologically sorted by their dependencies (frozen ones first, as given)."""
    where = {k: i for i, ch in enumerate(chunks) for k in ch}
    deps = [{where[d] for k in ch for d in g.nodes[k].deps if d in where} - {i}
            for i, ch in enumerate(chunks)]
    order, state = list(range(nfrozen)), {}

    def visit(i):
        if state.get(i) == 2 or i < nfrozen:
            return
        if state.get(i) == 1:
            raise CarveError('bundle dependency cycle through %s' % chunks[i][:3])
        state[i] = 1
        for j in sorted(deps[i]):
            visit(j)
        state[i] = 2
        order.append(i)
    for i in range(nfrozen, len(chunks)):
        visit(i)
    return [chunks[i] for i in order]


def statement_group_order(g, needs, B):
    """The order in which make_plan builds the pinned group of each statement that bundles import:
    `needs` {statement: the bundle material its statement and whole proof need}. A group takes its
    needs closed under dependencies, less what earlier groups took; so a statement whose needs include
    material that depends (through bundle material) on another statement `a` must come after `a`, or
    its group takes what `a`'s proof needs into bundles that wait for `a` to be Proved (q257: the
    `actualSchwartz_*` fields' group took the operators and the certificate data below them before
    `tail_finite_column_bound`'s, and the plan had a publish cycle). Name order otherwise; statements
    caught in a cycle keep name order (check_plan / publish_order report the cycle)."""
    names = sorted(needs)
    num = {t: i for i, t in enumerate(names)}
    # rests[k]: the statements k rests on through bundle material, as a bit mask; one walk (q904: one per statement
    # took minutes for 1,052 of them)
    rests, users = {}, {}
    for k in B:
        m = 0
        for d in g.nodes[k].deps:
            if d in num:
                m |= 1 << num[d]
            if d in B and d != k:
                users.setdefault(d, []).append(k)
        if m:
            rests[k] = m
    waiting = {}
    for d, us in users.items():
        for k in us:
            waiting[k] = waiting.get(k, 0) + 1
    todo = [k for k in B if k not in waiting]
    while todo:
        k = todo.pop()
        m = rests.get(k, 0)
        for u in users.get(k, ()):
            if m:
                rests[u] = rests.get(u, 0) | m
            waiting[u] -= 1
            if not waiting[u]:
                todo.append(u)
    todo = [k for k in rests if waiting.get(k, 0) > 0]      # what a cycle leaves over: until nothing changes
    while todo:
        k = todo.pop()
        for u in users.get(k, ()):
            m = rests.get(u, 0) | rests[k]
            if m != rests.get(u, 0):
                rests[u] = m
                todo.append(u)
    after = {}                                   # t -> statements that must come before t
    for t in names:
        m = 0
        for k in needs[t]:
            m |= rests.get(k, 0)
        after[t] = {names[i] for i in _bits(m)} - {t}
    order, done = [], set()
    while len(order) < len(needs):
        ready = sorted(t for t in needs if t not in done and after[t] <= done)
        t = ready[0] if ready else sorted(t for t in needs if t not in done)[0]
        order.append(t)
        done.add(t)
    return order


def _bundle_reason(g, seeds, t):
    """Why theorem `t` is bundle material: the definition (a bundle seed) whose dependency chain
    reaches it, with the chain (StrictInverseFirstPower: the instance CompactSpace DiskFamily that
    several definitions need rests on the distortion theorem and Bieberbach's |a₂| ≤ 2). Only an
    error with `bundles_import_statements` off: on, `t` is published as a statement and the
    bundles import it."""
    parent, todo = {}, []
    for s in sorted(seeds):
        if not g.nodes[s].theorem and s not in parent:
            parent[s] = None
            todo.append(s)
    i = 0
    while i < len(todo):
        x = todo[i]
        i += 1
        if x == t:
            break
        for d in sorted(g.nodes[x].deps):
            if d in g.nodes and d not in parent:
                parent[d] = x
                todo.append(d)
    if t not in parent:
        return 'it is bundle material (a definition needs it)'
    chain = [t]
    while parent[chain[-1]] is not None:
        chain.append(parent[chain[-1]])
    return ('it is bundle material, because the definition %s needs it (%s); with '
            'bundles_import_statements off the bundle proves it itself. Turn that on (the default) '
            'to publish it as a statement the bundles import' % (chain[-1], ' -> '.join(reversed(chain))))


def _pin_chunks(g, pinned, B, taken, extra):
    """make_plan's `pinned` groups as bundle chunks: each group's names (owners), closed under
    dependencies and implicit dependencies within B, less what frozen bundles and earlier groups
    hold. Refuses an unknown name or one that is not bundle material."""
    if not pinned:
        return []
    groups = list(pinned.items()) if isinstance(pinned, dict) else [(str(i), grp) for i, grp in enumerate(pinned)]
    taken = set(taken)
    out = []
    for label, grp in groups:
        keys = []
        for x in grp:
            k = g.owner.get(x, x)
            if k not in g.nodes:
                raise CarveError('pinned group %s: unknown declaration %s' % (label, x))
            if k not in B:
                raise CarveError('pinned group %s: %s is not bundle material (%s)' % (
                    label, x, 'a theorem no definition needs' if g.nodes[k].theorem else
                    'not reachable from the targets'))
            keys.append(k)
        cl, todo = set(), list(keys)
        while todo:
            k = todo.pop()
            if k in cl or k in taken or k not in B:
                continue
            cl.add(k)
            todo += [d for d in g.nodes[k].deps | extra.get(k, set()) if d in g.nodes]
        taken |= cl
        if cl:
            # a group frozen bundles already hold is no bundle (q153 re-plan, 2026-11-06: all 17
            # pinned groups were published, and 17 empty bundles were refused "definition is required")
            out.append(sorted(cl))
    return out


def make_plan(g, targets, forced=(), budget=60.0, piece_size=700_000, bundle_budget=90.0,
              bundle_size=650_000, band_width=4.0, cost=None, frozen=None, bundle_prefix='Bundle',
              external_defs=None, statement_suffix='', external=(), chunker='bands', pinned=None,
              bundles_import_statements=True, promote_private=(), bundle_theorems=(),
              promote_shared=False, closure_slack=None, exclude=(), prelude=(), piece_modules=None,
              local_defs=False):
    """The split: bundles, nodes (published statements) and each node's piece.

    - Bundle material B: every reachable non-theorem, what reachable statements need, their
      closure (a theorem a definition uses is proved inside the bundle, unless it is a target or
      forced and `bundles_import_statements` makes it a statement the bundle imports), and the
      instances and attributed declarations whose dependencies
      are then present.
    - Nodes: targets and `forced`, plus theorems promoted greedily, bottom-up, until each piece
      (its closure over non-node theorems) costs at most `budget` seconds and `piece_size` bytes.
      A node needs an ASCII public name and a statement that only uses bundle material; a private
      theorem is promoted only when listed in `promote_private`, or always when it is `True` (a forced
      one always is a node).
    - `piece_modules`: also promote until each piece keeps declarations of at most this many source
      modules. Every module is a section of the written file with its own instance and simp
      attribute lists, which `piece_size` does not count.
    - `exclude`: theorems never promoted (carve.py passes config `folded`: a folded statement is
      merged back into its importers after planning, so promoting it splits nothing; q160).
    - `promote_shared`: also promote a theorem kept in several pieces once its copies beyond the
      first cost a piece's budget, and promote greedily again (the greedy pass sees one piece at a
      time: q148's seven analytic lemmas sat in 1738 pieces each).
    - `bundle_theorems`: theorems (not targets or forced) made bundle material, so each is proved
      once in a bundle and imported, instead of inside every piece that uses it (carve.py's
      `kernel_lemmas_in_bundles`: the planar packing certificate had 255k `decide +kernel` lemmas,
      one re-proved in 54 pieces, 129k s of planned piece time for a 35k s build; q148).
    - `frozen`: (old plan, [bundle names]) of bundles already published, kept as they are.
    - `external_defs`: {declaration: module} provided by someone else's published Definitions bundle
      (Erdős 3: the target's own definitions in marwahaha's Def_ErdosReciprocal). They stay out of
      bundles and pieces; files that use them import the module. Someone else's published
      standalone *theorems* go here too (carve.py's `external_theorems`, module `Theorems.Thm_…`):
      never carved or republished, available everywhere, imported where used.
    - `statement_suffix`: published statement names are `<name><suffix>` (a fresh split of a
      development whose first split already took the names), except `external` statements,
      published by someone else under their own names.
    - `pinned`: groups of definitions ([[names]] or {label: [names]}), each its own bundle right
      after the frozen ones, closed under dependencies within the bundle material (earlier groups
      and frozen bundles excepted). A statement whose definitions are all pinned imports only those
      small bundles (UniversalFInfinity: Higman's, Whitehead's and Milnor's statements, which the
      scheduler had put into an 850-declaration bundle). A name that is not bundle material is
      refused.
    - `bundles_import_statements` (default on): a target or forced theorem that definitions need
      (bundle material) is published as a statement, and the bundles whose members need it import
      that statement (`statements` in the bundle) instead of proving it: prove.md's Platform
      Imports allow `import Theorems.Thm_…` in /submit-definition (a definition built by
      Classical.choose from an imported statement published, 2026-10-18), but only once that
      theorem is Proved ("Imported platform theorems must be Proved at submission time"). So what
      its statement and proof need from the bundles is pinned into bundles of its own, and the
      order is: those bundles, the statement, its proof (accepted), then the bundles importing it.
      The stub's `sorry` shows in those bundles' axioms locally, as in a piece's. Off, such a
      theorem is a CarveError, as before.
    - `prelude`: modules every module of the development imports whose global commands matter
      everywhere (GRHLean's Base: `attribute [instance low] Classical.propDecidable`, instance
      priorities and simp set-up of library declarations, which no carved declaration names, so
      bundle GRHLean006 lost them: "failed to synthesize DecidableEq n"). All their declarations,
      theorems included, are bundle material pinned first, and every other bundle, statement and
      piece imports those bundles.
    - `local_defs`: a private definition no statement and no public definition needs stays with the proofs
      that use it, a copy in each piece, instead of being bundle material (q897: a de-meta'd port's 139,000
      hoisted helper definitions, nearly each used by one proof, would have been most of every import).
      When a piece is over `piece_size` and nothing in it can be a statement, the local definitions that one
      of its lemmas' statements needs become bundle material (`_shared_defs`) and the plan is made again."""
    args = dict(locals())
    shared = frozenset()
    while True:
        # a round of its own each time: nested in the one before, every round's sets stayed in memory (q897: 62 GB)
        plan, more = _plan_round(_shared_defs=shared, **args)
        if plan is not None:
            return plan
        if more <= shared:
            raise CarveError('planning goes round in circles: an oversized piece hands over nothing new')
        shared |= more


def _best_spill(cands, roots, out, kids, bad, piece, size):
    """What an oversized piece hands to the bundles (make_plan's `local_defs`): of the candidates [(x, is it a
    theorem)], in order, the first whose split takes most out of `piece`; the answer is the set its statement (a
    definition: itself) needs, None if no split takes anything out. `roots(x)`: where that need starts; `out(y)`: what
    y needs outside the bundles; `kids(y)`: what comes into a piece with y; `bad(y)`: y may not go to a bundle.

    Both closures are worked out once per declaration, bottom-up, as bit masks: walked anew for each candidate they
    were nearly all of q897's plan, whose pieces hold thousands of hoisted helpers."""
    num, need, fresh, sizes = {}, {}, {}, []

    def fill(tops, nxt, masks, leaf):
        for t in tops:
            if t in masks:
                continue
            stack, path = [(t, nxt(t) if not leaf(t) else ())], {t}     # path: a repaired graph may hold a cycle
            while stack:
                y, ds = stack[-1]
                late = next((d for d in ds if d not in masks and d not in path), None)
                if late is not None:
                    stack.append((late, nxt(late) if not leaf(late) else ()))
                    path.add(late)
                    continue
                stack.pop()
                path.discard(y)
                if y not in num:
                    num[y] = len(sizes)
                    sizes.append(size(y))
                m = 1 << num[y]
                for d in ds:
                    m |= masks.get(d, 0)
                masks[y] = m
    start = {x: list(roots(x)) for x, _ in cands}
    fill((r for x, _ in cands for r in start[x]), out, need, bad)
    fill((x for x, _ in cands), kids, fresh, lambda y: False)
    inside = refused = 0
    for y, i in num.items():
        inside |= (y in piece) << i
        refused |= bool(bad(y)) << i
    tables = []                                   # by byte of a mask: the size of each of its 256 subsets
    for i in range(0, len(sizes), 8):
        t = [0]
        for w in sizes[i:i + 8]:
            t += [v + w for v in t]
        tables.append(t)

    def weight(m):
        return sum(t[b] for t, b in zip(tables, m.to_bytes(len(tables), 'little')) if b)
    best = None
    for x, theorem in cands:
        m = 0
        for r in start[x]:
            m |= need[r]
        if not m or m & refused:
            continue
        gain = weight((fresh[x] | m) & inside)
        if theorem:
            gain = 4 * (gain - weight(m))         # a statement takes its proof out as well, and its definitions are few
        if best is None or gain > best[0]:
            best = (gain, m)
    if best is None or best[0] <= 0:
        return None
    names = list(num)
    return {names[i] for i in _bits(best[1])}


def _plan_round(g, targets, forced=(), budget=60.0, piece_size=700_000, bundle_budget=90.0,
              bundle_size=650_000, band_width=4.0, cost=None, frozen=None, bundle_prefix='Bundle',
              external_defs=None, statement_suffix='', external=(), chunker='bands', pinned=None,
              bundles_import_statements=True, promote_private=(), bundle_theorems=(),
              promote_shared=False, closure_slack=None, exclude=(), prelude=(), piece_modules=None,
              local_defs=False, _shared_defs=frozenset()):
    """One round of make_plan: (the plan, None), or (None, the local definitions an oversized piece hands to the
    bundles), and the plan is then made again with those as `_shared_defs`."""
    cost = cost if cost is not None else size_costs(g)
    targets, forced = list(targets), list(forced)
    for t in targets + forced:
        if t not in g.nodes:
            raise CarveError('unknown target %s' % t)
    reach = g.closure(targets + forced)
    copied = {x for k in reach for x in copy_sources(g, k)}
    for t in targets + forced:
        if t in copied:
            raise CarveError('%s cannot be a published statement: an `attribute [to_additive …]` line copies it, and from its '
                             'stub would copy `sorry`; leave it out of `forced`, and a bundle proves it' % t)
    # what a forced statement mentions is bundle material, a private one's local definitions and hoisted proofs too (q904)
    given = {d for t in targets + forced if g.nodes[t].theorem for d in g.nodes[t].sig}
    quiet = (g.quiet_private() - _shared_defs - given) if local_defs else set()
    seeds = {k for k in reach if not g.nodes[k].theorem and k not in quiet}
    for k in reach:
        if not (local_defs and g.nodes[k].private):
            seeds |= g.nodes[k].sig
    seeds |= given | (_shared_defs & reach)
    seeds |= {k for k in bundle_theorems if k in reach and k not in targets and k not in forced}
    pre = set()
    if prelude:
        # a stubbed (sorry) declaration of the prelude stays out, with what rests on it
        start = [k for k, nd in g.nodes.items() if nd.module in set(prelude)]
        start = [k for k in start if not any(g.nodes[x].sorry for x in g.closure([k]))]
        pre = g.closure(start)
        bad = sorted(k for k in pre if k in targets or k in forced)
        if bad:
            raise CarveError('prelude declarations cannot be statements: %s' % bad[:5])
        seeds |= pre
        pinned = [sorted(pre)] + (list(pinned.values()) if isinstance(pinned, dict) else list(pinned or ()))
    fz_chunks = []
    if frozen:
        old, names = frozen
        byname = {b['name']: b for b in old['bundles']}
        fz_chunks = [[k for k in byname[n]['nodes'] if k in g.nodes] for n in names]
    ext = {g.owner.get(k, k): m for k, m in (external_defs or {}).items()}
    if frozen:
        # the frozen bundles import what their own carve took from someone else's published
        # bundles (its `external_defs`), so this carve does too: otherwise those declarations
        # become bundle material of this carve, a frozen bundle "needs" them from a new bundle
        # and the plan has a cycle (oaiq-057: DimensionTen Channel extending oaiq-033's carve,
        # whose Def_DimensionTenPair this carve's targets do not import; "needs krausMap from
        # bundle OAIQ033D009, not imported")
        conflicts = {}
        for k, m in (old.get('external_defs') or {}).items():
            k = g.owner.get(k, k)
            if k in g.nodes and k not in ext:
                ext[k] = m
            elif k in ext and ext[k] != m:
                # this carve takes k from another bundle than the frozen ones did: fine when one
                # imports the other, fatal when both declare it (w2/oaiq-113: Def_BassTrace vs
                # Def_BassTorsionFree); check_plan names it if a frozen bundle then breaks
                conflicts.setdefault(m, set()).add(ext[k])
    for k in ext:
        if k not in g.nodes:
            raise CarveError('unknown external definition %s' % k)
    B = g.closure(seeds) | {k for ch in fz_chunks for k in ch}
    B |= g.extra_roots(B, set(), quiet=quiet)
    B -= set(ext)
    stmts = set()
    for t in targets + forced:
        if t in B:
            if not bundles_import_statements or not g.nodes[t].theorem:
                raise CarveError('%s cannot be a published statement: %s' % (t, _bundle_reason(g, seeds, t)))
            stmts.add(t)
    if stmts:
        # the bundles import these statements instead of proving them
        B = g.closure(seeds, stop=stmts) | {k for ch in fz_chunks for k in ch}
        B |= g.extra_roots(B, set(), quiet=quiet)
        B -= set(ext) | stmts
    extra = implicit_deps(g, B, B) if chunker in ('schedule', 'closure') else _Implicit([], {})
    for ch in fz_chunks:
        # a published bundle's imports are fixed: implicit dependencies are for new material only
        # (oaiq-088: a frozen member 'used' a lemma of a new bundle that needs the frozen bundle)
        for k in ch:
            extra.drop(k)
    pin_chunks = _pin_chunks(g, pinned, B, {k for ch in fz_chunks for k in ch}, extra)
    if stmts:
        taken = {k for ch in fz_chunks + pin_chunks for k in ch}
        groups = []
        needs = {}
        for t in stmts:
            # what t's statement and its whole proof need from the bundles: a bundle may import t
            # only once t is Proved ("Imported platform theorems must be Proved at submission
            # time", 2026-10-18), so t's piece must not need a bundle that imports t
            reach_t = g.closure([t], stop=B | (stmts - {t}))
            need_t = set(g.nodes[t].sig)
            for x in reach_t:
                need_t |= g.nodes[x].sig if x in stmts and x != t else g.nodes[x].deps
            needs[t] = {d for d in need_t if d in B}
        for t in statement_group_order(g, needs, B):
            need_t = sorted(d for d in needs[t] if d not in taken)
            grp = (_pin_chunks(g, [need_t], B, taken, extra) or [[]])[0] if need_t else []
            bad = sorted(k for k in grp if t in g.nodes[k].deps)
            if bad:
                raise CarveError('%s cannot be proved before the bundles importing it: its '
                                 'statement or proof uses %s, which needs it' % (t, bad))
            taken |= set(grp)
            if grp:
                groups.append(grp)
        pin_chunks = pin_chunks + groups
    # a group over the limits is cut like any bundle material (q153 PlanarPacking: one group of 92,000
    # table definitions was a 60 MB bundle, over prove2.me's 1 MiB cap)
    cut = []
    for ch in pin_chunks:
        if len(ch) > 1 and (sum(g.nodes[k].size for k in ch) > bundle_size or sum(cost.get(k, 0.0) for k in ch) > bundle_budget):
            # with the plan's own chunker: q153's 92,000-table group cut by the scheduler made bundles mixing
            # unrelated tables, so ~1,400 proofs imported 300+ MB with chunker `closure` everywhere else
            if chunker == 'closure':
                cut += chunk_bundles_closure(g, set(ch), cost, bundle_budget, bundle_size, (), extra, closure_slack)
            else:
                cut += chunk_bundles_schedule(g, set(ch), cost, bundle_budget, bundle_size, (), extra)
        else:
            cut.append(ch)
    pin_chunks = cut
    T = reach - B - set(ext)
    kids = {k: [d for d in g.nodes[k].deps if d in T] for k in T}
    order, seen = [], set()
    for r in sorted(T):
        if r in seen:
            continue
        seen.add(r)
        stack = [(r, iter(sorted(kids[r])))]
        while stack:
            n, it = stack[-1]
            nx = next(it, None)
            if nx is None:
                order.append(n)
                stack.pop()
            elif nx not in seen:
                seen.add(nx)
                stack.append((nx, iter(sorted(kids[nx]))))
    nodes = set(targets) | set(forced)
    renames = collision_renames(g)

    b_or_ext = B | set(ext)
    excluded = set(exclude)

    def ok_node(k):
        nd = g.nodes[k]
        # not a statement whose universes occur only under `max`: the verifier's statement check can
        # get "stuck at solving universe constraint" there (oaiq-124); it stays in its importers'
        # pieces, as `fold` would put it
        return nd.theorem and not nd.private and ascii_ok(k) and nd.sig <= b_or_ext and \
            k not in renames and k not in excluded and not max_only_universes(g, k) and \
            not instance_command(g, k) and k not in copied

    for t in sorted(nodes):
        if instance_command(g, t):
            raise CarveError('%s cannot be a published statement: it is an `instance` command, and a statement '
                             'stub must be a theorem; make it `@[instance] theorem` by a port patch (q241 '
                             'poly_forms) or leave it out of `forced`' % t)
        if not g.nodes[t].theorem or g.nodes[t].sig - B - set(ext):
            raise CarveError('%s cannot be a published statement: %s' % (
                t, 'not a theorem' if not g.nodes[t].theorem else
                'its statement needs %s' % sorted(g.nodes[t].sig - B - set(ext))))

    def private_ok(k):
        nd = g.nodes[k]
        return nd.private and nd.theorem and ascii_ok(k) and nd.sig <= b_or_ext and k not in renames \
            and k not in excluded and not max_only_universes(g, k) and not instance_command(g, k) and k not in copied

    if promote_private:
        # the automatic split of a slow piece (carve_pipeline calibrate_pieces) may promote these
        # private lemmas as well, as a `forced` private node name is: published under their public
        # name, deprivatized in the stub (oaiq-091: pieces of 60 and 394 private lemmas, forced by hand)
        # `True`: every private theorem (q152: 289,505 certificate lemmas leaving the bundles)
        public_ok, allowed = ok_node, None if promote_private is True else set(promote_private)

        def ok_node(k):
            return public_ok(k) or ((allowed is None or k in allowed) and private_ok(k))

    def fresh(n):
        s, todo = set(), [n]
        while todo:
            c = todo.pop()
            if c in s:
                continue
            s.add(c)
            todo += [d for d in kids[c] if d not in nodes and d not in spilled]
        return s

    def pcost(s):
        return sum(cost.get(x, 0.0) for x in s)

    def psize(s):
        return sum(g.nodes[x].size for x in s)

    spilled = set()                       # local definitions handed to the bundles (local_defs)
    # a bundle may import a target or forced statement, not one this round promoted
    fixed = (set(targets) | set(forced)) if bundles_import_statements else set()
    light = {}

    def outside(y):
        return [d for d in g.nodes[y].deps if d not in b_or_ext and d not in fixed]

    def heavy(y):
        """May the promoted statement y not go into a bundle with a local definition naming it? Its whole proof
        goes with it, so that must be small (q897: hoisted lemmas of 2-6 KB held 2.8 MB pieces together)."""
        if y not in light:
            seen, todo, left = {y}, [y], piece_size // 4
            while todo and left >= 0:
                c = todo.pop()
                left -= g.nodes[c].size
                new = [d for d in outside(c) if d not in seen]
                seen.update(new)
                todo += new
            light[y] = left >= 0
        return not light[y]

    def spill(n, s):
        """Make a split of the oversized piece s of n possible: the local definitions the statement of one of
        its lemmas needs become bundle material, the lemma being the one whose statement then takes most out
        of the piece; with none, the largest definition that stands without a published statement."""
        def cand(x):
            nd = g.nodes[x]
            return not (x == n or x in nodes or x in excluded or nd.theorem and (
                x in renames or not ascii_ok(x) or instance_command(g, x) or max_only_universes(g, x)))
        need = _best_spill([(x, g.nodes[x].theorem) for x in sorted(s) if cand(x)],
                           lambda x: [d for d in g.nodes[x].sig if d not in b_or_ext] if g.nodes[x].theorem else [x],
                           outside, lambda y: [d for d in kids[y] if d not in nodes and d not in spilled],
                           lambda y: g.nodes[y].sorry or y in nodes and heavy(y), s, lambda y: g.nodes[y].size)
        if need is None:
            return False
        spilled.update(need)
        b_or_ext.update(need)
        return True

    def mods(s):
        return len({g.nodes[x].module for x in s})

    def promote():
        # memo: what a theorem already passed weighs with its closure. Not the closure itself: kept for each of
        # the 1.2 million theorems of q897's graph, those took over 100 GB
        over, memo = [], {}

        def weigh(by, k):
            return memo[k][by] if k in memo else by({k})
        for n in order:
            s = fresh(n)
            while pcost(s) > budget or psize(s) > piece_size or (piece_modules and mods(s) > piece_modules):
                crowded = bool(piece_modules) and mods(s) > piece_modules
                cand = [k for k in kids[n] if k not in nodes and ok_node(k)] or \
                    [x for x in s if x != n and x not in nodes and ok_node(x)]
                if not cand and (psize(s) > piece_size or crowded):
                    # the size cap is the verifier's (1 MiB file), not an estimate calibrate re-measures:
                    # a piece left over it cannot be sent, so its private lemmas are promoted too (q840:
                    # 4,148 hoisted `ec…` proof lemmas of a de-meta'd module made one 2.8 MB piece)
                    cand = [x for x in s if x != n and x not in nodes and private_ok(x)]
                    by = psize
                else:
                    by = pcost
                if crowded and pcost(s) <= budget:
                    by = mods
                if not cand and local_defs and psize(s) > piece_size and spill(n, s):
                    s = fresh(n)
                    continue
                if not cand:
                    if pcost(s) > budget or psize(s) > piece_size:
                        over.append(n)
                    break
                k = max(cand, key=lambda k: (weigh(by, k), k))
                nodes.add(k)
                s = fresh(n)
            memo[n] = {pcost: pcost(s), psize: psize(s), mods: mods(s) if piece_modules else 0}
        return over

    over = promote()
    shared = set()
    for _ in range(3 if promote_shared else 0):
        # a theorem every piece keeps costs its time once per piece: promoted when the copies beyond
        # the first add up to a piece's budget, then the greedy pass runs again from scratch (q148)
        uses = collections.Counter(x for n in nodes for x in fresh(n) if x != n)
        new = {x for x, c in uses.items() if c > 1 and cost.get(x, 0.0) * (c - 1) >= budget
               and x not in nodes and ok_node(x)}
        if not new:
            break
        shared |= new
        nodes.clear()
        nodes.update(set(targets) | set(forced) | shared)
        over = promote()
    if spilled:
        return None, frozenset(spilled)       # hoisted proofs too: a statement may need nothing else
    if chunker == 'schedule':
        chunks = chunk_bundles_schedule(g, B, cost, bundle_budget, bundle_size, fz_chunks + pin_chunks, extra)
    elif chunker == 'closure':
        chunks = chunk_bundles_closure(g, B, cost, bundle_budget, bundle_size, fz_chunks + pin_chunks, extra,
                                       closure_slack)
    else:
        chunks = chunk_bundles(g, B, cost, bundle_budget, bundle_size, band_width, fz_chunks + pin_chunks)
    if frozen:
        names = list(frozen[1]) + [None] * (len(chunks) - len(frozen[1]))
    else:
        names = [None] * len(chunks)
    used = {n for n in names if n}
    i = 0
    for j, n in enumerate(names):
        if n is None:
            while bundle_name(bundle_prefix, i) in used:
                i += 1
            names[j] = bundle_name(bundle_prefix, i)
            used.add(names[j])
    bidx = {k: j for j, ch in enumerate(chunks) for k in ch}
    bimp = [set() for _ in chunks]
    nfz = len(fz_chunks)
    for j, ch in enumerate(chunks):
        if j < nfz and 'imports' in byname[names[j]]:
            # a published bundle imports what it was published with, never a new bundle: what its
            # members seem to need beyond that is inferred by newer graph rules (oaiq-120: the
            # published B000 "needed" 37 declarations of new bundles, and two import cycles)
            bimp[j] = {names.index(x) for x in byname[names[j]]['imports'] if x in names[:nfz]}
            continue
        for k in ch:
            for d in g.nodes[k].deps | extra.get(k, set()):
                if d in bidx and bidx[d] != j and not (j < nfz and bidx[d] >= nfz):
                    bimp[j].add(bidx[d])
    reach_b = {}                          # bimp is complete: shared by every _reduce below
    red = [_reduce(bimp, bimp[j], reach_b) for j in range(len(chunks))]
    bundles = [{'name': names[j], 'nodes': chunks[j], 'imports': [names[i] for i in sorted(red[j])],
                'cost': round(pcost(chunks[j]), 2), 'size': psize(chunks[j])}
               for j in range(len(chunks))]
    for j, b in enumerate(bundles):
        sts = sorted({d for k in chunks[j] for d in g.nodes[k].deps if d in stmts})
        if sts:
            b['statements'] = sts

    def need(keys):
        ex = implicit_deps(g, keys, B) if chunker in ('schedule', 'closure') else {}
        return {bidx[d] for x in keys for d in g.nodes[x].deps | ex.get(x, set()) | {x} if d in bidx}
    pieces, stubs = {}, {}
    for n in sorted(nodes):
        if getattr(g.nodes[n], 'stated', False):
            # a stated leaf (mark_stated) is published Open: its statement only, never a piece
            sb = {bidx[d] for d in g.nodes[n].sig if d in bidx}
            stubs[n] = {'bundles': [names[i] for i in sorted(_reduce(bimp, sb, reach_b))]}
            continue
        keep = fresh(n)
        imps = {d for x in keep for d in g.nodes[x].deps if d in nodes and d not in keep}
        bks = need(keep) - {bidx[x] for x in keep if x in bidx}
        in_bundles = _bundle_closure(bimp, bks)
        avail = _Avail(B, bidx, in_bundles, imps, ext)
        # an external declaration is imported, never kept (DiamondDistortion 2026-10-19: the
        # published `@[reducible] def Edge` came back as an extra root and clashed)
        keep |= {k for k in g.extra_roots(keep, avail, skip=nodes, quiet=quiet, before=True) if k not in B and k not in ext}
        bks = need(keep - B)
        pieces[n] = {'keep': sorted(keep), 'imports': sorted(imps),
                     'bundles': [names[i] for i in sorted(_reduce(bimp, bks, reach_b))],
                     'cost': round(pcost(keep), 2), 'size': psize(keep)}
        sb = {bidx[d] for d in g.nodes[n].sig if d in bidx}
        stubs[n] = {'bundles': [names[i] for i in sorted(_reduce(bimp, sb, reach_b))]}
    plan = {'version': 1, 'targets': targets, 'forced': forced, 'bundle_prefix': bundle_prefix,
            'budget': budget, 'bundles': bundles, 'nodes': sorted(nodes), 'pieces': pieces,
            'stubs': stubs, 'over': sorted(set(over)),
            'external_defs': dict(sorted(ext.items())), 'statement_suffix': statement_suffix,
            'external': sorted(external),
            'sorry': sorted(k for k in reach | B if g.nodes[k].sorry and k not in ext)}
    st = sorted(n for n in nodes if getattr(g.nodes[n], 'stated', False))
    if st:
        plan['stated'] = st
    if local_defs:
        plan['local_defs'] = True
    if frozen:
        plan['frozen'] = list(frozen[1])
    mu = {n: max_only_universes(g, n) for n in sorted(nodes) if max_only_universes(g, n)}
    if mu:
        plan['max_only_universes'] = mu
    if frozen and conflicts:
        plan['frozen_external_conflicts'] = {m: sorted(v) for m, v in sorted(conflicts.items())}
    if pre:
        plan['prelude'] = sorted(pre)
        import_prelude(plan, pre)
    if stmts:
        for n in resolve_piece_cycles(g, plan):
            plan['pieces'][n]['cost'] = round(pcost(set(plan['pieces'][n]['keep'])), 2)
    return plan, None


def import_prelude(plan, pre):
    """Make every bundle, stub and piece of `plan` reach the bundles holding the prelude declarations
    `pre` (make_plan's `prelude`). Edits `plan` in place."""
    pos, bimp, _ = _plan_index(plan)
    P = {i for i, b in enumerate(plan['bundles']) if set(b['nodes']) & pre}
    names = [b['name'] for b in plan['bundles']]
    under = _bundle_closure(bimp, sorted(P))      # what the prelude bundles import: never made to import them
    for i, b in enumerate(plan['bundles']):
        if i in under or P <= _bundle_closure(bimp, [i]):
            continue
        bimp[i] = sorted(set(bimp[i]) | P)
        b['imports'] = [names[j] for j in sorted(_reduce(bimp, set(bimp[i])))]
        bimp[i] = [pos[x] for x in b['imports']]
    for d in list(plan['stubs'].values()) + list(plan['pieces'].values()):
        have = _bundle_closure(bimp, [pos[x] for x in d['bundles'] if x in pos])
        if not P <= have:
            d['bundles'] = [names[j] for j in sorted(_reduce(bimp, {pos[x] for x in d['bundles'] if x in pos} | P))]


def _local(g, plan):
    """The definitions never added to a piece for typeclass search or `simp` (plan made with `local_defs`)."""
    return g.quiet_private() if plan.get('local_defs') else ()


class _PieceKit:
    """What split_piece and rekeep_pieces share over one plan: `fresh(n)`, the theorems n's piece must
    prove itself (its proof's closure, stopping at the plan's statements, which it imports instead), and
    `record(n)`, the plan's piece entry for that keep. `nodes` is the plan's statement set; adding to it
    (a promotion) changes what fresh and record give from then on."""

    def __init__(self, g, plan, cost, chunker):
        self.g, self.plan, self.cost = g, plan, cost
        self.bundles = bundles = plan['bundles']
        pos = {b['name']: j for j, b in enumerate(bundles)}
        self.bidx = {k: j for j, b in enumerate(bundles) for k in b['nodes']}
        self.bimp = [{pos[x] for x in b.get('imports', ()) if x in pos} for b in bundles]
        self.B = set(self.bidx)
        self.ext = {g.owner.get(k, k) for k in plan.get('external_defs') or {}}
        self.nodes = set(plan['nodes'])
        self.chunked = chunker in ('schedule', 'closure')

    def kids(self, c):
        return [d for d in self.g.nodes[c].deps if d in self.g.nodes and d not in self.B and d not in self.ext]

    def fresh(self, x):
        s, todo = set(), [x]
        while todo:
            c = todo.pop()
            if c in s:
                continue
            s.add(c)
            todo += [d for d in self.kids(c) if d not in self.nodes]
        return s

    def pcost(self, s):
        return sum(self.cost.get(x, 0.0) for x in s)

    def need(self, keys):
        g, bidx = self.g, self.bidx
        ex = implicit_deps(g, keys, self.B) if self.chunked else {}
        return {bidx[d] for x in keys for d in g.nodes[x].deps | ex.get(x, set()) | {x} if d in bidx}

    def record(self, n):
        g, bidx, bimp, bundles, nodes, B, ext = self.g, self.bidx, self.bimp, self.bundles, self.nodes, self.B, self.ext
        keep = self.fresh(n)
        imps = {d for x in keep for d in g.nodes[x].deps if d in nodes and d not in keep}
        bks = self.need(keep) - {bidx[x] for x in keep if x in bidx}
        in_bundles = _bundle_closure(bimp, bks)
        avail = {k for j in in_bundles for k in bundles[j]['nodes']} | imps | ext
        keep |= {k for k in g.extra_roots(keep, avail, skip=nodes, quiet=_local(g, self.plan), before=True)
                 if k not in B and k not in ext}
        bks = self.need(keep - B)
        return {'keep': sorted(keep), 'imports': sorted(imps),
                'bundles': [bundles[i]['name'] for i in sorted(_reduce(bimp, bks))],
                'cost': round(self.pcost(keep), 2), 'size': sum(g.nodes[x].size for x in keep)}

    def stub(self, m):
        sb = {self.bidx[d] for d in self.g.nodes[m].sig if d in self.bidx}
        return {'bundles': [self.bundles[i]['name'] for i in sorted(_reduce(self.bimp, sb))]}


def rekeep_pieces(g, plan, names, cost, chunker='schedule'):
    """Re-derive the pieces of `names` against the plan's current statements, without promoting anything:
    a piece built before a lemma it proves became a statement (by a later split_piece, or late in make_plan's
    greedy pass) still proves its own copy, and imports the statement instead once re-derived. q259
    (2026-11-17): 8,167 of 11,095 unsent pieces kept copies of other statements (median 9); 61 of the 511
    measured were over the verifier's memory, against 2 of the 1,873 that kept none, and 2,125 memory
    "splits" that promoted nothing (re-derived only) took those pieces from a median 9,333 MiB to 6,792.
    Only a piece whose re-derived keep is a strict part of its old one changes, and it imports every copy it
    drops; one the result would put in a publish cycle (piece_cycles) keeps its old entry. Returns (new plan, [changed nodes])."""
    plan = json.loads(json.dumps(plan))
    kit = _PieceKit(g, plan, cost, chunker)
    old, changed = {}, []
    for n in names:
        if n not in plan['pieces'] or n not in g.nodes:
            continue
        r = kit.record(n)
        if set(r['keep']) < set(plan['pieces'][n]['keep']):
            # every copy it drops is imported, whether the proof names it or uses it unseen (a `simp` lemma,
            # an instance: g.extra_roots), so nothing the proof had goes missing
            dropped = set(plan['pieces'][n]['keep']) - set(r['keep'])
            r['imports'] = sorted(set(r['imports']) | (dropped & kit.nodes))
            old[n] = plan['pieces'][n]
            plan['pieces'][n] = r
            changed.append(n)
    for _ in range(5):
        cyc = {a for a, _ in piece_cycles(plan) if a in old}
        if not cyc:
            break
        for n in cyc:
            plan['pieces'][n] = old.pop(n)
            changed.remove(n)
    plan['over'] = sorted(set(plan.get('over') or ()) - set(changed) |
                          {n for n in changed if plan['pieces'][n]['cost'] > plan.get('budget', 1e9)})
    return plan, changed


def split_piece(g, plan, node, target, cost, chunker='schedule', promote_private=(), exclude=()):
    """Split one slow piece without re-planning: promote theorems its proof keeps into new statements
    (each with its own piece) until every piece involved costs at most `target`, and return
    (new plan, [new nodes]). Only `node`'s piece changes; the new nodes get a stub and a piece; every
    other bundle, statement and piece of the plan stays as it is (a piece that keeps a promoted lemma
    inline still proves its own copy). dbenbenn 2026-11-06: q153's four slow pieces were split by a
    frozen global re-plan (cost_factors), which reran promotion everywhere, changed ~2,000 other pieces'
    text and cost a day of measuring; a person would split the one piece.

    A candidate is what make_plan would promote: a theorem with an ASCII public name whose statement
    uses bundle material only, not renamed, not `exclude`d, no universe only under `max`, private only
    as `promote_private` allows (True: all). Each step promotes the candidate whose own closure is
    nearest half of the piece over budget, so the piece and the new one shrink together. Raises
    CarveError when nothing can be promoted from an over-budget piece, or when the result has a
    publish cycle (piece_cycles)."""
    plan = json.loads(json.dumps(plan))
    if node not in plan['pieces']:
        raise CarveError('%s has no piece in the plan' % node)
    kit = _PieceKit(g, plan, cost, chunker)
    B, ext, nodes, fresh, pcost = kit.B, kit.ext, kit.nodes, kit.fresh, kit.pcost
    renames = collision_renames(g)
    excluded = set(exclude)
    b_or_ext = B | ext

    def ok(k):
        nd = g.nodes.get(k)
        if nd is None or not nd.theorem or k in nodes or k in excluded or k in renames:
            return False
        if nd.private and not (promote_private is True or k in set(promote_private or ())):
            return False
        return ascii_ok(k) and nd.sig <= b_or_ext and not max_only_universes(g, k) and not instance_command(g, k)

    new, work = [], [node]
    while work:
        n = work.pop(0)
        s = fresh(n)
        while pcost(s) > target:
            total = pcost(s)
            cand = [k for k in s if k != n and ok(k)]
            if not cand:
                if n == node and not new:
                    raise CarveError('%s: nothing in its piece can be a statement (no public theorem whose '
                                     'statement uses bundle material only)' % node)
                break
            k = min(cand, key=lambda k: (abs(pcost(fresh(k)) - total / 2), k))
            nodes.add(k)
            new.append(k)
            work.append(k)
            s = fresh(n)
    for n in [node] + new:
        plan['pieces'][n] = kit.record(n)
    for m in new:
        plan['stubs'][m] = kit.stub(m)
    plan['nodes'] = sorted(nodes)
    plan['over'] = sorted(set(plan.get('over') or ()) - {n for n in [node] + new
                                                          if plan['pieces'][n]['cost'] <= target})
    cyc = [(a, b) for a, b in piece_cycles(plan) if a in [node] + new]
    if cyc:
        raise CarveError('splitting %s makes publish cycles: %s' % (node, ', '.join('%s -> %s' % x for x in cyc)))
    return plan, new


def instance_command(g, k):
    """Is node k declared by an `instance` command (`instance`, `local instance`, `scoped instance`)? An
    instance of a Prop class is a theorem, but its stub would be `instance … := sorry`, not the `theorem`
    a published statement is (q241 `poly_forms : PolyTime forms`, "no theorem in the stub" at `prose`;
    q240's split promoted a `CompleteSpace` instance): it is never a statement. `@[instance] theorem` is."""
    nd = g.nodes.get(k)
    if nd is None or nd.cmd is None:
        return False
    return g.infos[nd.module].commands[nd.cmd].decl_kind == 'instance'


def max_only_universes(g, k):
    """The universe parameters of theorem node k's statement that occur in it only under `max` or
    `imax` (DeclGraph `mu`; oaiq-124: `{σ : Type (max us v)}`, WA "stuck at solving universe
    constraint `max ?u.5 ?u.11 =?= max ?u.10 ?u.11`" though the piece measured ok locally)."""
    return list((g.consts.get(k) or {}).get('mu') or ())


def _needs_piece(plan, bimp, n):
    """Indices of the bundles that wait for piece `n`: every bundle from which publish_deps reaches
    piece:n (it imports statement n, or a statement whose proof imports a statement waiting for n, or a
    bundle importing one of them, through any chain of bundles, statements and pieces: GRHLean
    2026-11-27, piece formEnd_ext -> bundle 199 -> piece lineMultiplier -> bundle 156 -> statement
    formEnd_ext)."""
    deps = publish_deps(plan)
    rev = {}
    for x, ys in deps.items():
        for y in ys:
            rev.setdefault(y, []).append(x)
    pos = {b['name']: i for i, b in enumerate(plan['bundles'])}
    out, seen, todo = set(), {'piece:' + n}, ['piece:' + n]
    while todo:
        x = todo.pop()
        for y in rev.get(x, ()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
                if y.startswith('bundle:'):
                    out.add(pos[y[7:]])
    return out


def piece_cycles(plan):
    """[(node, bundle)]: a piece in an import cycle of publish_deps, with each bundle of that cycle (one
    that waits for the piece and that the piece waits for)."""
    deps = publish_deps(plan)
    # Tarjan's strongly connected components, iteratively
    index, low, on, stack, comps, k = {}, {}, set(), [], [], [0]
    for root in deps:
        if root in index:
            continue
        work = [(root, iter(deps.get(root, ())))]
        index[root] = low[root] = k[0]; k[0] += 1; stack.append(root); on.add(root)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is None:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        x = stack.pop(); on.discard(x); comp.append(x)
                        if x == v:
                            break
                    if len(comp) > 1:
                        comps.append(comp)
                continue
            if w not in deps:
                continue
            if w not in index:
                index[w] = low[w] = k[0]; k[0] += 1; stack.append(w); on.add(w)
                work.append((w, iter(deps.get(w, ()))))
            elif w in on:
                low[v] = min(low[v], index[w])
    out = []
    for comp in comps:
        bs = sorted(x[7:] for x in comp if x.startswith('bundle:'))
        for x in sorted(comp):
            if x.startswith('piece:'):
                for b in bs:
                    out.append((x[6:], b))
    return sorted(out)


def resolve_piece_cycles(g, plan):
    """Make each piece caught in a publish cycle (piece_cycles) self-contained: it imports only
    its own statement's bundles (published before the statement) and statements whose bundles do
    not wait for it, and keeps everything else its proof needs, bundle material included
    (ZeroTemperatureSK 2026-10-18, done by hand there with selfcontained_pieces.py). Edits `plan`
    in place; returns the nodes changed. A statement whose own bundles wait for its proof cannot
    be published at all: Unpublishable, naming every one still so once the others are resolved."""
    pos, bimp, _ = _plan_index(plan)
    names = [b['name'] for b in plan['bundles']]
    ext = set(plan.get('external_defs') or {})
    nodes = set(plan['nodes'])

    def cl(bs):
        return _bundle_closure(bimp, [pos[x] for x in bs if x in pos])

    changed = []
    # a resolved piece's new imports can put another piece in a cycle (a bundle waits for a piece
    # through the statements other proofs import, _needs_piece): repeat until none is left
    todo = sorted({c[0] for c in piece_cycles(plan)})
    rounds = 0
    while todo:
        rounds += 1
        if rounds > 50:
            raise CarveError('resolve_piece_cycles: still cycles after 50 rounds: %s' % ', '.join(todo[:10]))
        stuck = []
        for n in todo:
            try:
                _resolve_piece(g, plan, n, pos, bimp, names, ext, nodes, cl)
            except Unpublishable:
                stuck.append(n)
                continue
            if n not in changed:
                changed.append(n)
        why = {}
        for n in stuck:
            waits = cl(plan['stubs'].get(n, {}).get('bundles', [])) & _needs_piece(plan, bimp, n)
            if waits:
                why[n] = waits
        if why:
            n = min(why)
            raise Unpublishable('%s cannot be published: its statement needs bundles that wait for its proof (%s)%s' % (
                n, ', '.join(names[j] for j in sorted(why[n])),
                '; so are %d more' % (len(why) - 1) if len(why) > 1 else ''), sorted(why))
        todo = sorted({c[0] for c in piece_cycles(plan)})
    return changed


def _resolve_piece(g, plan, n, pos, bimp, names, ext, nodes, cl):
    """resolve_piece_cycles for one piece."""
    if True:
        tainted = _needs_piece(plan, bimp, n)
        own = plan['stubs'].get(n, {}).get('bundles', [])
        if cl(own) & tainted:
            raise Unpublishable('%s cannot be published: its statement needs bundles that wait for its proof' % n, [n])
        safe = {x for x in nodes if x != n and not (cl(plan['stubs'][x]['bundles']) & tainted)}
        have_b = set(cl(own))
        for x in safe:
            have_b |= cl(plan['stubs'][x]['bundles'])
        avail = {k for j in have_b for k in plan['bundles'][j]['nodes']} | ext
        stop = avail | safe
        keep = {k for k in g.closure([n], stop=stop) if k == n or k not in stop}
        keep |= {k for k in g.extra_roots(keep, stop, skip=nodes, quiet=_local(g, plan), before=True) if k not in stop}
        bad = sorted(k for k in keep if g.nodes[k].sorry)
        if bad:
            raise CarveError('self-contained piece %s would contain sorry: %s' % (n, bad))
        imps = sorted({d for k in keep for d in g.nodes[k].deps if d in safe and d not in keep})
        # what keep needs from the available bundles: its own statement's, and those of the safe
        # statements, which this piece need not import (an extra root kept for typeclass search can
        # need such a bundle's member: GRHLean 2026-11-27, "needs …, neither kept, imported nor in its
        # bundles" in 3 self-contained pieces)
        bidx = {k: i for i, b in enumerate(plan['bundles']) for k in b['nodes']}
        reach = set(cl(own))
        for x in imps:
            reach |= cl(plan['stubs'][x]['bundles'])
        need = {bidx[d] for k in keep for d in g.nodes[k].deps if d in bidx and d not in keep} & have_b
        p = plan['pieces'][n]
        p.update(keep=sorted(keep), imports=imps,
                 bundles=[names[i] for i in sorted(_reduce(bimp, set(cl(own)) | (need - reach)))],
                 size=sum(g.nodes[k].size for k in keep), selfcontained=True)


def isolate_modules(g, plan, modules, cost):
    """The plan with every bundle that mixes a module of `modules` with other modules cut so that the
    module's declarations are a bundle of their own (config `isolate_modules`; q685 pilot 2026-12-26).
    A module cut over several bundles is joined into one (_join_torn).
    Lean names a proof it lifts out of a definition `X._proof_N` only if the file holds no lifted proof of
    the same proposition yet (the aux-lemma cache is per file and keyed by the type): behind another
    module's section, a lifted proof the module build created is reused from that section instead, and
    the following numbers shift, so a text naming `X._proof_N` (`attribute [to_additive self]
    X._proof_N`, kernel junctions) reads a missing or a different constant. Alone in its file, the
    module's declarations lift their proofs as in its module build. The parts keep import order:
    the modules before it, the module, the modules after it."""
    iso = set(modules or ())
    frozen = set(plan.get('frozen') or ())       # published bundles keep their shape
    parts_of = {}
    for b in plan['bundles']:
        mods = {g.nodes[k].module for k in b['nodes']}
        if b['name'] in frozen or not mods & iso or len(mods) == 1:
            continue
        groups, cur = [], []
        for m in g.topo(mods):
            if m in iso:
                if cur:
                    groups.append(cur)
                    cur = []
                groups.append([m])
            else:
                cur.append(m)
        if cur:
            groups.append(cur)
        gi = {m: i for i, grp in enumerate(groups) for m in grp}
        parts = [[] for _ in groups]
        for k in b['nodes']:
            parts[gi[g.nodes[k].module]].append(k)
        parts_of[b['name']] = [p for p in parts if p]
    if parts_of:
        plan = split_bundles(g, plan, set(parts_of), cost, None, parts_of=parts_of)
    return _join_torn(g, plan, iso, frozen, cost)


def torn_modules(g, plan, modules):
    """{module: its bundles} for the modules of `modules` whose declarations lie in more than one bundle."""
    at = {}
    for b in plan['bundles']:
        for m in {g.nodes[k].module for k in b['nodes']} & set(modules or ()):
            at.setdefault(m, []).append(b['name'])
    return {m: ns for m, ns in sorted(at.items()) if len(ns) > 1}


def _join_torn(g, plan, iso, frozen, cost):
    """isolate_modules, second half: a chunker may have cut one module over several bundles; join them (q685
    2026-12-28: the field crossing `eoFieldIn'` reuses the 20 proofs lifted by the definition before it, which works
    only in one file). A module with a published part stays as it is (`torn_modules` lists it)."""
    for m, own in torn_modules(g, plan, iso).items():
        if frozen & set(own):
            continue
        # a bundle between the parts is cut into what does not import the module and what does (no single module is both)
        plan = _join_parts(g, plan, set(own), 'isolate_modules: ' + m, frozen, cost,
                           lambda ks: {k for k in ks if m in _module_closure(g, g.nodes[k].module)})
    return plan


def _reach(ns, edges):
    out, todo = set(), list(ns)
    while todo:
        for x in edges.get(todo.pop(), ()):
            if x not in out:
                out.add(x)
                todo.append(x)
    return out


def _join_parts(g, plan, own, label, frozen, cost, above):
    """The plan with the bundles `own` joined into one. A bundle that one of them imports and that imports another is cut in
    two first: what does not rest on them, and what does (`above`: declarations -> those that do)."""
    imps = {b['name']: set(b['imports']) for b in plan['bundles']}
    users = {}
    for n, xs in imps.items():
        for x in xs:
            users.setdefault(x, set()).add(n)
    between = (_reach(own, imps) & _reach(own, users)) - own
    if between & frozen:
        raise CarveError('%s cannot be one bundle: published %s lies between its parts' % (
            label, ', '.join(sorted(between & frozen))))
    if between:
        up = above([k for b in plan['bundles'] if b['name'] in between for k in b['nodes']])
        plan = split_bundles(g, plan, between, cost, None, parts_of={
            b['name']: [[k for k in b['nodes'] if (k in up) == u] for u in (False, True)]
            for b in plan['bundles'] if b['name'] in between})
    return _join_bundles(plan, own, label)


def keep_together(g, plan, groups, cost):
    """The plan with each group of declarations (config `keep_together`: [[names]]) in a bundle of its own, with the
    declarations between them (those that one of the group needs and that need another of it).
    For definitions whose lifted proofs other text names by number (`attribute [to_additive self] x._proof_3`): x lifts the
    same proofs under the same numbers as in its module only if its file holds, before x, the definitions whose lifted
    proofs x reuses, and nothing else that lifts one of x's (the cache is per file, isolate_modules). A module too heavy
    for one bundle keeps its numbers this way; a group of one is a definition alone (q685 2026-12-29: `markedAt` reuses
    16 proofs of `markedAtSource`; in different bundles its `_proof_1` is another proof)."""
    frozen = set(plan.get('frozen') or ())
    for group in groups or ():
        where = {k: b['name'] for b in plan['bundles'] for k in b['nodes']}
        bad = [k for k in group if k not in where]
        if bad:
            raise CarveError('keep_together: %s is not bundle material of the plan' % ', '.join(bad))
        extra = implicit_deps(g, set(where), set(where))
        down, users = {}, {}
        for k in where:
            down[k] = {d for d in g.nodes[k].deps | extra.get(k, set()) if d in where and d != k}
            for d in down[k]:
                users.setdefault(d, set()).add(k)
        over = _reach(group, users)
        mine = set(group) | (over & _reach(group, down))
        at = {where[k] for k in mine}
        if len(at) == 1 and mine == {k for k in where if where[k] in at}:
            continue
        if at & frozen:
            raise CarveError('keep_together: %s cannot be one bundle: published %s holds part of it' % (
                ', '.join(group), ', '.join(sorted(at & frozen))))
        plan = split_bundles(g, plan, at, cost, None, parts_of={
            b['name']: [[k for k in b['nodes'] if k not in mine and k not in over],
                        [k for k in b['nodes'] if k in mine],
                        [k for k in b['nodes'] if k in over and k not in mine]]
            for b in plan['bundles'] if b['name'] in at})
        own = {b['name'] for b in plan['bundles'] if set(b['nodes']) & mine}
        if len(own) > 1:
            plan = _join_parts(g, plan, own, 'keep_together: ' + ', '.join(group), frozen, cost, lambda ks: set(ks) & over)
    return plan


def kept_together(plan, groups):
    """The names of the bundles that hold a group of config `keep_together` with more than one declaration."""
    many = [set(x) for x in groups or () if len(x) > 1]
    return {b['name'] for b in plan['bundles'] if any(x <= set(b['nodes']) for x in many)}


def _module_closure(g, m):
    out, todo = set(), [m]
    while todo:
        for x in g.project_imports(todo.pop()):
            if x not in out:
                out.add(x)
                todo.append(x)
    return out


def _join_bundles(plan, own, module):
    """The plan with the bundles `own`, all of `module`, joined under the first one's name."""
    first = next(b['name'] for b in plan['bundles'] if b['name'] in own)
    to = lambda n: first if n in own else n
    merged = {}
    for b in plan['bundles']:
        n = to(b['name'])
        x = merged.setdefault(n, dict(b, name=n, nodes=[], imports=[], cost=0.0, size=0, statements=[]))
        x['nodes'] = x['nodes'] + list(b['nodes'])
        x['imports'] = sorted({to(i) for i in x['imports'] + list(b['imports'])} - {n})
        x['cost'] = round(x['cost'] + b.get('cost', 0.0), 2)
        x['size'] += b.get('size', 0)
        x['statements'] = sorted(set(x['statements']) | set(b.get('statements') or ()))
    # a statement the module's bundle imports must not need that bundle itself
    stub = {s: [to(i) for i in v['bundles']] for s, v in plan['stubs'].items()}
    order, state = [], {}

    def place(n, path):
        if state.get(n) == 2:
            return
        if state.get(n) == 1:
            raise CarveError('%s cannot be one bundle, it would import itself: %s' % (
                module, ' -> '.join(path + [n])))
        state[n] = 1
        for i in merged[n]['imports']:
            place(i, path + [n])
        for s in merged[n]['statements']:
            for i in stub.get(s, ()):
                place(i, path + [n, 'statement ' + s])
        state[n] = 2
        order.append(n)
    for n in merged:
        place(n, [])
    pos = {n: i for i, n in enumerate(order)}
    bimp = [{pos[i] for i in merged[n]['imports']} for n in order]
    red = lambda ns: [order[i] for i in sorted(_reduce(bimp, {pos[to(n)] for n in ns}))]
    bundles = []
    for n in order:
        b = merged[n]
        b['imports'] = red(b['imports'])
        if not b['statements']:
            del b['statements']
        bundles.append(b)
    return dict(plan, bundles=bundles,
                pieces={n: dict(p, bundles=red(p['bundles'])) for n, p in plan['pieces'].items()},
                stubs={n: dict(s, bundles=red(s['bundles'])) for n, s in plan['stubs'].items()})


def split_bundles(g, plan, names, cost, budget, bundle_prefix=None, top_keeps_name=False, parts_of=None):
    """The plan with each bundle in `names` cut into balanced parts of cost at most about `budget`
    (in dependency order, so a part rests only on earlier parts), and every other bundle kept as
    it is: same declarations, same name; only import lists and the bundles statements and pieces
    import are recomputed. The first part keeps the bundle's name, the others take new names.
    A measured re-plan reshuffles every bundle; this touches only the slow ones (Erdős 3 v2,
    2026-10-17: 11 of 298 bundles over 60 s local).

    `top_keeps_name`: when the last part reaches every other part through its imports (the parts form
    a chain), it keeps the old name instead, and whatever imported the old bundle imports it still,
    getting the other parts through it: no importer's text changes (q172: after publish_early, a
    split of OAIQ106E011 changed seven importers, each locked as frozen).

    `parts_of`: {bundle name: [[nodes], …]}, the parts to cut those bundles into instead of balancing them by
    cost (`isolate_modules`)."""
    prefix = bundle_prefix or plan.get('bundle_prefix', 'Bundle')
    B = {k for b in plan['bundles'] for k in b['nodes']}
    extra = implicit_deps(g, B, B)
    used = {b['name'] for b in plan['bundles']}
    nxt = [0]

    def fresh_name():
        while bundle_name(prefix, nxt[0]) in used:
            nxt[0] += 1
        used.add(bundle_name(prefix, nxt[0]))
        return bundle_name(prefix, nxt[0])
    chunks, cnames, top_of = [], [], {}
    for b in plan['bundles']:
        if b['name'] not in names:
            chunks.append(list(b['nodes']))
            cnames.append(b['name'])
            continue
        mine = list(b['nodes'])
        if parts_of and b['name'] in parts_of:
            parts = [list(p) for p in parts_of[b['name']] if p]
            top = False
        else:
            inside = set(mine)
            total = sum(cost.get(k, 0.0) for k in mine)
            k = max(1, -(-int(total * 1000) // int(budget * 1000)))
            if k == 1:
                chunks.append(mine)
                cnames.append(b['name'])
                continue
            target = total / k
            # dependency order (stable): a declaration after everything of this bundle it needs
            order, seen = [], set()

            def visit(x):
                if x in seen:
                    return
                seen.add(x)
                for d in sorted(g.nodes[x].deps | extra.get(x, set())):
                    if d in inside:
                        visit(d)
                order.append(x)
            for x in mine:
                visit(x)
            parts, cur, cc = [], [], 0.0
            for x in order:
                c = cost.get(x, 0.0)
                if cur and cc + c > target * 1.1 and len(parts) < k - 1:
                    parts.append(cur)
                    cur, cc = [], 0.0
                cur.append(x)
                cc += c
            parts.append(cur)
            top = top_keeps_name and _parts_form_chain(g, parts, extra)
        mine_names = []
        for i, part in enumerate(parts):
            chunks.append(part)
            keep = (i == len(parts) - 1) if top else (i == 0)
            mine_names.append(b['name'] if keep else fresh_name())
        cnames += mine_names
        if top:
            for x in mine_names[:-1]:
                top_of[x] = b['name']
    bidx = {k: j for j, ch in enumerate(chunks) for k in ch}
    # the split keeps the plan's bundle order: a dependency counts only between parts of one split bundle
    # or toward a bundle the old one already imported. One outside that order is one the old bundle
    # compiled without: an implicit dependency (a simp lemma k may use with no trace) or a text-detected
    # one added after it was published (q249: live bundle 002 "needed" simp lemmas of the later 000 and
    # 010, and global-notation nodes of 000 from e208fd3; counted, they made an import cycle)
    origin = {k: b['name'] for b in plan['bundles'] for k in b['nodes']}
    oimp = {b['name']: set(b.get('imports') or ()) for b in plan['bundles']}
    below = {}

    def under(n):
        if n not in below:
            below[n] = set()
            for i in oimp.get(n, ()):
                below[n] |= {i} | under(i)
        return below[n]
    bimp = [set() for _ in chunks]
    for j, ch in enumerate(chunks):
        for k in ch:
            for d in g.nodes[k].deps | extra.get(k, set()):
                if d in bidx and bidx[d] != j and (origin[d] == origin[k] or origin[d] in under(origin[k])):
                    bimp[j].add(bidx[d])
    # a bundle outside a chain-split group imports its top part (the old name) for any part it needs
    for j in range(len(chunks)):
        bimp[j] = _to_tops(bimp[j], cnames, top_of, cnames[j])
    # a part may now be needed by a bundle listed before it: order the chunks topologically,
    # keeping the plan's order wherever it is already valid
    order, state = [], {}

    def place(j):
        if state.get(j) == 2:
            return
        if state.get(j) == 1:
            raise CarveError('bundle split made an import cycle at %s' % cnames[j])
        state[j] = 1
        for i in sorted(bimp[j]):
            place(i)
        state[j] = 2
        order.append(j)
    for j in range(len(chunks)):
        place(j)
    remap = {j: i for i, j in enumerate(order)}
    chunks = [chunks[j] for j in order]
    cnames = [cnames[j] for j in order]
    bimp = [{remap[i] for i in bimp[j]} for j in order]
    bidx = {k: j for j, ch in enumerate(chunks) for k in ch}
    red = [_reduce(bimp, bimp[j]) for j in range(len(chunks))]
    old = {b['name']: b for b in plan['bundles']}
    bundles = []
    for j, ch in enumerate(chunks):
        bundles.append({'name': cnames[j], 'nodes': ch, 'imports': [cnames[i] for i in sorted(red[j])],
                        'cost': round(sum(cost.get(k, 0.0) for k in ch), 2),
                        'size': sum(g.nodes[k].size for k in ch)})
    # statements the bundles import (bundles_import_statements): each part keeps those its members need
    sts_all = {s for b in plan['bundles'] for s in b.get('statements', ())}
    for b in bundles:
        sts = sorted({d for k in b['nodes'] for d in g.nodes[k].deps if d in sts_all})
        if sts:
            b['statements'] = sts
    out = dict(plan)
    out['bundles'] = bundles

    def need(keys):
        ex = implicit_deps(g, keys, B)
        return _to_tops({bidx[d] for x in keys for d in g.nodes[x].deps | ex.get(x, set()) | {x} if d in bidx},
                        cnames, top_of)
    pieces = {}
    for n, pc in plan['pieces'].items():
        keep = set(pc['keep'])
        pieces[n] = dict(pc, bundles=[cnames[i] for i in sorted(_reduce(bimp, need(keep - B)))])
    stubs = {}
    for n in plan['stubs']:
        sb = _to_tops({bidx[d] for d in g.nodes[n].sig if d in bidx}, cnames, top_of)
        stubs[n] = {'bundles': [cnames[i] for i in sorted(_reduce(bimp, sb))]}
    out['pieces'], out['stubs'] = pieces, stubs
    return out


def _parts_form_chain(g, parts, extra):
    """Does the last of `parts` (in dependency order) reach every other part through what its
    declarations use?"""
    if len(parts) < 2:
        return False
    where = {k: i for i, p in enumerate(parts) for k in p}
    imp = [{where[d] for k in p for d in g.nodes[k].deps | extra.get(k, set()) if d in where and where[d] != i}
           for i, p in enumerate(parts)]
    seen, todo = set(), [len(parts) - 1]
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo += imp[i]
    return len(seen) == len(parts)


def _to_tops(ks, cnames, top_of, own=None):
    """Chunk indices `ks` with each lower part of a chain split replaced by its group's top part (which
    has the old name), unless the importer `own` is itself a part of that group."""
    if not top_of:
        return ks
    idx = {n: i for i, n in enumerate(cnames)}
    own_top = top_of.get(own, own)
    return {idx[top_of[cnames[i]]] if cnames[i] in top_of and top_of[cnames[i]] != own_top else i for i in ks}


class _Avail:
    """What a piece can use without keeping it, for extra_roots: `k in` it, no set made (q904: 500,000 names a piece)."""

    def __init__(self, B, bidx, in_bundles, *more):
        self.B, self.bidx, self.in_bundles, self.more = B, bidx, in_bundles, more

    def __contains__(self, k):
        return (k in self.B and self.bidx.get(k) in self.in_bundles) or any(k in m for m in self.more)


def _bundle_closure(bimp, ks):
    out, todo = set(), list(ks)
    while todo:
        k = todo.pop()
        if k in out:
            continue
        out.add(k)
        todo += bimp[k]
    return out


def restore_cut_bundle_imports(plan, real, need=None):
    """`plan` with each bundle's imports as its real text has them (`real`: {bundle: [bundle, ...]}),
    and each stub and piece importing, beside its own bundles, every bundle the plan's import graph
    made it reach that the real one no longer does. A bundle published with a definitions import cut
    (an unused one, by the old --drop-false-edges) otherwise leaves the files that reached a bundle
    through it unable to see it (oaiq-010: "Unknown identifier `holderShift`" on three statements).
    `need(kind, node)` ('stubs' or 'pieces'), when given, is the set of bundles the file uses: only
    those are added, so a published file that never used the lost bundle keeps its frozen text.
    Returns `plan` itself when nothing was cut."""
    names = [b['name'] for b in plan['bundles']]
    pos = {n: i for i, n in enumerate(names)}
    pimp = [[pos[x] for x in b['imports'] if x in pos] for b in plan['bundles']]
    rimp = [[pos[x] for x in real.get(b['name'], b['imports']) if x in pos] for b in plan['bundles']]
    if all(set(pimp[i]) <= set(rimp[i]) for i in range(len(names))):
        return plan

    def fix(kind, n, e):
        ks = [pos[x] for x in e['bundles'] if x in pos]
        want = _bundle_closure(pimp, ks)
        add = want - _bundle_closure(rimp, ks)
        if add and need is not None:
            add &= {pos[x] for x in need(kind, n) if x in pos}
        if not add:
            return e
        return dict(e, bundles=[names[i] for i in sorted(_reduce(rimp, set(ks) | add))])
    out = dict(plan, bundles=[dict(b, imports=[names[i] for i in rimp[j]]) for j, b in enumerate(plan['bundles'])])
    for k in ('stubs', 'pieces'):
        if k in plan:
            out[k] = {n: fix(k, n, e) for n, e in plan[k].items()}
    return out


def fold_statements(plan, nodes):
    """A copy of `plan` in which each of `nodes` is no longer a statement: its piece's declarations,
    statement imports and bundles go into every piece that imported it (transitively, when a folded
    statement imports another), and it leaves `nodes`, `pieces` and `stubs`; `plan['folded']` lists
    every folded node. The importers' statements stay as they are, so a published carve can drop a
    statement nothing can prove and re-prove its importers with self-contained pieces.

    oaiq-039 (2026-10-28): 13 universe-polymorphic statements got WA "failed to synthesize CoeT ...
    (deterministic) timeout at `typeclass`" for every proof. The verifier falls back to a `CoeT`
    search when it compares a polymorphic statement with `solution`, and that search timed out on
    their types (p2mlib.localcheck reproduces it). Refuses a target, an external statement, a node
    that is not a statement of the plan, and one a bundle imports."""
    import copy
    plan = copy.deepcopy(plan)
    fold = set(nodes)
    for n in sorted(fold):
        if n not in plan['pieces']:
            raise CarveError('%s is not a statement of this plan' % n)
        if n in plan.get('targets', ()) or n in plan.get('external', ()):
            raise CarveError('%s is a target: it cannot be folded into another piece' % n)
        users = [b['name'] for b in plan['bundles'] if n in b.get('statements', ())]
        if users:
            raise CarveError('%s is imported by bundle(s) %s: it cannot be folded' % (n, ', '.join(users)))
    pos, bimp, _ = _plan_index(plan)
    names = [b['name'] for b in plan['bundles']]
    changed = True
    while changed:
        changed = False
        for p in plan['pieces'].values():
            for c in sorted(set(p['imports']) & fold):
                q = plan['pieces'][c]
                p['keep'] = sorted(set(p['keep']) | set(q['keep']))
                p['imports'] = sorted((set(p['imports']) - {c}) | set(q['imports']))
                bks = _reduce(bimp, {pos[b] for b in p['bundles'] + q['bundles']})
                p['bundles'] = [names[i] for i in sorted(bks)]
                p['cost'] = round(p.get('cost', 0) + q.get('cost', 0), 2)
                if 'size' in p or 'size' in q:
                    p['size'] = p.get('size', 0) + q.get('size', 0)
                changed = True
    for n in fold:
        del plan['pieces'][n]
        plan['stubs'].pop(n, None)
    plan['nodes'] = [n for n in plan['nodes'] if n not in fold]
    plan['over'] = [n for n in plan.get('over', []) if n not in fold]
    plan['folded'] = sorted(set(plan.get('folded', [])) | fold)
    return plan


def fold_problems(g, before, after):
    """check_plan's reports on the folded plan `after` that the plan `before` did not already have."""
    old = set(check_plan(g, before))
    return [p for p in check_plan(g, after) if p not in old]


def _plan_index(plan):
    pos = {b['name']: i for i, b in enumerate(plan['bundles'])}
    bimp = [[pos[x] for x in b['imports'] if x in pos] for b in plan['bundles']]
    bidx = {k: i for i, b in enumerate(plan['bundles']) for k in b['nodes']}
    return pos, bimp, bidx


def bundle_cycles(g, plan):
    """The import cycles among the plan's bundles, read from what their members need (not from
    their recorded imports, which `_reduce` empties on a cycle): one entry per cyclic strongly
    connected component, [(bundle, member, needed declaration, needed bundle), …] along a cycle
    through it. A cycle cannot be published in any order (UniversalFInfinity 2026-10-18: a pinned
    bundle missed one dependency, and the check said only "not imported")."""
    names = [b['name'] for b in plan['bundles']]
    where = {k: i for i, b in enumerate(plan['bundles']) for k in b['nodes']}
    pos = {n: i for i, n in enumerate(names)}
    frozen = _frozen_bundles(plan)
    why = {}
    for i, b in enumerate(plan['bundles']):
        if b['name'] in frozen:
            # published: its imports are what it was compiled with, its members' needs are inferred
            for x in b['imports']:
                if x in pos:
                    why.setdefault((i, pos[x]), ('(published imports)', x))
            continue
        for k in b['nodes']:
            for d in sorted(g.nodes[k].deps):
                j = where.get(d)
                if j is not None and j != i and (i, j) not in why:
                    why[(i, j)] = (k, d)
    succ = collections.defaultdict(list)
    for i, j in sorted(why):
        succ[i].append(j)
    # Tarjan's strongly connected components, iteratively
    index, low, on, stack, comps, counter = {}, {}, set(), [], [], [0]
    for root in range(len(names)):
        if root in index:
            continue
        work = [(root, iter(succ[root]))]
        index[root] = low[root] = counter[0]
        counter[0] += 1
        stack.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            w = next(it, None)
            if w is None:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    comp = []
                    while True:
                        x = stack.pop()
                        on.discard(x)
                        comp.append(x)
                        if x == v:
                            break
                    if len(comp) > 1:
                        comps.append(sorted(comp))
            elif w not in index:
                index[w] = low[w] = counter[0]
                counter[0] += 1
                stack.append(w)
                on.add(w)
                work.append((w, iter(succ[w])))
            elif w in on:
                low[v] = min(low[v], index[w])
    out = []
    for comp in comps:
        inside = set(comp)
        # one cycle through the component's first bundle, by breadth-first search back to it
        start = comp[0]
        prev, todo = {start: None}, [start]
        end = None
        while todo and end is None:
            v = todo.pop(0)
            for w in succ[v]:
                if w not in inside:
                    continue
                if w == start:
                    end = v
                    break
                if w not in prev:
                    prev[w] = v
                    todo.append(w)
        path = [end]
        while prev[path[-1]] is not None:
            path.append(prev[path[-1]])
        path.reverse()
        cyc = path + [start]
        out.append([(names[a], why[(a, b)][0], why[(a, b)][1], names[b]) for a, b in zip(cyc, cyc[1:])])
    return out


def _frozen_bundles(plan):
    """The plan's frozen (published, compiled) bundles whose members' needs are not checked: all of
    `plan['frozen']`, unless the frozen carve took declarations from another external bundle than
    this one (`frozen_external_conflicts`): then a need is real, and reported with that."""
    if plan.get('frozen_external_conflicts'):
        return set()
    return set(plan.get('frozen') or ())


def copy_sources(g, k):
    """The theorem nodes that node k copies, if an `attribute [to_additive C] X` line makes it (Graph.copies). The copy's
    proof is the translation of X's proof term, so a file making it needs X itself, not X's stub: from a published
    statement it would copy `sorry`."""
    nd = g.nodes[k]
    if (nd.module, nd.cmd) not in g.copies:
        return set()
    own = {g.owner.get(t) for t in attribute_targets(g.infos[nd.module].commands[nd.cmd])} - {None, k}
    return {x for x in own if g.nodes[x].theorem}


def unowned_uses(g, k):
    """The constants of the project's modules that node k's compiled constants name and no node owns, though Lean records
    where the text declares them: k has no edge to what makes them, so a file with k lacks them (q685 2026-12-29: the copies
    of `attribute [to_additive C] X`). Those without a position (`x.eq_1`, `x.congr_simp`) Lean makes again in each file."""
    out = set()
    for n in g.nodes[k].names:
        x = g.consts.get(n) or {}
        for d in list(x.get('t') or ()) + list(x.get('v') or ()):
            if d not in g.owner and d in g.consts and g.consts[d].get('r') and g.consts[d]['m'] in g.infos:
                out.add(d)
    return sorted(out)


def check_plan(g, plan):
    """What would not compile: every dependency of a bundle member in its bundle or one it
    imports; of a piece, in the piece, an imported statement or its bundles; of a statement, in
    its bundles. A missing definition is Erdős 3 B006 ("Unknown identifier `A.space`"). The plan's
    `external_defs` (someone else's published bundle) are available to every file. A frozen bundle
    (`plan['frozen']`, published and compiled) is not checked: what its members seem to need beyond
    its published imports is inferred by newer graph rules, not real (oaiq-120). Returns a list
    of problems (empty: the plan is consistent)."""
    pos, bimp, bidx = _plan_index(plan)
    frozen = _frozen_bundles(plan)
    ext = set(plan.get('external_defs') or {})
    probs = []
    # a bundle or a proof piece may not rest on `sorry` (Erdős 3 B022: a port's stubbed proof in a
    # bundle; "declaration uses `sorry`"); only a statement stub's own proof is `sorry`
    for b in plan['bundles']:
        for k in b['nodes']:
            if g.nodes[k].sorry:
                probs.append('bundle %s: %s uses sorry' % (b['name'], k))
    for n, p in plan['pieces'].items():
        for k in p['keep']:
            if g.nodes[k].sorry:
                probs.append('piece %s: %s uses sorry' % (n, k))
    files = [('bundle ' + b['name'], b['nodes']) for b in plan['bundles'] if b['name'] not in frozen] + \
        [('piece ' + n, p['keep']) for n, p in plan['pieces'].items()]
    for f, keys in files:
        for k in keys:
            for x in sorted(copy_sources(g, k) & set(plan['nodes'])):
                probs.append('%s: %s is a copy of the published statement %s, and would copy the `sorry` of its stub: '
                             'keep %s in a bundle (not a target, not in `forced`)' % (f, k, x, x))
            for d in unowned_uses(g, k):
                probs.append('%s: %s uses %s, which no declaration of the graph owns (%s line %d): nothing brings it into the file'
                             % (f, k, d, g.consts[d]['m'], g.consts[d]['r'][0]))
    for n, b in piece_cycles(plan):
        probs.append('publish cycle: piece %s imports bundle %s, which waits for statement %s to be '
                     'Proved (resolve_piece_cycles makes the piece self-contained)' % (n, b, n))
    for cyc in bundle_cycles(g, plan):
        probs.append('bundle import cycle %s: %s' % (
            ' -> '.join([c[0] for c in cyc] + [cyc[0][0]]),
            '; '.join('%s in %s needs %s from %s' % (k, a, d, b) for a, k, d, b in cyc)))
    for i, b in enumerate(plan['bundles']):
        late = [x for x in b['imports'] if pos.get(x, len(pos)) >= i]
        if late:
            msg = 'bundle %s imports a later or unknown bundle (%s)' % (b['name'], ', '.join(late))
            cf = plan.get('frozen_external_conflicts')
            if cf:
                msg += ('; the frozen bundles were carved against %s, this carve takes the same '
                        'declarations from %s: if those bundles declare the same names no file can '
                        'import both, so carve fresh (no frozen) with a statement_suffix' % (
                            ', '.join(sorted(cf)), ', '.join(sorted({x for v in cf.values() for x in v}))))
            probs.append(msg)
        cl = _bundle_closure(bimp, [i])
        sts = set(b.get('statements', ()))
        for st in sts:
            cl |= _bundle_closure(bimp, [pos[x] for x in plan['stubs'].get(st, {}).get('bundles', ())])
        if b['name'] in frozen:
            continue
        for k in b['nodes']:
            for d in sorted(g.nodes[k].deps - ext - sts):
                if d not in bidx:
                    probs.append('bundle %s: %s needs %s, which is in no bundle' % (b['name'], k, d))
                elif bidx[d] not in cl:
                    probs.append('bundle %s: %s needs %s from bundle %s, not imported' % (
                        b['name'], k, d, plan['bundles'][bidx[d]]['name']))
    nodes = set(plan['nodes'])
    for n, p in plan['pieces'].items():
        cl = _bundle_closure(bimp, [pos[x] for x in p['bundles']])
        for i in p['imports']:
            cl |= _bundle_closure(bimp, [pos[x] for x in plan['stubs'][i]['bundles']])
        have = set(p['keep']) | set(p['imports']) | ext
        for k in p['keep']:
            for d in sorted(g.nodes[k].deps):
                if d in have or (d in bidx and bidx[d] in cl):
                    continue
                probs.append('piece %s: %s needs %s, neither kept, imported nor in its bundles' % (
                    n, k, d))
        if not set(p['imports']) <= nodes:
            probs.append('piece %s imports a non-node' % n)
    for n, s in plan['stubs'].items():
        cl = _bundle_closure(bimp, [pos[x] for x in s['bundles']])
        for d in sorted(g.nodes[n].sig - ext):
            if not (d in bidx and bidx[d] in cl):
                probs.append('statement %s needs %s, not in its bundles' % (n, d))
    return probs


def _could_match(g, k, i):
    """Could instance i answer an instance problem of declaration k? Its type mentions a project
    declaration k uses, or only library types (a coarse test: types are compared by the project
    declarations they mention), or instance search solved, in k, a problem of i's class whose
    argument heads include i's (LeanInfo `inst_keys`, `declares`): CoulombAtom oaiq-071, the
    instance `MeasurableSpace SpatialRotation` (an abbrev of a subtype, heads `Subtype`) and
    radialAverage_integrable, which mentions no project declaration of its type but solved
    `MeasurableSpace (Subtype …)` problems (SpatialRotation sits inside radialAverage's
    definition); not hidden, the proof found it instead of `Subtype.instMeasurableSpace`."""
    td = g.nodes[i].tdeps - {i}
    if not td or td & (g.nodes[k].deps | g.nodes[k].sig):
        return True
    ci = g.instance_class(i)
    asked = g.inst_problems(k) if ci else None
    if not asked:
        return False
    # a head that is a project abbreviation may show unfolded in the problem (`Subtype`), as it does
    # to instance search: it matches anything. Then so does the instance, for every problem of its
    # class: its other heads may sit at an outParam the problem still had as a metavariable, which
    # records no head (q249: `Membership (E × F × (E →L[ℝ] F)) (RelLoc E F)`, RelLoc an abbrev of
    # `Set`, answered `x ∈ univ` and `t ∈ Set.Icc 0 1`, recorded `Membership {Set}`, with no `Prod`;
    # unhidden there, the problem stuck or the numerals defaulted to ℕ)
    if any(_reducible_decl(g, h) for h in ci[1] or ()):
        return any(cls == ci[0] for cls, _ in asked)
    hs = set(ci[1] or ())
    return any(cls == ci[0] and hs <= heads for cls, heads in asked)


def _reducible_decl(g, n):
    """Is n a project `abbrev` or `@[reducible]` declaration (instance search sees through it)?"""
    k = g.owner.get(n)
    if k is None or k not in g.nodes:
        return False
    nd = g.nodes[k]
    c = g.infos[nd.module].commands[nd.cmd]
    return c.decl_kind == 'abbrev' or any(a.split()[-1] == 'reducible' for a in c.attrs or ())


# classes an instance of the key also answers problems of, through a parent projection
# (`BorelSpace.opensMeasurable`: an `OpensMeasurableSpace X` problem is solved by a `BorelSpace X` instance)
_PARENT_CLASSES = {'BorelSpace': ('OpensMeasurableSpace',)}


def _could_answer(inst_cmd, c):
    """Did instance search solve, in command c, a problem that the instance declared by inst_cmd
    could answer: the same class, with the instance's head constants among the problem's? An
    instance can win a subproblem and then be replaced by a defeq one in the final term, leaving no
    constant and no `insts` entry (Kirchberg–Rørdam `local instance : SMul ℂ Defect`, used while
    elaborating `Defect →ₗ[ℂ] A`; carved away, instance search timed out). The class problems are
    LeanInfo's `inst_keys`."""
    asked = [x.split() for x in c.inst_keys or ()]
    for d in inst_cmd.declares or ():
        if not d[1]:
            continue
        heads = set(d[2] or ())                      # none: a fully generic `(β : Type) : DecidableEq β`
        classes = (d[1],) + _PARENT_CLASSES.get(d[1], ())
        if any(p[0] in classes and heads <= set(p[1:]) for p in asked):
            return True
        # a decidability instance can sit in an argument unification assigned (`rw [lemma]`, a `Finset`
        # lemma's `[DecidableEq α]`), so nothing records a `Decidable*` problem; it counts when its
        # type's head constants occur among the command's problems of any class (DilutedSpin
        # `DecidableEq (Edge S)`, whose command asks only `Fintype Edge`)
        if d[1].startswith('Decidable') and heads and any(heads <= set(p[1:]) for p in asked):
            return True
        if d[1].startswith('Decidable') and asked:
            # generic `(β : Type) : DecidableEq β`: in force for every problem of its section. With head
            # constants too: the record may show the type unfolded (`DecidableEq (Block w)` with
            # `abbrev Block := Fin w × Bool` against a `Fintype Prod …` problem, SharpRamsey oaiq-045),
            # and a decidability instance was in force in its section anyway, so keeping it is safe
            return True
    return False


def _global_simp(g, k):
    """Is node k a declaration carrying a global `@[simp]` (not `local`/`scoped`) attribute of its own?"""
    nd = g.nodes[k]
    if k in g.scoped:
        return False
    c = g.infos[nd.module].commands[nd.cmd]
    return any(re.match(r'simp(?![\w\-])', a.strip()) for a in c.attrs or ())


def _global_instance(g, k):
    """Is node k an instance every importer of its file sees (not `local`/`scoped`)?"""
    nd = g.nodes[k]
    if not nd.instance:
        return False
    info = g.infos[nd.module]
    c = info.commands[nd.cmd]
    head = info.text_bytes[c.start.byte:c.end.byte][:400].decode('utf-8', 'ignore')
    return not re.match(r'\s*' + IN_PREFIX.decode() + r'(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?' + MODIFIERS.decode() +
                        r'(?:local|scoped)\b', head, re.S)


def shared_ends(info, drop):
    """{index of a dropped `end`: its replacement} for each one that also closes a namespace or
    section that stays (`end A.B.C` after `namespace A` … `namespace B.C`, the inner block gone)."""
    out = {}
    for c in info.commands:
        if c.short_kind != 'end' or c.index not in drop:
            continue
        words = leanedit.text(info, c.index).split()
        parts = len(words[1].split('.')) if len(words) > 1 else 1
        kept = []
        for o, _ in reversed(c.context):          # innermost first
            if o is None or parts <= 0:
                break
            closing = leanedit.closer(info, o)
            parts -= len(closing.split()[1].split('.')) if ' ' in closing else 1
            if o not in drop:
                kept.append(closing)
        if kept:
            out[c.index] = '\n'.join(kept)
    return out


def _attribute_command(attr, names, width=1000):
    """`attribute [attr] names…` as one command, broken between names so that no line passes about
    `width` characters: a large carve hides hundreds of names per section, and a line over 65,000
    characters times out prove2.me's token scanner (q876: 69k)."""
    lines, cur = [], 'attribute [%s]' % attr
    for n in names:
        if len(cur) + 1 + len(n) > width and cur != 'attribute [%s]' % attr:
            lines.append(cur)
            cur = ' '
        cur += ' ' + n
    lines.append(cur)
    return '\n'.join(lines) + '\n'


SHARE_HIDING_OVER = 600_000   # characters: a carved file under this keeps one hiding list per module section
WIDE_HIDING_OVER = 900_000    # characters: over this with shared lists, a name is hidden around every neighbor that may hide it


def join_sections(parts, share=None, may=None):
    """The module sections of a carved file as one text. `parts` = [(head, instances, simps, rest)]: `head` opens the
    section, `instances` and `simps` are what it hides (`attribute [-instance]`, `[-simp]`), `rest` runs to its `end`.

    With `share` (default: only when the text is over SHARE_HIDING_OVER, so other files stay as they were), what neighboring
    sections all hide is hidden once, in a `section … end` around them, instead of in each: hiding lasts until the `end`,
    so every declaration elaborates with exactly the same names hidden. Greedy: the two neighbors sharing the most
    characters are joined first. (q888 2026-12-23: three quarters of a 1.24 MB bundle were such lists, and planning smaller files
    made them worse, since smaller files import more and hide more.)

    `may()` gives for each section every name ('i' or 's', name) it may hide without a change: declared before it, by a
    module its own module does not see, so that hiding it is what the port had, needed or not. Two neighbors then share
    a name one of them hides if both may (q902 2026-12-27: 464 files over 1 MiB; a section with no use for a name broke
    every list around it, and 200 KB of names took 1.2 MB). By itself only when the shared text is still over
    WIDE_HIDING_OVER, so that files that fit keep their text."""
    def text(head, inst, simp, rest):
        return head + (_attribute_command('-instance', inst) if inst else '') + \
            (_attribute_command('-simp', simp) if simp else '') + rest
    if share is None and may is not None:
        narrow = join_sections(parts)
        return join_sections(parts, True, may) if len(narrow) > WIDE_HIDING_OVER else narrow
    flat = ''.join(text(*p) for p in parts)
    if share is None:
        share = len(flat) > SHARE_HIDING_OVER
    if not share or len(parts) < 2:
        return flat
    weight = lambda names: sum(len(n) + 1 for _, n in names)  # noqa: E731
    # a tree: (names hidden throughout, children) or (names, part index)
    nodes = [(frozenset([('i', n) for n in i] + [('s', n) for n in s]), at) for at, (_, i, s, _) in enumerate(parts)]
    free = [nd[0] | frozenset(m) for nd, m in zip(nodes, may())] if may is not None else [nd[0] for nd in nodes]
    gains = [weight(a[0] & b[0]) for a, b in zip(nodes, nodes[1:])]
    while gains:
        at = max(range(len(gains)), key=lambda j: (gains[j], -j))
        if gains[at] < 60:            # `section`, `end` and the attribute commands cost about this much
            break
        both = free[at] & free[at + 1]
        nodes[at:at + 2] = [((nodes[at][0] | nodes[at + 1][0]) & both, (nodes[at], nodes[at + 1]))]
        free[at:at + 2] = [both]
        del gains[at]
        for j in (at - 1, at):
            if 0 <= j < len(gains):
                gains[j] = weight(nodes[j][0] & nodes[j + 1][0])
    out, todo = [], [(n, frozenset()) for n in reversed(nodes)]
    while todo:
        nd, hidden = todo.pop()
        if isinstance(nd, str):              # the `end` of a shared section
            out.append(nd)
            continue
        names, sub = nd
        if isinstance(sub, int):
            head, inst, simp, rest = parts[sub]
            out.append(text(head, [n for n in inst if ('i', n) not in hidden], [n for n in simp if ('s', n) not in hidden], rest))
            continue
        new = names - hidden
        if new:
            out.append(text('section\n', sorted(n for k, n in new if k == 'i'), sorted(n for k, n in new if k == 's'), ''))
            todo.append(('end\n', None))
        todo += [(sub[1], hidden | names), (sub[0], hidden | names)]
    return ''.join(out)


def instance_leaks(g, plan):
    """[(item, declaration, instance)]: a file of the plan (`bundle:B`, `statement:N`, `piece:N`)
    makes a global instance visible to a declaration it carves that the declaration's own module
    could not see there: declared later in its own module and imported through a bundle (one from a
    module it does not import is hidden again by `attribute [-instance]`, Carver._unseen_instances), and the
    instance's type mentions something the declaration uses (or only library types). Type class
    search may then take another path: RationalHitting (2026-10-24), the instance witnessCharZero
    of Generator.lean reached the carved list_hits (Certificates.lean) through a bundle, and
    `algebraMap ℚ` elaborated through it, so a `rwa [RingHom.ext_rat …]` no longer matched.
    Reported: an instance whose type mentions something the declaration uses (or only library
    types), and, where the port recorded the problems instance search solved there (LeanInfo
    `inst_keys`), only one of a class it solved some problem of. Not exact, and cannot be: the new
    instance can open a path whose subgoal failed in the original, which leaves no trace (in
    list_hits' `algebraMap ℚ WitnessField` the path through DivisionRing.toRatAlgebra needs a
    `CharZero WitnessField`, which only the carved file has; the original solved only `CharZero ℂ`
    problems). A warning: whether type class search takes the new path there is not known."""
    pos, bimp, _ = _plan_index(plan)
    ext = set(plan.get('external_defs') or {})

    def bundles_have(names):
        cl = _bundle_closure(bimp, [pos[x] for x in names if x in pos])
        return {k for i in cl for k in plan['bundles'][i]['nodes']}
    inst = {k for k in g.nodes if k not in ext and _global_instance(g, k)}

    def saw(k, i):
        # an instance of a module k's module does not import is hidden again in every carved file
        # (Carver._unseen_instances); only a later one of k's own module can leak
        a, b = g.nodes[k], g.nodes[i]
        return b.cmd < a.cmd if a.module == b.module else True

    def check(item, keep, visible):
        out = []
        cand = collections.defaultdict(list)           # by module: `saw` holds for every other module's
        for i in sorted(visible & inst):
            cand[g.nodes[i].module].append(i)
        for k in sorted(keep):
            if k not in g.nodes:
                continue
            asked = g.inst_problems(k)
            for i in cand.get(g.nodes[k].module, ()):
                if i == k or saw(k, i):
                    continue
                ci = g.instance_class(i)
                if asked is not None and ci and ci[0] not in {cls for cls, _ in asked}:
                    continue
                if _could_match(g, k, i):
                    out.append((item, k, i))
        return out
    leaks = []
    for b in plan['bundles']:
        vis = bundles_have(b['imports']) | set(b['nodes'])
        for st in b.get('statements', ()):
            vis |= bundles_have(plan['stubs'][st]['bundles'])
        leaks += check('bundle:' + b['name'], b['nodes'], vis)
    for n, s in plan['stubs'].items():
        if n not in plan.get('external', ()):
            leaks += check('statement:' + n, [n], bundles_have(s['bundles']))
    for n, p in plan['pieces'].items():
        vis = bundles_have(p['bundles']) | set(p['keep'])
        for i in p['imports']:
            vis |= bundles_have(plan['stubs'][i]['bundles'])
        leaks += check('piece:' + n, p['keep'], vis)
    return leaks


def leak_summary(leaks):
    """instance_leaks as one line per instance: `instance: n declarations in k files (files…)`."""
    by = collections.defaultdict(lambda: (set(), set()))
    for item, k, i in leaks:
        by[i][0].add(item)
        by[i][1].add(k)
    out = []
    for i, (items, ks) in sorted(by.items(), key=lambda x: (-len(x[1][1]), x[0])):
        its = sorted(items)
        out.append('%s: %d declaration%s in %d file%s (%s%s)' % (
            i, len(ks), '' if len(ks) == 1 else 's', len(its), '' if len(its) == 1 else 's',
            ', '.join(its[:3]), ', …' if len(its) > 3 else ''))
    return out


def bundle_needs(deps, live=()):
    """Every item a bundle not yet live needs, transitively, the bundles among them: what to measure and send first
    (dbenbenn 2026-11-09: "any proof that's blocking a bundle should get prioritized ... a bundle problem can have a
    large impact"). `deps` is publish_order's {item: [items it waits for]}; live items and what only they need drop out."""
    live = set(live)
    need, todo = set(), [x for x in deps if x.startswith('bundle:') and x not in live]
    while todo:
        x = todo.pop()
        if x in need or x in live:
            continue
        need.add(x)
        todo += deps.get(x, ())
    return need


def publish_order(plan, external=()):
    """The import DAG as waves: every item of a wave can publish concurrently once the earlier
    waves are published. Items: `bundle:NAME` (after the bundles it imports and the pieces of the
    statements it imports: a bundle may import only a Proved theorem), `statement:NODE` (after
    its bundles; none for `external` nodes, published by someone else), `piece:NODE` (after its
    own statement, the statements it imports and its bundles)."""
    deps = publish_deps(plan, external)
    level, busy = {}, set()

    def lv(x):
        if x not in level:
            if x in busy:
                raise CarveError('publish order: %s depends on itself (an import cycle through %s)'
                                 % (x, ', '.join(sorted(busy))))
            busy.add(x)
            level[x] = 1 + max([lv(y) for y in deps[x]], default=-1)
            busy.discard(x)
        return level[x]
    for x in deps:
        lv(x)
    waves = [sorted(x for x in deps if level[x] == i) for i in range(max(level.values(), default=-1) + 1)]
    return {'deps': deps, 'waves': waves}


def publish_deps(plan, external=()):
    """publish_order's dependency graph: {item: [items it waits for]}."""
    deps = {}

    def proved_after(names):
        # a statement is Proved once its piece and, transitively, the pieces of the statements
        # that piece imports are accepted (an accepted reduction leaves it Open: Eilenberg–Ganea
        # OAIEGC001, 2026-10-25)
        out, todo = [], list(names)
        while todo:
            x = todo.pop()
            if x in out or x not in plan['pieces']:
                continue
            out.append(x)
            todo.extend(plan['pieces'][x].get('imports', ()))
        return sorted(out)
    for b in plan['bundles']:
        # a bundle may import a statement only once it is Proved
        deps['bundle:' + b['name']] = ['bundle:' + x for x in b['imports']] + \
            ['piece:' + x for x in proved_after(b.get('statements', ()))]
    for n, s in plan['stubs'].items():
        if n not in external:
            deps['statement:' + n] = ['bundle:' + x for x in s['bundles']]
    for n, p in plan['pieces'].items():
        d = ['bundle:' + x for x in p['bundles']] + \
            ['statement:' + x for x in p['imports'] if x not in external]
        if n not in external:
            d.append('statement:' + n)
        deps['piece:' + n] = d
    return deps


# ================================================================ carving

def _apply(text_bytes, base, edits):
    """text_bytes[base:...] with byte edits [(start, end, new)] (absolute offsets) applied."""
    out, cur = [], base
    for a, b, new in sorted(edits):
        if a < cur:
            continue                           # inside an earlier (larger) edit
        out += [text_bytes[cur:a], new.encode('utf-8')]
        cur = b
    return out, cur


def _no_attribute_targets(txt):
    """Is the `attribute [...]` command txt left without targets? The list may nest brackets (q141:
    `attribute [aesop safe apply (rule_sets := [Foo])] X`, its targets all registered already)."""
    m = re.match(r'\s*(?:local\s+|scoped\s+)?attribute\s*(?=\[)', txt)
    if not m:
        return False
    t = txt.encode('utf-8')
    a = len(txt[:m.end()].encode('utf-8'))
    return not t[_attribute_list_end(t, a, len(t)):].strip()


_LIB_SIMP_ENTRY = re.compile(r'simp(?![\w\-])')


def library_simp_commands(g):
    """{module: [(entries, [full names])]}: the global `attribute [simp …]` commands (every entry a
    simp one: `simp`, `simp ←`, `simp↓ low`, …) of each project module, with the library constants
    (not this carve's declarations)
    they name, as Lean resolved them in the port. Such a command changes the simp set of every
    module importing its module, and names no carved declaration, so nothing carried it: a carved
    file whose sections come from modules that import it, but holding no section of its own module,
    lost it (GRHLean bottom-up, 2026-11-27: `attribute [simp] Real.log_mul log_div log_rpow log_sqrt
    norm_le_one ne pos …` of Lib/Analytic/PolyaVinogradov; simp, grind and bound failed in seven
    proofs of four carves, mended by hand with explicit lists before this). Targets this carve
    declares are left out: the existing attribute handling covers them. `-simp` is not collected: an
    erasure lasts only to the end of its scope, so it never reached an importing module."""
    ours = set(g.consts)
    for nd in g.nodes.values():
        ours.update(nd.names)
    out = {}
    for m, info in g.infos.items():
        for c in info.commands:
            if c.short_kind != 'attribute':
                continue
            txt = leanedit.text(info, c.index)
            if _is_local(txt):
                continue
            ents = [e for e in attribute_entries(txt) or () if _LIB_SIMP_ENTRY.match(e)]
            if not ents or len(ents) != len(attribute_entries(txt) or ()):
                continue
            lend = _attribute_list_end(info.text_bytes, c.start.byte, c.end.byte)
            spans = [(i['start'], i['end']) for i in c.idents or [] if i['role'] == 'ref' and i['start'] >= lend]
            names = []
            for a, b in spans:
                got = [r[2] for r in c.resolved or [] if a <= r[0] < b and r[2]]
                if len(got) != 1:
                    names = None            # unresolved or ambiguous: leave the command alone
                    break
                if got[0] not in ours and got[0] not in names:
                    names.append(got[0])
            if names:
                out.setdefault(m, []).append((ents, names))
    return out


def _attribute_list_end(t, a, b):
    """Byte offset just past the `]` closing the attribute list of the command in t[a:b] (b if none)."""
    i = t.find(b'[', a, b)
    if i < 0:
        return b
    depth = 0
    for j in range(i, b):
        ch = t[j:j + 1]
        if ch in b'([{':
            depth += 1
        elif ch in b')]}':
            depth -= 1
            if depth == 0:
                return j + 1
    return b


_BY_TACTIC = re.compile(rb'\bby( +)(?=[^ \n])'
                        # or a record's first field, the record going on below: Lean reads the later fields by its column
                        rb'|\{( *)(?=[^\s{}|:]+ *:=[^\n{}]*(?:\{[^\n{}]*\}[^\n{}]*)*(?:\n|$))')


def _column_edits(t, end, edits):
    """The line breaks that keep each tactic block opened by `by` behind an edit on the same line at its column, when
    a later line of the command (up to byte `end`) is indented at least as far, so may belong to it: Lean reads a
    block by its first tactic's column (q895: naming `instance (n) : F n := by (` moved the `(` 16 columns to the
    right of the lines under it). So it reads the fields of a record `{ a := …,` that goes on below (q900:
    OAIQ900ERH271)."""
    lines, out = {}, []
    for a, b, new in sorted(edits):
        ls = t.rfind(b'\n', 0, a) + 1
        if b'\n' in t[a:b] or '\n' in new:
            lines[ls] = None                                 # not one line any more
        elif lines.get(ls, ()) is not None:
            lines.setdefault(ls, []).append((a, b, len(new) - len(t[a:b].decode('utf-8'))))
    for ls, eds in lines.items():
        if not eds or not sum(1 for e in eds if e[2]):
            continue
        le = t.find(b'\n', ls, end)
        if le < 0:
            continue
        reach = None                                         # the largest indent below, read once, if needed
        done = eds[0][0]                                     # edits before this place are made good
        for m in _BY_TACTIC.finditer(t, eds[0][1], le + 1):
            q = m.end()
            if any(a < q and b > m.start() for a, b, _ in eds):
                continue                                     # itself edited
            if not sum(d for a, b, d in eds if done <= a and b <= m.start()):
                continue
            if reach is None:
                reach = max((len(x) - len(x.lstrip(b' ')) for x in t[le + 1:end].split(b'\n') if x.strip()), default=0)
            col = len(t[ls:q].decode('utf-8'))
            if col <= reach:
                out.append((m.start(m.lastindex), q, '\n' + ' ' * col))
                done = q
    return out


def _cmd_text(info, c, edits):
    t = info.text_bytes
    edits = list(edits)
    parts, cur = _apply(t, c.start.byte, edits + _column_edits(t, c.end.byte, edits))
    return (b''.join(parts) + t[cur:c.end.byte]).decode('utf-8')


def _skip_ws(t, b):
    while b < len(t) and t[b:b + 1] in (b' ', b'\t', b'\n'):
        b += 1
    return b


_LOCAL_NOTATION = re.compile(rb'\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?local\b', re.S)
_NOTATION_NAME = re.compile(rb'\(\s*name\s*:=\s*[^()\s]+\s*\)\s*')


def _notation_name_edits(t, c):
    """The edit dropping the `(name := n)` of a `local notation`/`local infix…` command: a named local
    notation is a private declaration, so a piece and the statement it proves, compiled in one file by
    the server-shape check, both declared it (q142 JointDickman: `local notation (name :=
    mellintransform2) "𝓜"`, "private declaration … has already been declared"); an anonymous one gets
    a fresh name each time. Only before the first token literal, the notation's own options."""
    lm = _LOCAL_NOTATION.match(t, c.start.byte, c.end.byte)
    if not lm:
        return []
    q = t.find(b'"', lm.end(), c.end.byte)
    m = _NOTATION_NAME.search(t, lm.end(), q if q >= 0 else c.end.byte)
    return [(m.start(), m.end(), '')] if m else []


def _names_dropped(name, dropped_vars):
    """Does the identifier of an `include`/`omit` rest on a dropped variable: the variable itself, or a dotted name
    on it (`omit [A.BoxCompact]` with `{A : Arena}` gone, q901)?"""
    return name in dropped_vars or name.split('.')[0] in dropped_vars


def _binder_cut_edits(t, a, b, bad):
    """Edits removing the identifiers `bad` from the `include`/`omit` command t[a:b], and whether
    nothing is left of it. An identifier inside a `[…]` instance binder takes the whole binder with
    it: `omit … [Hardcoded D]` with `Hardcoded` gone loses `[Hardcoded D]`, not just the class name
    (q139: the left-over `[D]` failed to parse, and the repair that deleted the line made
    `RawWalk.at_correct` take `[Coding T]` again)."""
    groups, depth, start = [], 0, None
    for i in range(a, b):
        ch = t[i:i + 1]
        if ch == b'[':
            if depth == 0:
                start = i
            depth += 1
        elif ch == b']' and depth:
            depth -= 1
            if depth == 0:
                groups.append((start, i + 1))
    edits = set()
    for idn in bad:
        g = next((x for x in groups if x[0] <= idn['start'] < x[1]), None)
        lo, hi = g if g else (idn['start'], idn['end'])
        edits.add((lo, _skip_ws(t, hi) if _skip_ws(t, hi) < b else hi, ''))
    edits = sorted(edits)
    parts, cur = _apply(t, a, edits)
    rest = (b''.join(parts) + t[cur:b]).decode('utf-8').split()
    return edits, not [w for w in rest if w not in ('omit', 'include', 'in')]


def own_dead_ns(g, x):
    """Is x a namespace under one of the project's own roots (`g.own_namespaces`, config
    `own_namespaces`) that no declaration of the graph creates? Such a namespace existed in the port
    only through declarations the carve does not reach (GRHLean 2026-11-27: `open _root_.GRHLean.Filter`
    kept in bundle GRHLean005, "unknown namespace", GRHLean.Filter made only by an unused alias), so an
    `open` of it is dropped like that of any project namespace the file does not have."""
    roots = getattr(g, 'own_namespaces', None) or ()
    return x not in g.proj_ns and any(x == r or x.startswith(r + '.') for r in roots)


def library_ns(g, x):
    """Is x a namespace the config (`library_namespaces`) says the library also owns, as a scope
    (q848 2026-12-17: `open scoped Matrix.Norms.Operator`, where Mathlib's scope shares its name with a
    project namespace holding one scoped instance: a bundle without that instance had the token
    dropped, and every `‖A‖` on a matrix then failed "Norm (Matrix ..)")? Its `open` is left as written."""
    return x in (getattr(g, 'library_namespaces', None) or ())


def iff_alias_theorem(alias_text, thm_text, name, short, sorry):
    """`alias ⟨a, b⟩ := T` as the theorem `name` (a or b as the command writes it) that a statement or a renamed
    piece needs, its last name part written `short`: T's binders (`thm_text`: T's command up to its value) and one
    direction of its iff. None when T's type is no plain `P ↔ Q` or the command does not give `name`
    (q904 2026-12-27: `alias ⟨Standard.limited, Limited.standard⟩ := standard_iff_limited`)."""
    m = re.search(r'alias\s*⟨\s*([^,⟩\s]+)\s*,\s*([^,⟩\s]+)\s*⟩\s*:=\s*(\S+)', alias_text)
    d = re.search(r"(?<![\w.'])(?:theorem|lemma)\s+[^\s:({\[⦃]+", thm_text)
    if not m or not d or name not in m.group(1, 2):
        return None
    c = _type_colon(thm_text, d.end())
    if c < 0:
        return None
    typ, depth, at = thm_text[c + 1:].strip(), 0, []
    for i, ch in enumerate(typ):
        depth += (ch in '([{⦃⟨') - (ch in ')]}⦄⟩')
        if ch == '↔' and depth == 0:
            at.append(i)
        elif depth == 0 and (ch in '∀∃λ' or typ.startswith('fun ', i)):
            return None
    if len(at) != 1:
        return None
    p, q = typ[:at[0]].strip(), typ[at[0] + 1:].strip()
    first = name == m.group(1)
    if not first:
        p, q = q, p
    side, thm = '.1' if first else '.2', m.group(3)
    new = '.'.join(name.split('.')[:-1] + [short])
    return 'theorem %s%s : (%s) → (%s) := by\n  %s' % (
        new, (' ' + thm_text[d.end():c].strip()).rstrip(), p, q,
        'sorry' if sorry else 'first | exact %s%s | exact (%s ..)%s' % (thm, side, thm, side))


class Carver:
    """Cut declarations out of a development's modules, keeping the context they need.

    `carve(keep, have)`: the text of every module holding a kept node, each module its own
    `section`, in import order, with every declaration command not in `keep` removed by its Lean
    range. `have` is every public name the carved file declares or imports (bundle and
    statement imports): a project name outside it is gone, and the context commands are rewritten
    so that nothing names a gone declaration:
    * a `variable` binder group whose type names a gone declaration, or a binder of a dropped
      group, goes; the others stay (one multi-line command is one command);
    * `include`/`omit` lose dropped binders, and an `omit … in` head of a kept declaration that is
      left empty goes with all its lines;
    * an `attribute` command loses gone targets; a notation naming a gone declaration goes;
    * a namespace or section block left without a kept declaration goes whole, with its
      notations, attributes and `open`s;
    * `open X` where X now names no namespace goes (B007), and so does `export X (…)` (or the
      names it lists that are gone); where it would now also open a
      namespace the original module never saw (one from a module it did not import, emitted
      earlier in the file), it is pinned to what it meant: `open _root_.X`;
    * `example` and `#check`-style commands go; a kept `macro`/`syntax` command is refused.
    Options: `deprivatize` (bundles: drop `private`; `keep_private`: the nodes that keep it all the same,
    `private_theorems_kept`), `sorry` (stubs: these nodes' values become
    `by sorry`, doc comments dropped), `rename` ({env name: new short name}: the `_oai` rename
    and private collisions; declarations and the references Lean resolves to them)."""

    def __init__(self, g):
        self._hidden = {}       # ('i' or 's', name) -> the graph node an `attribute [-instance]`/`[-simp]` list hides
        self.g = g
        self.alive_pos = {}
        self.carried = set()

    def carve(self, keep, have, deprivatize=False, sorry=(), rename=None, external=(),
              carried=(), keep_private=()):
        g = self.g
        # {(module, command index)}: global notations a file this one imports declares already
        self.carried = set(carried)
        self.external = set(external)
        self.pre = set()
        keep = set(keep)
        self.keep = keep
        have = set(have) | g.have_names(keep)
        self.keep_names = g.have_names(keep)
        # names for local instances emitted again in this file: unique to the file, since an
        # anonymous copy gets the same generated name in every file of one root (two stubs each
        # declaring `…instMeasurableSingletonClassFreeRow_theorems`, both imported by a piece)
        # and different in a statement (its `sorry` nodes) from the solution that keeps the same
        # declarations: the verifier compiles the solution and the statement in one file
        # (UniversalFInfinity Milnor.contractible: both declared `…_r461751_1`, "has already been
        # declared")
        import hashlib
        salt = '\nsorry:' + '\n'.join(sorted(sorry)) if sorry else ''
        self.tag = hashlib.sha1(('\n'.join(sorted(keep)) + salt).encode()).hexdigest()[:6]
        self.re_count = collections.Counter()
        # (constant, scope chain): the local instances _reactivate put back in force (activated or emitted
        # again), so a re-emitted one built from them can count on them (q362)
        self.in_force = set()
        rename = dict(rename or {})
        self.rename = rename
        self.sorry, self.deprivatize = set(sorry), deprivatize
        self.keep_private = set(keep_private)
        self._simp_in_file = None
        mods = g.topo({g.nodes[k].module for k in keep})
        kept_cmds = {m: {g.nodes[k].cmd for k in keep if g.nodes[k].module == m} for m in mods}
        # pass 1: what goes, per module (independent of namespaces)
        drops = {m: self._drops(m, kept_cmds[m], have) for m in mods}
        # namespaces the carved file has at each module: those of its imported names, then those
        # of the kept names and namespace commands of the modules emitted so far (an `open` may
        # only rely on a namespace that exists by then: Hecke 7/8 B001, `open
        # HeckeInverseAmplification` emitted before the later module that re-creates it)
        alive = set()
        for p in have - self.keep_names:
            alive.update(namespace_prefixes(p))
        by_mod = collections.defaultdict(set)
        by_pos = collections.defaultdict(dict)           # module -> namespace -> first command making it
        for k in keep:
            for n in g.have_names([k]):
                m0 = g.nodes[k].module
                by_mod[m0].update(namespace_prefixes(n))
                for x in namespace_prefixes(n):
                    by_pos[m0][x] = min(by_pos[m0].get(x, g.nodes[k].cmd), g.nodes[k].cmd)
        out = []
        earlier = set()
        for m in mods:
            info = g.infos[m]
            before = set(alive)
            alive |= by_mod[m]
            pos = dict(by_pos[m])
            for c in info.commands:
                if c.short_kind == 'namespace' and c.index not in drops[m]:
                    full = join(c.namespace, leanedit.text(info, c.index).split()[1])
                    alive.update(ns_prefixes(full + '.x'))
                    for x in ns_prefixes(full + '.x'):
                        pos[x] = min(pos.get(x, c.index), c.index)
            # a namespace first made by a later command of this module is not there yet at an
            # `open` before it (PeriodicGroups BooleanCircuits, 2026-10-26: `open … Device.Formula`
            # kept in a bundle whose `namespace …Formula` command comes after it)
            self.alive_pos = {x: i for x, i in pos.items() if x not in before}
            sec = self._module(m, kept_cmds[m], drops[m], have, set(alive), deprivatize,
                               {g.nodes[k].cmd for k in sorry if g.nodes[k].module == m}, rename)
            # an instance with no name this file can write is skipped: `attribute [-instance] `
            # with nothing after it does not parse (Heisenberg 2026-10-25)
            hide = [h for h in self._unseen_instances(m, have, earlier, rename) if h and h.strip()]
            simps = [h for h in self._unseen_simps(m, have, earlier, rename) if h and h.strip()]
            libs = self._seen_library_simps(m, have)
            head = 'section\n-- module %s\n' % m
            if hide or simps or libs:
                out.append((head, hide, simps, ''.join(libs) + sec[len(head):]))
            else:
                out.append((sec, [], [], ''))
            earlier |= {k for k in keep if g.nodes[k].module == m}
        def may():
            names = {(kind, h) for _, inst, simp, _ in out for kind, hs in (('i', inst), ('s', simp)) for h in hs}
            at, res = {m: i for i, m in enumerate(mods)}, []
            for i, m in enumerate(mods):
                res.append({(kind, h) for kind, h in names for k in (self._hidden[kind, h],)
                            if g.nodes[k].module != m and not g.sees(m, g.nodes[k].module) and
                            (k not in keep or at[g.nodes[k].module] < i)})
            return res
        # reducibility of an external declaration, once at the top: the port's attribute is global
        return ''.join(sorted(self.pre)) + join_sections(out, may=may)

    def _unseen_instances(self, m, have, earlier, rename):
        """The global instances this file shows module m's section that m never saw (declared in a
        module m does not import), by the names this file knows them by: `attribute [-instance]`
        at the top of the section hides them again until its `end`, so type class search there
        takes the paths it took in the port (RationalHitting 2026-10-24: witnessCharZero of
        Generator.lean, visible in the carved list_hits through a bundle, changed how
        `algebraMap ℚ WitnessField` elaborated in Certificates.lean, and a `rwa` no longer matched).
        An instance from a later module of the file is not declared yet; one kept from an earlier
        module, or imported, is. Only instances whose type could match a problem of the section's
        declarations: it mentions a project declaration one of them uses, or only library types
        (`_could_match`; hiding every unseen instance cost PosteriorReplicas 19,889 names)."""
        g = self.g
        if not hasattr(g, '_global_insts'):
            g._global_insts = sorted(k for k in g.nodes if _global_instance(g, k))
        names = getattr(g, 'instance_names', None) or {}
        copies = getattr(g, 'instance_copies', None) or {}
        mine = [k for k in self.keep if g.nodes[k].module == m]
        out = []
        for i in g._global_insts:
            nd = g.nodes[i]
            if nd.module == m or g.sees(m, nd.module):
                continue
            # the same instance declared in another module too, which m sees (`instance : Countable qRat`, q902)
            if any(d == m or g.sees(m, d) for d in copies.get(i, ())):
                continue
            if i in self.keep:
                if i not in earlier:
                    continue
            elif not instance_imported(i, have, rename):
                continue
            if not any(_could_match(g, k, i) for k in mine):      # last: by far the dearest of these tests
                continue
            if i in names:
                full = names[i]
            else:
                full = pubname(i)
                if i in rename:
                    full = full.rsplit('.', 1)[0] + '.' + rename[i] if '.' in full else rename[i]
            out.append('_root_.' + full)
            self._hidden['i', out[-1]] = i
        return out

    def _seen_library_simps(self, m, have):
        """`attribute [local simp] …` lines restoring, at the top of module m's section, the global
        simp attributes on library constants that the modules m imports declared
        (`library_simp_commands`): in the port m elaborated with them, and a carved file has them
        only if it holds the declaring module's own section. `local`, so they end with the section
        and reach neither the file's other sections nor its importers. Not when the file keeps or
        imports a declaration of the declaring module: that module's section, which keeps the global
        command, is then in this file or in a bundle it imports (the prelude's, in every file)."""
        g = self.g
        if not hasattr(g, '_lib_simp_cmds'):
            g._lib_simp_cmds = library_simp_commands(g)
            g._mod_names = collections.defaultdict(set)
            for k, nd in g.nodes.items():
                if nd.module in g._lib_simp_cmds:
                    g._mod_names[nd.module].update(nd.names)
        out, hv = [], have if isinstance(have, (set, frozenset)) else set(have or ())
        for d in sorted(g._lib_simp_cmds):
            if d == m or not g.sees(m, d):
                continue
            if any(g.nodes[k].module == d for k in self.keep) or g._mod_names[d] & hv:
                continue
            for ents, names in g._lib_simp_cmds[d]:
                ents = ['local ' + e for e in ents]
                out.append('attribute [%s] %s\n' % (', '.join(ents), ' '.join('_root_.' + n for n in names)))
        return out

    def _unseen_simps(self, m, have, earlier, rename):
        """The global `@[simp]` lemmas this file shows module m's section that m never saw (declared in
        a module m does not import), by the names this file knows them by: `attribute [-simp]` at the
        top of the section takes them out of the simp set until its `end`, as `_unseen_instances`
        does for instances (oaiq-081 SubexponentialSAT: `status_read` of a later module fired in
        modules that never imported it, `simp` closed goals early or left an opaque `status`, ~40
        post-carve patches). Only when a kept declaration of the section calls the default simp set
        (a stub: in its statement), and only lemmas whose statement mentions a project declaration
        one of them uses, or only library ones. Never a library lemma: only this carve's
        declarations, kept earlier in the file or imported from its bundles."""
        g = self.g
        if not hasattr(g, '_simp_lemmas'):
            g._simp_lemmas = sorted(k for k in g.nodes if _global_simp(g, k))
        info = g.infos[m]
        mine = []
        for k in self.keep:
            nd = g.nodes[k]
            if nd.module != m:
                continue
            c = info.commands[nd.cmd]
            end = c.value_start.byte if k in self.sorry and c.value_start else c.end.byte
            if _default_simp_call(strip(info.text_bytes[c.start.byte:end].decode('utf-8', 'replace'))):
                mine.append(k)
        if not mine:
            return []
        if self._simp_in_file is None:
            # the simp lemmas this file has at all: kept, or imported
            self._simp_in_file = [i for i in g._simp_lemmas
                                  if (i in self.keep and not (g.nodes[i].private and
                                                              (not self.deprivatize or i in self.keep_private)))
                                  or (i not in self.keep and instance_imported(i, have, rename))]
        uses = set().union(*(g.nodes[k].deps | g.nodes[k].sig for k in mine))
        out = []
        for i in self._simp_in_file:
            nd = g.nodes[i]
            if nd.module == m or g.sees(m, nd.module) or (i in self.keep and i not in earlier):
                continue
            td = nd.tdeps - {i}
            if td and not td & uses:
                continue
            full = pubname(i)
            if i in rename:
                full = full.rsplit('.', 1)[0] + '.' + rename[i] if '.' in full else rename[i]
            out.append('_root_.' + full)
            self._hidden['s', out[-1]] = i
        return out

    # ---------------------------------------------------------- what goes
    def _gone(self, tok, c, m, have, opens, bound=(), idn=None):
        """Does identifier tok, read in command c's scope, need a project declaration the carved
        file does not have? With `idn` (its LeanInfo identifier) and the elaborated port's record
        of it, exactly: some project constant Lean resolved inside the token (a field included:
        `S.big` with `S` a variable needs Space.big) is gone. Without a record, the text-based
        reading: every project declaration it may name is gone; no guessing for fields of locals
        then (guessing dropped needed binders: Erdős 3 v2 B107, B167, B248)."""
        g = self.g
        if idn is not None and _included_variable(g.infos[m], idn):
            return False     # q895: `include k scripts short` beside a theorem `scripts`; a dropped variable is `dropped_vars`
        if idn is not None:
            r = g.reading(g.infos[m], c, idn)
            if r is not None:
                # a private name another module's private shares is here only under its own new name (q685 2026-12-30:
                # `variable (cell : (G_p5 …).Site → C)` stayed in a file with other modules' `InheritedHook.G`)
                return any(x is not None and not self._here(x, have) for x in map(g.project_name, r.consts))
            if is_field(g.infos[m], idn):
                # `(compiled).machine.nativeCode` in a notation, which has no record: a field of an expression is never found
                # by its text (q685 2026-12-30: read as some `….machine` not in the file, the notation went, and the next one,
                # written with it, stayed: "Unknown identifier `code₁`")
                return False
        if tok.split('.')[0] in bound:
            return False
        hits = g.resolve_lean(tok, c.namespace, opens, m)
        if hits and idn is not None:
            g.note_fallback(g.infos[m], c, idn)
        return bool(hits) and all(not self._here(h, have) for h in hits)

    def _external_ref(self, idn, c, m):
        """The name of the external (published bundle) declaration the identifier resolves to, or None."""
        r = self.g.reading(self.g.infos[m], c, idn)
        for n in (r.consts if r is not None else ()):
            if pubname(n) in self.external:
                return pubname(n)
        return None

    def gone_refs(self, m, c, have):
        """The identifiers of the notation or attribute command c of module m that need a project
        declaration not in `have`."""
        g, info = self.g, self.g.infos[m]
        opens = g.scope_opens(info, c, m)
        bound = g.scope_vars(info, c) if c.short_kind in NOTATION else ()
        return [i for i in c.idents or [] if i['role'] == 'ref'
                and self._gone(i['name'], c, m, have, opens, bound, idn=i)]

    def _left_out(self, m, c, idents):
        """Note the names a wrapped attribute line lost here (`generate` returns them with the file's name)."""
        if getattr(self.g, 'left_out', None) is not None:
            self.g.left_out |= {(m, c.start.line, i['name']) for i in idents}

    def _note_unreached(self, info, c, m, have, opens, text):
        """Note the names in the written text of c, a kept command that declares nothing or the heads of one that
        does, that need a project declaration this file does not have: Lean will not find them."""
        if getattr(self.g, 'unreached', None) is None:
            return
        spans = [(h['start'], h['end']) for h in c.heads or ()] if _is_decl_command(c) else [(c.start.byte, c.end.byte)]
        code = None
        for i in c.idents or ():
            if i['role'] not in ('ref', 'attr') or not any(a <= i['start'] < b for a, b in spans):
                continue
            r = self.g.reading(info, c, i)
            if r is None or not self._gone(i['name'], c, m, have, opens, idn=i):
                continue
            code = strip(text) if code is None else code
            if re.search(r"(?<![\w.'])" + re.escape(i['name']) + r"(?![\w'])", code):
                self.g.unreached.add((m, c.start.line, i['name']))

    def _wrapped_refs(self, info, c, m, have):
        """(targets, those of them not in the file): the identifiers after the attribute list of a wrapped attribute
        command. The names and the module of an `open private … from M in` head are no targets."""
        a = _wrapped_attribute(info, c)
        end = _attribute_list_end(info.text_bytes, a, c.end.byte)
        opens = self.g.scope_opens(info, c, m)
        refs = [i for i in c.idents or [] if i['role'] == 'ref' and i['start'] >= end]
        return refs, [i for i in refs if self._gone(i['name'], c, m, have, opens, idn=i)]

    def _drops(self, m, kept, have):
        g, info = self.g, self.g.infos[m]
        drop, copies = set(), getattr(g, 'copies', {})
        for c in info.commands:
            if (_is_decl_command(c) or (m, c.index) in copies) and c.index not in kept:
                drop.add(c.index)
            elif c.short_kind in DIAGNOSTIC or c.decl_kind == 'example':
                drop.add(c.index)
            elif (m, c.index) in g._scoped_cmds and c.index not in kept:
                drop.add(c.index)                        # it lives in its own node's file only
        # notations and attributes that name gone declarations
        keep_global = set()
        for c in info.commands:
            if c.index in drop or (m, c.index) in copies:
                continue
            if _wrapped_attribute(info, c) is not None and not generating_entries(c):
                # `set_option … in attribute [local irreducible] X` with X carved elsewhere: "Unknown constant"
                # (q685 first compile, 2026-12-30, 109 of 1,494 files); it goes with its targets, as the bare line does
                refs, gone = self._wrapped_refs(info, c, m, have)
                if refs and len(gone) == len(refs):
                    self._left_out(m, c, gone)
                    drop.add(c.index)
                continue
            if c.short_kind == 'in' and generating_entries(c):
                # `set_option … in attribute [reassoc] x`: applied once, by the file declaring x, as the bare line is; and
                # `… in attribute [to_additive self] x._proof_1` goes with x
                refs, gone = self._wrapped_refs(info, c, m, have) if _wrapped_attribute(info, c) is not None else (
                    [i for i in c.idents or [] if i['role'] == 'ref'], self.gone_refs(m, c, have))
                own = {g.owner[t] for t in attribute_targets(c) if t in g.owner and g.consts[t]['m'] == m}
                if refs and len(gone) == len(refs) or own and not own & set(self.keep):
                    drop.add(c.index)
                continue
            if c.short_kind in NOTATION or c.short_kind == 'attribute':
                refs = [i for i in c.idents or [] if i['role'] == 'ref']
                gone = self.gone_refs(m, c, have)
                if c.short_kind in NOTATION and gone:
                    drop.add(c.index)
                elif (m, c.index) in self.carried and c.index not in kept:
                    drop.add(c.index)            # in force already: a second one makes it ambiguous
                elif c.short_kind == 'attribute' and refs and len(gone) == len(refs):
                    drop.add(c.index)
                elif not _is_local(leanedit.text(info, c.index)) or \
                        _scoped_attribute(strip(leanedit.text(info, c.index))):
                    # (a scoped one names what `open scoped` of its namespace turns on: dropped with its
                    # block, `namespace LaurentSeries attribute [scoped instance low]
                    # HahnSeries.powerSeriesAlgebra end`, every later `open` found Mathlib's instance;
                    # q841, q846, q848, q857)
                    keep_global.add(c.index)
            elif c.short_kind == 'openPrivate':
                # Batteries' `open private x from Solutions.F.M` names a port module, which a carved
                # file cannot ("unknown module", q684 2026-12-03); the file holds x itself
                drop.add(c.index)
            elif c.short_kind in SEAL_COMMANDS:
                # `unseal compactMean` with compactMean carved elsewhere: "Unknown constant" (GRHLean
                # level-2 bundle T010, 2026-11-27); it goes with its targets, like an attribute
                refs = [i for i in c.idents or [] if i['role'] == 'ref']
                opens = g.scope_opens(info, c, m)
                if refs and all(self._gone(i['name'], c, m, have, opens, idn=i) for i in refs):
                    drop.add(c.index)
            elif c.short_kind in ('grindPattern', 'initialize_simps_projections'):
                # (`initialize_simps_projections S` likewise goes with its structure, q876)
                # `grind_pattern thm => …` with thm carved elsewhere: "Unknown constant" (GRHLean
                # level-2b bundle T006, 2026-11-27: twoRho_lt_twoRho); it goes with its theorem
                refs = [i for i in c.idents or [] if i['role'] == 'ref']
                opens = g.scope_opens(info, c, m)
                if refs and self._gone(refs[0]['name'], c, m, have, opens, idn=refs[0]):
                    drop.add(c.index)
            elif c.short_kind == 'export' and self._export_alive(info, c, m, have):
                # an export makes aliases that outlive its block (`namespace PA / export
                # PolynomialAlgorithm (denote) / end PA`): with a name it exports still here, the
                # block stays, though it holds no declaration (oaiq-081: the piece's `PA.denote`)
                keep_global.add(c.index)
        # a local notation nothing kept in its scope uses goes: kept, it would keep the variables
        # it names (Erdős 3 v2 stub: `local notation "hamin" => … B` kept `variable (B :
        # LayerSamplerAxis I n → Type*)`), or name variables already gone (B169 "Unknown
        # identifier `active` at quotation precheck"). Comments do not count as uses; last first, so
        # chains resolve.
        for c in reversed(info.commands):
            if c.index in drop or c.short_kind not in NOTATION:
                continue
            txt = leanedit.text(info, c.index)
            if not re.match(r'\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?local\b', txt, re.S):
                continue
            toks = _needed_tokens(txt)
            if not toks:
                continue
            # a local instance counts even when dropped: the file may re-emit it for a kept
            # declaration in its scope (Erdős 3 v2: `local instance … : NeZero Ncrt` came back,
            # `local notation "Ncrt"` had gone)
            # by Lean's record (the command's syntax contains the notation's kind) or by its text: with all its
            # tokens, since a use writes every one (`"bt(" x ", " u ")"` counted as used wherever a `)` stood, and
            # held `variable (B : … BootedPinStart …)` in a file without BootedPinStart: q685, 2026-12-30)
            kinds = set(c.declares_kinds or ())
            used = any((c2.index not in drop or _local_instance(info, c2)[0]) and
                       _in_scope(info, c.index, c2) and
                       (bool(kinds & set(c2.kinds_used or ())) or
                        _uses_notation(strip(info.slice(*info.command_span(c2.index))), toks))
                       for c2 in info.commands[c.index + 1:])
            if not used:
                drop.add(c.index)
                keep_global.discard(c.index)
        # a `variable` (or `include`/`omit`) with no kept declaration after it in its scope serves
        # nothing, and a `variable` may not
        # even elaborate: its binders can need instances only the left-out declarations brought in
        # (Erdős 3 v2 B038: a trailing `variable [∀ j, IsZLattice …]`, DiscreteTopology missing)
        # So does a local notation: kept for a local instance using it that is never emitted again
        # (nothing kept follows), it would name the variables just dropped (UniversalFInfinity
        # B005: `local notation "hf" => (Fact.out : Function.Injective f)`, "Unknown identifier
        # `f` at quotation precheck")
        # A kept `attribute` line (a copy that `attribute [to_additive (relevant_arg := _) X] X'` makes is a node
        # of its own) names constants only and uses no `variable`: a file with nothing else after them pays for
        # their elaboration and for all the notations in them (q685 postExecutionAt: 156 CPU s without, 174 with)
        decls = [c2 for c2 in info.commands if c2.index in kept and not generating_entries(c2)]
        for c in info.commands:
            if c.index in drop:
                continue
            ctx = c.short_kind in ('variable', 'include', 'omit') or (
                c.short_kind in NOTATION and
                re.match(r'\s*(?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)?local\b', leanedit.text(info, c.index), re.S))
            if ctx and not any(_in_scope(info, c.index, c2) for c2 in decls):
                drop.add(c.index)
                keep_global.discard(c.index)
        # blocks left without a kept declaration (or a global notation/attribute) go whole
        blocks = collections.defaultdict(set)
        for c in info.commands:
            for o, _ in c.context:
                if o is not None:
                    blocks[o].add(c.index)
        for o, members in blocks.items():
            # a namespace block the source left empty (`namespace PeriodPair end PeriodPair`) is
            # there to create the namespace for a later `open`; dropped, that `open` came before the
            # namespace's first kept declaration and lost the token (GRHLean level-2 bundle T003,
            # 2026-11-27: `open _root_.GRHLean.PeriodPair` gone, "Unknown identifier `area`")
            if info.commands[o].short_kind == 'namespace' and \
                    all(info.commands[i].short_kind == 'end' for i in members):
                continue
            members = members | {o}
            if not (members & (kept | keep_global)):
                drop |= members
        return drop

    # ---------------------------------------------------------- one module
    def _here(self, n, have):
        """Does the carved file have declaration n itself? `have` holds public names, and two modules' `private theorem
        tile_room` share one: then only its renamed name tells (q685 2026-12-30: `open _root_.… (tile_room_p1)` in a file
        with `tile_room_p0`, "Unknown constant")."""
        if pubname(n) not in have:
            return False
        k = getattr(self.g, 'owner', {}).get(n, n)
        if k not in (getattr(self, 'rename', None) or {}):
            return True
        ren = self.g.collision_renames()       # the plan's own renames alone: `have` does not know those of one file (`x_oai`)
        return k not in ren or instance_ref(k, {}, ren) in have

    def _captured(self, text, target, ns, opens):
        """Would `text`, written in namespace ns under these opens for the declaration the files call `target`, read another
        declaration this file has, or be ambiguous? By the names the files use. Private declarations are where it happens:
        in the port no module saw another's (q685 2026-12-30: `_zero_value` in Packing.Inherited.Views meant the opened
        CellAddressCircuit's and read Packing.Inherited's, public in the bundle below)."""
        have, final = getattr(self, '_have_now', None) or (), self.g.final_names()
        for p in prefixes(ns)[:-1]:                       # the innermost namespace first, before any `open`
            full = join(p, text)
            if full == target:
                return False
            if full in have and full in final:
                return True
        return any(x != target and x in have and x in final for x in [text] + [join(o, text) for o in opens])

    def _opened_privates(self, info, c, m):
        """{name: declaration} of the `open private … from M` commands in force at command c."""
        out = {}
        for o in info.commands[:c.index]:
            if o.short_kind != 'openPrivate' or not _in_scope(info, o.index, c):
                continue
            head = re.match(r'\s*open\s+private\s+(.*?)\s+from\s+(.*)', leanedit.text(info, o.index), re.S)
            for mod in head.group(2).split() if head else ():
                for n in self.g.module_privates(mod):
                    for a in head.group(1).split():
                        if pubname(n).endswith('.' + a):
                            out[a] = n
        return out

    def _private_aliases(self, text, have):
        """What a dropped `open private a b from M` gave: `open _root_.N (a)` for each name whose
        declaration `N.a` of M the carved file has (deprivatized there), else nothing."""
        head = re.match(r'\s*open\s+private\s+(.*?)\s+from\s+(.*)', text, re.S)
        if not head:
            return ''
        kept = set(getattr(self, 'keep_private', None) or ()) | set(getattr(self.g, 'kept_private', None) or ())
        out = []
        for a in head.group(1).split():
            for mod in head.group(2).split():
                pre = '_private.%s.0.' % mod
                for n in sorted(self.g.consts):
                    full = pubname(n)
                    # a theorem that stays private in its bundle, this one or another, has no public name to open (q685
                    # 2026-12-30: `open _root_.… (passed_counters)`, "Unknown constant"); no other module's text here uses it
                    if n.startswith(pre) and full.endswith('.' + a) and self._here(n, have) and \
                            getattr(self.g, 'owner', {}).get(n, n) not in kept:
                        new = (getattr(self, 'rename', None) or {}).get(n)       # `open private helper'`: now `_helper'`
                        if new and '.' in a:
                            new = a.rsplit('.', 1)[0] + '.' + new
                        out.append('open _root_.%s (%s)' % (full[:-len(a) - 1], new or a))
        return '\n'.join(dict.fromkeys(out))

    def _full_name(self, info, c, i, rename):
        """The full public name (as renamed here) of name i, which an `open private … in` head opened, when no namespace
        around command c gives it: without the head its short name reads as nothing (q685 2026-12-30: `x._proof_1` of
        another namespace, 24 files). None where the short name still does."""
        r = self.g.reading(info, c, i)
        for _, _, n in r.entries if r else ():
            pub = pubname(n)
            if not pub.endswith('.' + i['name']):
                continue
            ns = pub[:-len(i['name']) - 1]
            if (c.namespace + '.').startswith(ns + '.'):
                return None
            base, aux = n, ''                    # `x._proof_1` of a renamed x
            while base not in (rename or {}) and AUX_COMPONENT.fullmatch(base.rpartition('.')[2]):
                base, _, last = base.rpartition('.')
                aux = '.' + last + aux
            if base in (rename or {}):
                return pubname(base).rpartition('.')[0] + '.' + rename[base] + aux
            return pub
        return None

    def _module(self, m, kept, drop, have, alive, deprivatize, sorry, rename):
        self._have_now = have
        g, info = self.g, self.g.infos[m]
        keep_names = self.keep_names
        t = info.text_bytes
        reps = {}
        drop = set(drop)
        dropped_vars = set()
        # binder names kept notations use: their groups stay
        protect = collections.defaultdict(set)
        for c in info.commands:
            if c.index in drop or c.short_kind not in NOTATION:
                continue
            heads = {i['name'].split('.')[0] for i in c.idents or [] if i['role'] == 'ref'}
            for _, cs in c.context:
                for vi in cs:
                    vc = info.commands[vi]
                    if vc.short_kind == 'variable':
                        for grp in vc.binders or []:
                            if set(grp['names']) & heads:
                                protect[vi].update(grp['names'])
        # tokens of the notations this file drops: a `variable` group written with one has lost
        # its meaning (Hecke 7/8 stub ProbeEuler.pow_mul_sqrt: `variable (p : O)` kept after
        # `local notation "O" => ActualEisensteinCubic.O` went with its target)
        dead_tok = {c.index: _needed_tokens(leanedit.text(info, c.index)) for c in info.commands
                    if c.index in drop and c.short_kind in NOTATION and (m, c.index) not in self.carried}
        inst_names = getattr(g, 'instance_names', None) or {}
        reactivated, local_attrs = set(), set()
        heads = {}                 # kept declaration -> its heads as written here
        for c in info.commands:
            if c.short_kind == 'openPrivate' and c.index in drop:
                alias = self._private_aliases(leanedit.text(info, c.index), have)
                if alias:
                    drop.discard(c.index)
                    reps[c.index] = alias
                continue
            if c.index in drop:
                continue
            edits = []
            opens = g.scope_opens(info, c, m)
            k = c.short_kind
            if k == 'variable':
                toks = [v for vi, v in dead_tok.items() if _in_scope(info, vi, c)]
                # its binders name renamed declarations too (q685 2026-12-30: `variable (cell : (G e p).Site → C)` kept `G`
                # where the private `G` had become `G_p2`: "Unknown identifier `G`")
                names = self._rename_edits(info, c, m, opens, rename)
                r = self._variable(info, c, m, have, opens, dropped_vars, protect.get(c.index, set()), toks,
                                   names + self._pin_edits(info, c, m, have, opens, c.end.byte, {e[0] for e in names}))
                if r is None:
                    drop.add(c.index)
                    continue
                # local instances its binders may need come back before it, not only before the
                # next declaration (Erdős 3 v2: `variable (hread : … W.cover …)` after
                # `local instance … : NeZero W.cover`; cut by the repair, the statement lost it)
                pre = self._reactivate(info, c, m, drop, reactivated, inst_names, have)
                if r is not False or pre:
                    reps[c.index] = pre + (r if r is not False else leanedit.text(info, c.index))
                continue
            if k in ('include', 'omit'):
                ids = [i for i in c.idents or [] if i['role'] in ('ref', 'binder')]
                bad = [i for i in ids if _names_dropped(i['name'], dropped_vars) or
                       self._gone(i['name'], c, m, have, opens, idn=i)]
                if bad:
                    edits, empty = _binder_cut_edits(t, c.start.byte, c.end.byte, bad)
                    if empty or len(bad) == len(ids):
                        drop.add(c.index)
                    else:
                        reps[c.index] = _cmd_text(info, c, edits)
                continue
            if (m, c.index) in g.copies:                 # a node of its own (Graph.copies): the line as it stands
                ren_edits = self._rename_edits(info, c, m, opens, rename)
                new = rename.get(g.copies[(m, c.index)])
                if new:
                    ren_edits += [(i['start'], i['end'], '.'.join(i['name'].split('.')[:-1] + [new]))
                                  for i in c.idents or [] if i['role'] == 'attr']
                if ren_edits:
                    reps[c.index] = _cmd_text(info, c, ren_edits)
                continue
            if _wrapped_attribute(info, c) is not None:
                # the targets this file lacks go, the others and the options stay. An `open private … from
                # Solutions.F.M in` head names a port module ("unknown module", q685: 177 files) and goes: what it
                # opened is public in the carved files (`deprivatize`), or stands in this one
                refs, gone = self._wrapped_refs(info, c, m, have)
                self._left_out(m, c, gone)
                cut = [(h['start'], h['end']) for h in c.heads or () if _head_kind(h) == 'openPrivate' and
                       any(w in g.infos for w in t[h['start']:h['end']].decode('utf-8').split())]
                opened = {w for a, b in cut for w in t[a:b].decode('utf-8').split()}
                full = [(i['start'], i['end'], n) for i in refs if i not in gone and i['name'] in opened
                        for n in [self._full_name(info, c, i, rename)] if n]
                cut += [(i['start'], _skip_ws(t, i['end'])) for i in gone]
                edits = [(a, b, '') for a, b in cut] + full
                edits += [e for e in self._rename_edits(info, c, m, opens, rename)
                          if not any(a <= e[0] < b for a, b, *_ in cut + full)]
                if edits:
                    reps[c.index] = _cmd_text(info, c, edits)
                continue
            if k == 'attribute':
                txt = leanedit.text(info, c.index)
                refs = [i for i in c.idents or [] if i['role'] == 'ref']
                gone = [i for i in refs if self._gone(i['name'], c, m, have, opens, idn=i)]
                ents = attribute_entries(txt) if restricted_attribute(txt) or generating_attribute(txt) else None
                ran = self._ran_in_bundle(info, c, m, refs, gone, txt) if ents is None else []
                if gone and len(gone) == len(refs):
                    drop.add(c.index)
                elif ents is not None:
                    # the targets: the identifiers after the attribute list (`reassoc (attr := simp)`
                    # names `simp` inside it)
                    lend = _attribute_list_end(t, c.start.byte, c.end.byte)
                    refs = [i for i in refs if i['start'] >= lend]
                    # attributes Lean lets only the declaring file set: the command is in its
                    # target's module (the port compiled), so the bundle that declares the target
                    # carries it, persistently; this file keeps it only for its own declarations
                    # (Kirchberg–Rørdam: a piece re-emitted `attribute [instance_reducible]
                    # PauliData.finite`, a bundle's declaration). The other attributes of the
                    # command stay on every target the file has.
                    mine = [i for i in refs if i not in gone and not self._gone(i['name'], c, m, keep_names, opens, idn=i)]
                    ren_edits = self._rename_edits(info, c, m, opens, rename)

                    def tok(i):
                        mine_e = [e for e in ren_edits if i['start'] <= e[0] < i['end']]
                        parts, cur = _apply(t, i['start'], mine_e)
                        return (b''.join(parts) + t[cur:i['end']]).decode('utf-8')
                    names = lambda L: ' '.join(tok(i) for i in L)
                    rest = [e for e in ents if not restricted_attribute('attribute [%s] x' % e)
                            and not generating_attribute('attribute [%s] x' % e)]
                    res = [e for e in ents if e not in rest and restricted_attribute('attribute [%s] x' % e)]
                    # a declaring attribute on a target of this module: the file declaring the target
                    # applies it (its constants travel with the target's node); on a target of
                    # another module (or the library) the command itself is the only application
                    gen = [e for e in ents if e not in rest and e not in res]
                    mine_gen = mine + [i for i in refs if i not in gone and i not in mine and
                                       m not in self._ref_modules(i, c, m)]
                    # a declaration of someone else's published bundle (external_defs) is carried by
                    # no bundle of this carve, and Lean lets only its own file set the attribute
                    # globally: keep it here, `local` (reducibility needs allowUnsafeReducibility)
                    # (Coboundary: `attribute [reducible] Face`, Face in Def_CoboundaryExpanders)
                    theirs = [self._external_ref(i, c, m) for i in refs
                              if i not in gone and i not in mine]
                    out = []
                    for full in [x for x in theirs if x]:
                        for e in res:
                            kw = e.split()[0]
                            if kw in ('reducible', 'irreducible', 'semireducible'):
                                self.pre.add('set_option allowUnsafeReducibility true in\n'
                                             'attribute [local %s] _root_.%s\n' % (e, full))
                            elif kw == 'instance_reducible':
                                self.pre.add('attribute [local %s] _root_.%s\n' % (e, full))
                    if rest and refs and len(gone) < len(refs):
                        out.append('attribute [%s] %s' % (', '.join(rest), names([i for i in refs if i not in gone])))
                    if mine and res:
                        out.append('attribute [%s] %s' % (', '.join(res), names(mine)))
                    if mine_gen and gen:
                        out.append('attribute [%s] %s' % (', '.join(gen), names(mine_gen)))
                    if out:
                        reps[c.index] = '\n'.join(out)
                    else:
                        drop.add(c.index)
                elif gone or ran:
                    cut = gone + ran
                    new_txt = _cmd_text(info, c, [(i['start'], _skip_ws(t, i['end']), '') for i in cut] +
                                        [e for e in self._rename_edits(info, c, m, opens, rename)
                                         if not any(i['start'] <= e[0] < i['end'] for i in cut)])
                    # `attribute [-simp] a b` whose targets are all gone, though `simp` itself is a
                    # reference that stays: nothing left to apply it to (PeriodicGroups, 2026-10-26)
                    if _no_attribute_targets(new_txt):
                        drop.add(c.index)
                    else:
                        reps[c.index] = new_txt
                else:
                    # a renamed target (a collided private declaration, a duplicate's renamed copy,
                    # the `_oai` target) is named by its new name
                    ren_edits = self._rename_edits(info, c, m, opens, rename)
                    if ren_edits:
                        reps[c.index] = _cmd_text(info, c, ren_edits)
                continue
            if k == 'open':
                r = self._open(info, c, m, alive, (c.start.byte, c.end.byte))
                if r is None:
                    drop.add(c.index)
                    continue
                r = list(r) + self._hiding_edits(info, c, m, have, rename)
                if r:
                    txt = _cmd_text(info, c, r)
                    # `open X hiding` left with no names, `open X ()` left empty (Hecke 7/8 B000:
                    # `open SecondPassArithmetic hiding O` once its `O` was carved away)
                    txt = re.sub(r'\s+hiding\s*$', '', txt.rstrip())
                    if re.search(r'\(\s*\)\s*$', txt):
                        drop.add(c.index)
                    else:
                        reps[c.index] = txt
                continue
            if k == 'export':
                r = self._export(info, c, m, have, alive, opens)
                if r is None:
                    drop.add(c.index)
                elif r:
                    reps[c.index] = _cmd_text(info, c, r)
                continue
            if k in REFUSED or (c.heads and any(_head_kind(h) in REFUSED for h in c.heads)):
                raise CarveError('%s keeps a `%s` command (line %d), which prove2.me refuses: no '
                                 'macro or syntax commands' % (m, k, c.start.line))
            pre = ''
            if c.index in kept:
                heads[c.index] = ''
                edits += self._decl_edits(info, c, m, have, alive, opens, dropped_vars,
                                          deprivatize and g.cmd_node.get((m, c.index)) not in self.keep_private,
                                          c.index in sorry, rename)
                at = _anonymous_instance(info, c)
                key = g.cmd_node.get((m, c.index))
                if at is not None and key:
                    # name an anonymous instance as the port named it: Lean's generated name
                    # depends on the file and on what it imports, so a carved file's could
                    # collide with a name kept from the port (Hecke 7/8: `instance : Countable O`
                    # auto-named instCountableO in a bundle, a piece keeping the port's
                    # `local instance instCountableO`), and a consumer re-activates a local one
                    # by name
                    # (a private one under its collision rename: deprivatized in a bundle, two
                    # modules' `private instance : Countable O` share one public name)
                    edits.append((at, at, ' ' + rename.get(key, pubname(key).rsplit('.', 1)[-1])))
                if c.heads:
                    a, b = min(h['start'] for h in c.heads), max(h['end'] for h in c.heads)
                    parts, cur = _apply(t, a, [e for e in edits if a <= e[0] and e[1] <= b])
                    heads[c.index] = (b''.join(parts) + t[cur:b]).decode('utf-8')
                pre = self._reactivate(info, c, m, drop, reactivated, inst_names, have, c.index in sorry)
                pre += self._local_attrs(info, c, m, drop, local_attrs, have, c.index in sorry)
            elif c.short_kind in NOTATION:
                edits += self._rename_edits(info, c, m, opens, rename)
                edits += _notation_name_edits(t, c)
            if edits or pre:
                reps[c.index] = pre + _cmd_text(info, c, edits)
        ends = shared_ends(info, drop)
        reps.update(ends)
        for c in info.commands:
            if c.index not in drop and c.short_kind not in OPENERS and c.short_kind not in ('end', 'open', 'export'):
                txt = reps[c.index] if c.index in reps else leanedit.text(info, c.index)
                txt = heads.get(c.index, txt)    # a declaration's heads only: what itself names is its closure
                self._note_unreached(info, c, m, have, g.scope_opens(info, c, m), txt)
        first = info.commands[0].start.byte if info.commands else 0
        body = leanedit.remove_commands(info, set(drop) - set(ends), a=first, reps=reps)
        closers = []
        last = info.commands[-1] if info.commands else None
        if last is not None:
            open_at_end = [o for o, _ in last.context if o is not None]
            if last.short_kind in OPENERS:
                open_at_end.append(last.index)
            closers = [leanedit.closer(info, o) for o in reversed(open_at_end) if o not in drop]
        body = body.strip('\n')
        return ('section\n-- module %s\n' % m + (body + '\n' if body else '') +
                ''.join(x + '\n' for x in closers) + 'end\n\n')

    def _ran_in_bundle(self, info, c, m, refs, gone, txt):
        """The targets of global attribute command c that this file imports from the bundle (or
        statement) declaring them, in c's own module: that file kept the command with them, so the
        attribute is registered already. Applied again, aesop refuses ("rule … is already
        registered"; q141, 17 of 47 pieces: a section's `attribute [aesop …] X Y` came back in every
        file keeping a declaration of it). A `local`/`scoped` attribute ends with its scope and stays;
        so does a target from another module, whose bundle need not have emitted this module, an
        external one, or one Lean recorded nothing for."""
        g = self.g
        ents = attribute_entries(txt)
        if not ents or any(re.match(r'(?:local|scoped)\b', e) for e in ents):
            return []
        lend = _attribute_list_end(info.text_bytes, c.start.byte, c.end.byte)
        out = []
        for i in refs:
            if i['start'] < lend or i in gone:
                continue
            r = g.reading(info, c, i)
            owners = {g.owner.get(n) for n in (r.consts if r is not None else ()) if g.is_project(n)}
            if owners and None not in owners and all(
                    o not in self.keep and g.nodes[o].module == m and
                    not any(pubname(n) in self.external for n in g.nodes[o].names) for o in owners):
                out.append(i)
        return out

    def _ref_modules(self, idn, c, m):
        """The modules of the project declarations identifier idn of command c resolves to."""
        g = self.g
        r = g.reading(g.infos[m], c, idn)
        return {g.nodes[g.owner[n]].module for n in (r.consts if r is not None else ())
                if g.is_project(n) and g.owner.get(n) in g.nodes}

    def _used_instances(self, info, c, m, sorried):
        """The instances kept command c's elaboration used (LeanInfo `insts`, which sees instance
        search in every term the elaborator recorded, plus the instances its compiled constants
        name); for a statement stub (`sorried`) only its statement's. None when the port has no
        record of c (then every local instance in scope counts, as before the record existed)."""
        if c.insts is None:
            return None
        used = set(c.sig_insts if sorried else c.insts)
        # the class keys of what it uses ('Fact LT.lt'): Lean may have shared an equal proof that
        # another module declared instead of naming the local instance instance search found
        # (Problem340, MapSignal's input_eq_baseInput_of_mem_Ico)
        used |= {'key:' + x for x in ((c.sig_used_keys if sorried else c.used_keys) or ())}
        k = self.g.cmd_node.get((m, c.index))
        if k:
            for n in self.g.nodes[k].names:
                x = self.g.consts.get(n) or {}
                used.update(x.get('t', ()))
                if not sorried:
                    used.update(x.get('v', ()))
        return used

    def _reactivate(self, info, c, m, drop, done, inst_names, have, sorried=False, chain=None):
        """The local instances in force at kept command c in its module that this file does not
        declare and c's elaboration used, put back in force. Their use can be invisible in the
        declaration graph (Hecke 7/8 AmplificationAllocationCost: `local instance : DecidableEq
        (ι ⊕ Fin 2) := Classical.decEq _` won instance synthesis, but the elaborated term kept the
        defeq instance it was checked against, so the theorem's constants never name it): the
        elaborated port's record says which (`_used_instances`); without one, every one in scope
        counts:
        - imported (a bundle carries it as a plain constant): `attribute [local instance] N`
          (FiniteRayExpansion's `Fintype (MulChar R ℂ)` in B002); inst_names maps a port name to
          the name Lean gave it in a published bundle that kept it anonymous;
        - not imported, or nobody's node (its generated name taken by another module's): its
          command again, under a name unique to this file, after the earlier local instances its
          own elaboration used (the same rules, recursively: Lech oaiq-032, a re-emitted
          `baseAlgebra_r…` came before the `concreteRing` its statement needs).
        A local instance on the same type (argument heads) as one c used, or of the same class,
        comes back with it (`_sibling_used`), and so does one whose type mentions a declaration c
        uses (`_carrier_used`), unless a kept instance of its class between it and c would then
        lose to it (`_overtakes`). `chain`: the scope the emitted text lands in (c's, or the kept
        command's when re-emitting what a re-emitted instance needs)."""
        g = self.g
        cand = [vi for vi in _local_instances(info) if vi < c.index and vi in drop and _in_scope(info, vi, c)]
        if not cand:
            return ''
        if chain is None:
            chain = tuple(o for o, _ in c.context)
        out = []
        used = self._used_instances(info, c, m, sorried)
        if used is not None:
            used = used | self._foreign_local_keys(used, m)
        for vi in cand:
            if (vi, chain) in done:
                continue
            vc = info.commands[vi]
            is_inst, anon_at = _local_instance(info, vc)
            sibling = False
            if is_inst and used is not None:
                ik0 = g.cmd_node.get((m, vi))
                names = {x[0] for x in vc.declares or ()} or set(g.nodes[ik0].names if ik0 else ())
                keys = {'key:' + ' '.join([x[1]] + list(x[2])) for x in vc.declares or () if x[1]}
                if not (names | keys) & used and not (not sorried and _could_answer(vc, c)):
                    if not (self._sibling_used(info, vc, c, used) or
                            self._carrier_used(info, vc, c, m, sorried) or
                            self._library_coercion(vc, ik0) or
                            self._class_named(vc, c, sorried) or
                            (not sorried and self._prop_instance(vc, ik0))) or \
                            self._overtakes(info, vc, c, drop):
                        continue
                    sibling = True
            # ik None: a local instance that is nobody's node. An instance of a Prop class is a
            # theorem, and Lean lets sibling modules declare the same one under one generated name
            # (Problem340 2026-10-24: `local instance : Fact ((0 : ℝ) < 100)` in 28 modules, 13
            # constants); the declaration graph keeps one per name, so this command is carved like
            # one that is not imported: emitted again
            ik = g.cmd_node.get((m, vi))
            # declared by this file: by its own node, not by another module's collided copy under
            # the same public name (Lech oaiq-032: the kept concreteRing of one module stood in for
            # the imported one of another, so it never came back)
            if not is_inst or (ik and instance_imported(ik, self.keep_names, self.rename)):
                continue
            done.add((vi, chain))
            if ik and instance_imported(ik, have, self.rename):
                # at the source's priority: `attribute [local instance 2000] other` of the module
                # must not win over a `(priority := 3000)` one (Auslander–Reiten oaiq-031)
                prio = _instance_priority(info.text_bytes[vc.start.byte:vc.end.byte])
                out.append('attribute [local instance%s] %s\n' % (' ' + prio if prio else '',
                                                                 instance_ref(ik, inst_names, self.rename)))
                self._note_in_force(vc, ik, chain)
                continue
            # not imported: its command again under a name unique to this file, anonymous or
            # named (Erdős 3 v2: `local instance forecastModulusNeZero (Pr) (A) : NeZero …`, which
            # makes `ZMod (∏ …)` finite in a statement's binders, was named and so left out)
            decl = next((i for i in vc.idents or [] if i['role'] == 'decl'), None)
            if anon_at is None and decl is None:
                continue
            opens = g.scope_opens(info, vc, m)
            refs = [i for i in vc.idents or [] if i['role'] == 'ref']
            if any(self._gone(i['name'], vc, m, have, opens, idn=i) for i in refs):
                if used is not None and not sibling:
                    # used, but it names what this file lacks: the plan should have kept it
                    g.lost_instances.append((m, vc.start.line, c.start.line))
                continue
            # the earlier local instances its own elaboration used, first
            out.append(self._reactivate(info, vc, m, drop, done, inst_names, have, chain=chain))
            # and only if everything its elaborated type and value name is here: an instance that instance
            # synthesis found in its body leaves no identifier (q362: `…_r10b556_1 := FiniteDimensional.trans
            # ℚ A B` re-declared without the section's two `FiniteDimensional` local instances, which name a
            # theorem of a later bundle: "failed to synthesize")
            if ik and self._missing_parts(ik, have, chain):
                if used is not None and not sibling:
                    g.lost_instances.append((m, vc.start.line, c.start.line))
                continue
            self._note_in_force(vc, ik, chain)
            short = pubname(ik).rsplit('.', 1)[-1] if ik else \
                (decl['name'].rsplit('.', 1)[-1] if decl else 'localInst')
            self.re_count[short] += 1
            name = '%s_r%s_%d' % (short, self.tag, self.re_count[short])
            edit = (anon_at, anon_at, ' ' + name) if anon_at is not None else (decl['start'], decl['end'], name)
            # its body may name a theorem this carve publishes under another name (q902: `r.strictData.strictMul`,
            # Route.strictData a statement `…_q895`: "Invalid field")
            moved = [e for e in self._rename_edits(info, vc, m, opens, self.rename) if e[0] != edit[0]]
            out.append(_cmd_text(info, vc, moved + [edit]).strip() + '\n')
        return ''.join(out)

    def _note_in_force(self, vc, ik, chain):
        """Record that local instance command vc (node ik, or none) is in force in scope chain `chain`, by the
        constants it declares (an anonymous Prop instance of several modules shares one generated name)."""
        names = {x[0] for x in vc.declares or ()} | set(self.g.nodes[ik].names if ik else ())
        self.in_force.update((n, chain) for n in names)

    def _missing_parts(self, ik, have, chain):
        """The project constants local instance node ik's elaborated type and value name (DeclGraph `t`/`v`)
        that this file lacks at scope chain `chain`: neither imported, kept, nor put back in force there by
        _reactivate."""
        g = self.g
        out = []
        for n in g.nodes[ik].names:
            x = g.consts.get(n) or {}
            for d in list(x.get('t', ())) + list(x.get('v', ())):
                o = g.owner.get(d)
                if o is None or o == ik or o not in g.nodes or o in self.keep or (d, chain) in self.in_force:
                    continue
                if pubname(d) in have or instance_imported(o, have, self.rename):
                    continue
                out.append(d)
        return out

    @staticmethod
    def _class_named(vc, c, sorried):
        """Does kept command c's source (a stub: its statement) name a constant of the namespace of local instance
        vc's class (`HasDerivedCategory.standard`; the class itself does not count: a statement of the class, a
        binder supplying one)? Then vc comes back: c works with that class's instances, and a problem that
        unification answered leaves no record (q221-finitistic-asymmetry: `not_generate_of_orthogonal` states
        `X : @DerivedCategory … (HasDerivedCategory.standard _)` and maps into it from `(DerivedCategory.singleFunctor _
        0).obj M`; instance search only checked the assigned instance, which its module's `local instance
        orthogonalHasDerivedCategory` answered, and no `insts`, class problem or constant shows it; the goal piece
        kept three sibling modules' identical instances and dropped this one: "failed to synthesize")."""
        classes = {x[1] for x in vc.declares or () if x[1]}
        if not classes:
            return False
        end = c.value_start.byte if sorried and c.value_start else None
        for r in c.resolved or ():
            if len(r) > 3 and r[3] == 'b' or (end is not None and r[0] >= end):
                continue
            n = r[2]
            if any(n.startswith(k + '.') for k in classes):
                return True
        return False

    def _prop_instance(self, vc, ik):
        """Is local instance vc an instance of a Prop class (a theorem: its node's, or for a command that is nobody's
        node, the node holding its generated name)? It carries no data, so putting it back in force where the port
        had it cannot change a term, only which proof instance search finds; it comes back for every kept proof in
        its scope (q237-nodal-sets: `local instance : Fact (Module.finrank ℝ AmbientBase = 4+1)` in 22 modules,
        whose users' records name none of them; two bundles and two pieces failed "failed to synthesize Fact")."""
        g = self.g
        ks = [ik] if ik else [g.owner.get(x[0]) for x in vc.declares or ()]
        return any(k in g.nodes and g.nodes[k].theorem for k in ks if k)

    def _library_coercion(self, vc, ik):
        """Is local instance vc a coercion between types that mention no project declaration
        (`Coe (E → ℝ) (E → ℂ)`)? Its use unfolds to a lambda and leaves no constant, no instance
        problem and no carrier to match (oaiq-096, the PNT module `Wiener`: "Application type
        mismatch ℕ → ℝ vs ℕ → ℂ" in the piece), so it comes back for every kept declaration in its
        scope, as it was in force there in the port. One over project types comes back by
        `_carrier_used`."""
        decl = [x for x in vc.declares or () if x[1]]
        if not decl or not any(x[1] in COERCION_CLASSES for x in decl):
            return False
        g = self.g
        if any(h in g.owner for x in decl for h in x[2] or ()):
            return False
        if ik and ik in g.nodes:
            classes = {x[1] for x in decl}
            if any(d in g.nodes and not g.nodes[d].instance and d not in classes
                   for d in g.nodes[ik].tdeps - {ik}):
                return False
        return True

    def _local_attrs(self, info, c, m, drop, done, have, sorried=False):
        """`attribute [local X] N` before kept command c, for each declaration N of its module with a
        `@[local X]` attribute in force at c that this file imports rather than declares: a local
        attribute does not travel with the declaration into the bundle that holds it (oaiq-096:
        `@[local gcongr] theorem norm_lt_norm_of_nonneg` in a bundle, `gcongr` in the piece "did not
        make progress"). Only when c's text uses the attribute (`simp` by a default simp call, any
        other by its name; `instance` always)."""
        cand = [(vi, locs) for vi, locs in _local_attr_commands(info)
                if vi < c.index and vi in drop and _in_scope(info, vi, c)]
        if not cand:
            return ''
        g = self.g
        chain = tuple(o for o, _ in c.context)
        end = c.value_start.byte if sorried and c.value_start else c.end.byte
        text = strip(info.text_bytes[c.start.byte:end].decode('utf-8', 'replace'))
        out = []
        for vi, locs in cand:
            if (vi, chain) in done:
                continue
            k = g.cmd_node.get((m, vi))
            if not k or k in self.keep or not instance_imported(k, have, self.rename):
                continue
            want = [x for x in locs if local_attr_wanted(x, text, pubname(k).rsplit('.', 1)[-1])]
            if want:
                done.add((vi, chain))
                out.append('attribute [local %s] _root_.%s\n' % (', local '.join(want),
                                                                instance_ref(k, {}, self.rename)))
        return ''.join(out)

    def _foreign_local_keys(self, used, m):
        """The class keys ('key:Class Head…') of the local instances of other modules that `used`
        names. Such an instance was out of force in module m, so no instance search there found
        it: it reached the term by unification (through an imported abbrev whose body names it),
        and the problem was answered by a local instance of m of the same class and heads, which
        left no record (Finitistic, q128-finitistic-retry: `HasDerivedCategory (ModuleCat D)`)."""
        g = self.g
        out = set()
        for n in used:
            o = g.owner.get(n)
            if not o or o not in g.nodes or g.nodes[o].module == m or not g.is_local_instance(o):
                continue
            cls = g.instance_class(o)
            if cls:
                out.add('key:' + ' '.join([cls[0]] + list(cls[1])))
        return out

    def _sibling_used(self, info, vc, c, used):
        """Did command c use another local instance of its module, in scope at c, of another class
        on the same carrier as local instance vc (a type among the argument heads of both, LeanInfo
        `declares`), or of vc's own class? Then vc comes back too: both were in force in the port,
        and a use of vc can leave no record (Thomason oaiq-043: `local instance : Fintype
        (OrdinalVertices n)` beside the kept `LinearOrder` one on that synonym; partialLastVertex
        needed it, though neither its constants, `insts` nor `inst_keys` show a Fintype problem;
        Auslander–Reiten oaiq-031: the Prop partner `IsScalarTower k A M` of a used `Module k M`,
        whose heads list A and the instances too, never named by a term, "failed to synthesize
        SMulCommClass k R …"; SharpRamsey oaiq-060: `BDE : DecidableEq (Fin w × Bool)` beside the
        used `IDE : DecidableEq (Slots w n)` and `TDE`, all `Classical.decEq _`, BDE's use replaced
        by a defeq instance in the statement's term, which then failed "synthesized type class
        instance is not definitionally equal"). Same-class siblings come back in their source
        order, so the one that won in the port still wins (`_overtakes` guards a kept one)."""
        classes = {x[1] for x in vc.declares or () if x[1]}
        if not classes:
            return False
        heads = {h for x in vc.declares or () if x[1] for h in x[2]}
        mine = self._carriers(info, heads)
        for i in _local_instances(info):
            if i >= c.index:
                break
            c2 = info.commands[i]
            if i == vc.index or not _in_scope(info, i, c):
                continue
            for x in c2.declares or ():
                if not x[1]:
                    continue
                # vc is stated over c2 (its class takes c2 as an argument: `StarOrderedRing (A i)` over
                # the `PartialOrder (A i)` instance normEntryOrder) and c2 comes back, by name or by its
                # class key: c2 then wins instance search, and only vc agrees with it (NuclearUltrapower
                # oaiq-123: the carrier `A i` is a bound variable, so no carrier matched; "failed to
                # synthesize" at a CStarMatrix instance)
                if x[0] in heads and ('key:' + ' '.join([x[1]] + list(x[2])) in used or x[0] in used):
                    return True
                if x[0] not in used:
                    continue
                if x[1] in classes or (mine and mine & self._carriers(info, x[2])):
                    return True
        return False

    def _carrier_used(self, info, vc, c, m, sorried):
        """Does local instance vc's type mention a project declaration (not its class) that kept
        command c uses (a stub: its statement)? Then vc comes back: it was in force there in the
        port, and its use can leave no instance constant (SimpleOvergroups oaiq-066: a `CoeFun` on
        `FunctionalTree.diagonalRep`, unfolded by coercion elaboration, "Function expected at
        ↑(diagonalRep A)"; `Primcodable (Symbols k i)` on an abbrev, whose problem the record shows
        as `Encodable (Source.Symbols …)`; Thomason oaiq-043 the same)."""
        g = self.g
        k = g.cmd_node.get((m, c.index))
        ik = g.cmd_node.get((m, vc.index))
        if not k or not ik:
            return False
        classes = {x[1] for x in vc.declares or () if x[1]}
        mention = {x for x in g.nodes[ik].tdeps - {ik} - classes
                   if x in g.nodes and not g.nodes[x].instance and not g.is_local_instance(x)}
        nd = g.nodes[k]
        return bool(mention & (nd.sig if sorried else nd.deps | nd.sig))

    @staticmethod
    def _overtakes(info, vc, c, drop):
        """Would local instance vc, put back in force just before c, take priority over a kept
        instance of its class that the port declared after it (and so preferred)?"""
        classes = {x[1] for x in vc.declares or () if x[1]}
        for c2 in info.commands[vc.index + 1:c.index]:
            if c2.index not in drop and any(x[1] in classes for x in c2.declares or ()):
                return True
        return False

    def _carriers(self, info, heads):
        """The heads of an instance's conclusion that are types, not instances (`TensorProduct.instSMul`,
        `SMulZeroClass.toSMul`, an instance of the project)."""
        cache = self.__dict__.setdefault('_inst_names_cache', {})
        insts = cache.get(id(info))
        if insts is None:
            insts = cache[id(info)] = {x[0] for c in info.commands for x in c.declares or () if x[1]}
        return {h for h in heads if h not in insts and not (self.g.consts.get(h) or {}).get('i') and
                not re.match(r"(?:inst|to[A-Z])", h.rsplit('.', 1)[-1])}

    def _variable(self, info, c, m, have, opens, dropped_vars, protected, dead_tokens=(), pins=None):
        """The `variable` command without its gone binder groups: False (unchanged), None (none
        left) or the new text. `dead_tokens`: the needed tokens of each notation in force here that this file drops."""
        groups = c.binders or []
        bound = {n for grp in groups for n in grp['names']}
        refs = [i for i in c.idents or [] if i['role'] == 'ref']
        bad, changed = set(), True
        while changed:
            changed = False
            lost_all = {n for j in bad for n in groups[j]['names']} | dropped_vars
            for j, grp in enumerate(groups):
                if j in bad:
                    continue
                # a kept notation uses a name of it: it stays, unless Lean recorded a declaration in it that the file lacks, or it
                # is written with a group that goes. The names count the inner ones: `(builders : ∀ c a, (F c a).Builders …)`
                # stayed for a notation `Σ c, …` of its own ("Invalid field `Builders`", q685 2026-12-30)
                held = bool(set(grp['names']) & protected)
                # a name an earlier kept group of this command binds again is that new variable,
                # not the dropped one (KL invariance 2026-10-26: `{B : Type ub} [CommRing B]
                # (e : A ≃ₐ[k] B)` after an earlier `{A B : Type ua}` whose B was dropped)
                lost = lost_all - {n for i in range(j) if i not in bad for n in groups[i]['names']}
                # a token right after `.` is a field (`(e a).Bounds`): read only as Lean resolved
                # it, never by its text
                inside = [i for i in refs if grp['start'] <= i['start'] < grp['end'] and
                          (not is_field(info, i) or self.g.reading(info, c, i) is not None)]
                if held:
                    inside = [i for i in inside if self.g.reading(info, c, i) is not None]
                gtxt = info.text_bytes[grp['start']:grp['end']].decode('utf-8')
                if (not held and any(_uses_notation(gtxt, tks) for tks in dead_tokens)) or any(i['name'].split('.')[0] in lost - set(grp['names']) or
                       self._gone(i['name'], c, m, have, opens, bound - lost, idn=i) for i in inside):
                    bad.add(j)
                    changed = True
        # a name bound again here is a new variable, not the dropped one
        dropped_vars.difference_update(n for j, grp in enumerate(groups) if j not in bad
                                       for n in grp['names'])
        pins = pins or []
        if not bad and not pins:
            return False
        dropped_vars.update(n for j in bad for n in groups[j]['names'])
        if len(bad) == len(groups):
            return None
        t = info.text_bytes

        def grp_text(grp):
            mine = sorted(e for e in pins if grp['start'] <= e[0] < grp['end'])
            parts, cur = _apply(t, grp['start'], mine)
            return (b''.join(parts) + t[cur:grp['end']]).decode('utf-8')
        return 'variable ' + ('\n  ').join(grp_text(grp) for j, grp in enumerate(groups) if j not in bad)

    def _open(self, info, c, m, alive, span):
        """Edits for the namespace tokens of an `open` in [span): [] unchanged, None when nothing
        is left to open."""
        g = self.g
        toks = [i for i in c.idents or [] if i['role'] == 'open' and span[0] <= i['start'] < span[1]]
        special = any(i['role'] == 'hiding' and span[0] <= i['start'] < span[1] for i in c.idents or [])
        edits, dead = [], 0
        # Lean reads an `open` token relative to the current namespaces and to every namespace
        # already open, including those the same command opened before it (Kaplansky 2026-10-18:
        # `open _root_.SimpleGraph _root_.OAI.SimpleGraph Walk` also opened SimpleGraph.Walk)
        prior = list(g.scope_opens(info, c, m))
        for i in toks:
            tok = i['name']
            cands = [tok[len('_root_.'):]] if tok.startswith('_root_.') else \
                list(dict.fromkeys([join(p, tok) for p in prefixes(c.namespace)] +
                                   [join(o, tok) for o in prior]))
            # a later token is read under each namespace this one opened, so keep only readings
            # that can lead somewhere: under a project or external namespace, or alive (prefix-
            # closed, like proj_ns). Keeping every reading doubled `prior` per token, 2^k strings
            # for an `open` of k tokens (q247 2026-11-11: carve gen at 40 GiB on one stub)
            prior += [x for x in cands if (x in g.ns_stems or x in alive) and x not in prior]
            if any(library_ns(g, x) for x in cands):
                continue                      # the library's scope as well: left as written
            known = [x for x in cands if x in g.proj_ns or x in g.ext_ns or own_dead_ns(g, x)]
            if not known:
                continue                      # Mathlib's, say: carving cannot change it
            now = [x for x in cands if x in g.ext_ns or (x in alive and self.alive_pos.get(x, -1) < c.index)]
            orig = [x for x in cands if x in g.ext_ns or g.ns_existed(x, m, before=c.index)]
            if not now:
                dead += 1
                edits.append((i['start'], _skip_ws(info.text_bytes, i['end']), ''))
                continue
            # a reading the original did not take is a project namespace somewhere: say which one
            # is meant, since a statement is appended to its solution by the verifier and may land
            # after that namespace (Erdős 3 v2: `open MvPolynomial` read as
            # OAI.Erdos3.MvPolynomial, "Unknown identifier `eval`")
            shadow = not tok.startswith('_root_.') and any(x in g.proj_ns and x not in orig for x in cands)
            if any(x not in orig for x in now) or shadow:
                meant = [x for x in now if x in orig]
                if not meant:
                    dead += 1
                    edits.append((i['start'], _skip_ws(info.text_bytes, i['end']), ''))
                else:
                    edits.append((i['start'], i['end'], ' '.join('_root_.' + x for x in meant)))
        if toks and (dead == len(toks) or (special and dead)):
            return None
        return edits

    def _export(self, info, c, m, have, alive, opens):
        """Edits for `export X (a b)`: None (drop it) when X is a project namespace the file does
        not have, or none of the names it exports is left; else the names gone removed
        (RationalHitting 2026-10-24: `export Coding (code)` in a bundle without the class
        Coding, "unknown namespace `Coding`")."""
        g, t = self.g, info.text_bytes
        refs = [i for i in c.idents or [] if i['role'] == 'ref']
        if not refs:
            return []
        tok = refs[0]['name']
        cands = [tok[len('_root_.'):]] if tok.startswith('_root_.') else \
            list(dict.fromkeys([join(p, tok) for p in prefixes(c.namespace)] + [join(o, tok) for o in opens]))
        if not any(x in g.proj_ns or x in g.ext_ns for x in cands):
            return []                         # Mathlib's: carving cannot change it
        now = [x for x in cands if x in g.ext_ns or (x in alive and self.alive_pos.get(x, -1) < c.index)]
        if not now:
            return None
        gone = []
        for i in refs[1:]:
            # over every namespace X can mean, not only those the file has: with the class `Pants.Geometry` in a
            # later bundle and `OAI.Geometry` here, `export Geometry (panelMetric)` stayed (q888 Def_OAIQ888YS031)
            proj = [n for x in cands for n in g.pub.get(join(x, i['name']), ())]
            if proj and all(pubname(n) not in have for n in proj):
                gone.append(i)
        if gone and len(gone) == len(refs) - 1:
            return None
        return [(i['start'], _skip_ws(t, i['end']), '') for i in gone]

    def _export_alive(self, info, c, m, have):
        """Does `export X (a b)` still export something the carved file has (or a library name)?"""
        g = self.g
        refs = [i for i in c.idents or [] if i['role'] == 'ref']
        if len(refs) < 2:
            return bool(refs)
        tok = refs[0]['name']
        opens = g.scope_opens(info, c, m)
        cands = [tok[len('_root_.'):]] if tok.startswith('_root_.') else \
            list(dict.fromkeys([join(p, tok) for p in prefixes(c.namespace)] + [join(o, tok) for o in opens]))
        for i in refs[1:]:
            proj = [n for x in cands for n in g.pub.get(join(x, i['name']), ())]
            if not proj or any(pubname(n) in have for n in proj):
                return True
        return False

    def _hiding_edits(self, info, c, m, have, rename=None, span=None, drop_gone=True):
        """Remove from an `open X hiding a b` / `open X (a b)` list the names that were project
        declarations of X and are not in the carved file ("Unknown constant `X.a`"), and give a
        renamed declaration (a promoted statement's suffix, the `_oai` target, a collision) its new
        name (q837 carve-l 2026-12-15: `open Q812CF4 (Ag sLd sSt)` kept `sSt` after its promotion
        to `sSt_q837l`, "Unknown constant `Q812CF4.sSt`"). In `renaming a → b` only the source a
        names a declaration. `span`: only the tokens in it (an `open … in` head)."""
        g, t = self.g, info.text_bytes
        rename = rename or {}
        inside = (lambda i: span[0] <= i['start'] < span[1]) if span else (lambda i: True)
        targets = []
        # with the namespaces already open: `open A.B` then `open Gauge hiding height` names A.B.Gauge, and
        # `height`, not carved, stayed in the list ("Unknown constant", nothing opened; q844, q845, q857)
        opened = g.scope_opens(info, c, m)
        for i in c.idents or []:
            if i['role'] == 'open' and inside(i):
                targets += g.open_targets(i['name'], c.namespace, m, opened)
        edits, prev = [], None
        for i in c.idents or []:
            if i['role'] != 'hiding' or not inside(i):
                continue
            # the target of `renaming a → b` (or `a -> b`) is a new name, not a declaration of X
            target = prev is not None and t[prev:i['start']].strip() in ('\u2192'.encode(), b'->')
            prev = i['end']
            if target:
                continue
            full = [join(x, i['name']) for x in targets]
            proj = [n for f in full for n in g.pub.get(f, ())]
            new = [x for x in (rename.get(n) or rename.get(pubname(n)) for n in proj) if x]
            if new:                    # `rename` gives the new last component: `renaming A.x → y` keeps its `A.` (q897)
                edits.append((*last_component(t, i['start'], i['end']), new[0]))
            elif drop_gone and proj and all(pubname(n) not in have for n in proj):
                edits.append((i['start'], _skip_ws(t, i['end']), ''))
        return edits

    def _command_uses(self, m, c):
        """The project declarations the compiled declarations of command c use (with their own
        names), or None when c declares nothing (a context line)."""
        cache = self.g.__dict__.setdefault('_uses_cache', {})     # for every file, not each file's own
        if m not in cache:
            by_cmd = collections.defaultdict(set)
            for k, nd in self.g.nodes.items():
                if nd.module == m:
                    # the compiled terms only: source dependencies over-approximate by these
                    # same short-name readings
                    by_cmd[nd.cmd] |= set(nd.term) | set(nd.names) | {k}
            cache[m] = by_cmd
        return cache[m].get(c.index)

    @staticmethod
    def _open_aliases(info, c):
        """The names `b` that an `open X renaming a → b` in force in command c gives (its own `open … in` heads, and
        the opens before it): a use written `b` still means the declaration when that is renamed, since the open
        list names it by its new name (q897: `xₒ` became `x_q855`, which nothing opened)."""
        t, prev, out = info.text_bytes, None, set()
        for i in c.idents or []:
            if i['role'] == 'hiding':
                if prev is not None and t[prev:i['start']].strip() in ('\u2192'.encode(), b'->'):
                    out.add(i['name'])
                prev = i['end']
        for o in getattr(c, 'opens', None) or []:
            if isinstance(o, dict) and o.get('id') and o.get('decl') and \
                    not ('.' + o['decl']).endswith('.' + o['id']):
                out.add(o['id'])
        return out

    def _rename_edits(self, info, c, m, opens, rename):
        """Rename references Lean resolved to a renamed declaration, and its declId: in every
        identifier token, each part the elaborated port recorded as a renamed constant gets the new
        last component (`D.localize` -> `D.localize_s2`, `(e).f` -> `(e).f_oai`, `ZG.wcl` left alone
        while `AZ.wcl` is renamed). A token with no record falls back to `_rename_text`."""
        g, edits = self.g, []
        if not rename:
            return edits
        done, rest = set(), []
        own = {}                  # a renamed declaration of this command, by its name as written
        aliases = self._open_aliases(info, c)
        for i in c.idents or []:
            if i['role'] not in ('decl', 'ref', 'dot'):
                continue
            r = g.reading(info, c, i)
            if r is None:
                rest.append(i)
                continue
            ents = r.entries + self._binder_entries(info, c, i, r)
            # a recursive declaration's call of itself: Lean records it as a local (the function being
            # defined), so the reading names no constant (q151: `compact_lie_virtually_abelian_oai`
            # kept its calls of `compact_lie_virtually_abelian`, "Unknown identifier")
            if i['role'] == 'ref' and i['name'] in own and ents and not any(n for _, _, n in ents):
                ents = [(i['start'], i['end'], own[i['name']])]
            for a, b, n in ents:
                if n not in rename:
                    a, b, n = _lifted_from(info.text_bytes, a, b, n)      # `x._proof_1` of a renamed x
                if n in rename:
                    if info.text_bytes[a:a + 1] == b'?' or info.text_bytes[a - 1:a] == b'?':
                        continue        # a named hole `?left`: the entry is the term that fills it (q902)
                    if i['role'] == 'decl':
                        own[i['name']] = n
                    elif aliases and info.text_bytes[a:b].decode('utf-8', 'replace') in aliases:
                        continue
                    span = last_component(info.text_bytes, a, b)
                    if span not in done:
                        done.add(span)
                        full = instance_ref(n, {}, rename)
                        # the name as it will stand here, from its first character
                        text = info.text_bytes[i['start']:span[0]].decode('utf-8', 'replace') + rename[n]
                        if i['role'] == 'ref' and not r.binder and a == i['start'] and n not in own.values() and text[0] not in '@.' and \
                                not is_field(info, i) and ('.' + full).endswith('.' + text) and \
                                self._captured(text, full, decl_ns(c), opens):
                            edits.append((a, b, '_root_.' + full))
                        else:
                            edits.append((span[0], span[1], rename[n]))
        # the name an attribute entry gives what it makes (`to_additive C`): role `attr`, read as a declaration
        attr = {(i['start'], i['end']) for i in c.idents or [] if i['role'] == 'attr'}
        for x in c.resolved or [] if attr else ():
            if len(x) > 3 and x[3] == 'b' and x[2] in rename and (x[0], x[1]) in attr:
                span = last_component(info.text_bytes, x[0], x[1])
                if span not in done:
                    done.add(span)
                    edits.append((span[0], span[1], rename[x[2]]))
        return edits + self._rename_text(info, c, m, opens, rename, rest)

    def _binder_entries(self, info, c, i, r):
        """The declaring entries of token i that its Reading left out for a use (`theorem foo`
        with `foo` also used inside the token: both renamed)."""
        if r.binder:
            return []
        got = c.__dict__.get('_carve_binders')     # once per command: a de-meta'd one resolves thousands of names
        if got is None:                            # (resolved changes only while the graph loads)
            rows = sorted((x[0], k, tuple(x[:3])) for k, x in enumerate(c.resolved) if len(x) > 3 and x[3] == 'b')
            got = c.__dict__['_carve_binders'] = ([x[0] for x in rows], rows)     # by place, for bisect
        starts, rows = got
        s, e = i['start'], i['end']
        near = rows[bisect.bisect_left(starts, s - 1):bisect.bisect_right(starts, e)]
        return [x for _, _, x in sorted(near, key=lambda y: y[1]) if x[1] <= e and x[1] > s]

    def _rename_text(self, info, c, m, opens, rename, idents):
        """The text-based rename of identifiers the elaborated port has no record of (the fallback;
        each fix below is a case where the text reading had disagreed with Lean)."""
        g, edits = self.g, []
        if not idents:
            return edits
        # a field-style use (`D.localize`, `(…).f`) of a renamed declaration: its short name, when
        # exactly one renamed declaration has it (Erdős 3 v2: pieces kept `D.localize` for the
        # imported statement `localize_s2`, "Invalid field")
        by_short = collections.defaultdict(list)
        for n in rename:
            by_short[pubname(n).rsplit('.', 1)[-1]].append(n)
        # a name hidden from Lean's export (hidden_renames) is never guessed: there are thousands of them, and in a
        # notation, which has no record at all, `(geo).fits` became `(geo)._fits` after some private `….fits` (q685);
        # hidden_renames leaves out a theorem that such a token of a user might mean
        hidden = getattr(g, 'hidden_names', None) or ()
        # what the command's own declarations use: a reading by short name (dot notation on a
        # local, or a field) counts only when it is one of them (Kaplansky 2026-10-18: Mathlib's
        # `HNNExtension.of_injective` became `HNNExtension.of_injective_oai`, read as a field of
        # the local `HNNExtension` because the renamed `MultipleHNN.of_injective` shares its name)
        uses = self._command_uses(m, c)
        # the command's own declarations: its signature cannot name them (PermanentBorder
        # 2026-10-23: in `theorem HasBorderDeterminant.coefficientPolynomial … :
        # HasBorderDeterminant n (coefficientPolynomial k q θ)` the token is the definition
        # `coefficientPolynomial`, and was renamed with the theorem)
        k = g.cmd_node.get((m, c.index))
        own = set(g.nodes[k].names) | {k} if k else set()
        vs = c.value_start.byte if c.value_start else None
        opened = self._opened_privates(info, c, m)
        # a section variable or a binder of the command shadows any declaration of its name
        bound = g.scope_vars(info, c) | {i['name'] for i in c.idents or [] if i['role'] == 'binder'}
        for i in idents:
            if i['role'] == 'ref' and not is_field(info, i) and i['name'].split('.')[0] in bound:
                continue
            if i['role'] == 'decl':
                full = i['name'][len('_root_.'):] if i['name'].startswith('_root_.') else \
                    join(c.namespace, i['name'])
                full = g.dup_alias.get(m, {}).get(full, full)
                hits = [n for n in g.pub.get(full, ()) if g.consts[n]['m'] == m and n in rename]
            elif i['role'] == 'ref':
                field = is_field(info, i)
                nm = i['name'][len('_root_.'):] if i['name'].startswith('_root_.') else i['name']
                full = [nm] if i['name'].startswith('_root_.') else \
                    [join(p, nm) for p in prefixes(decl_ns(c))] + [join(o, nm) for o in opens]
                # the project constants the token names as written (no fields stripped)
                skip = own if vs is None or i['start'] < vs else set()
                named = [n for f in full for n in g.pub.get(f, ())
                         if g.visible(n, m) and n not in skip]
                hits = [] if field else \
                    [n for n in g.resolve(i['name'], decl_ns(c), opens, m)
                     if n in rename and n not in skip]
                if hits and '.' in i['name'] and uses is not None:
                    exact = [n for n in named if n in rename]
                    hits = exact or [n for n in hits if n in uses]
                # a field, or dot notation on a local: by short name, only when the token names
                # no project constant as written (Problem355 2026-10-23: inside
                # AuxiliaryZeroCount.weighted_count_le_log, `ZeroGlobalCount.weighted_count_le_log`
                # is that other theorem, and was renamed with the target)
                if not hits and not (named and not field):
                    head = i['name'].split('.')[0]
                    dotted = '.' in i['name'] and not g.resolve_lean(head, decl_ns(c), opens, m)
                    cand = by_short.get(i['name'].rsplit('.', 1)[-1], [])
                    if (field or dotted) and len(cand) == 1 and (uses is None or cand[0] in uses):
                        hits = cand
            else:
                continue
            if i['role'] != 'decl':
                hits = [n for n in hits if n not in hidden]
                # `open private tile_room from M` says which one is meant: `local notation "room" => tile_room G hV` after
                # it kept the old name (q685 2026-12-30); a notation has no record
                if opened.get(i['name']) in rename and not is_field(info, i):
                    hits = [opened[i['name']]]
            if hits:
                g.note_fallback(info, c, i)
                parts = i['name'].split('.')
                parts[-1] = rename[hits[0]]
                edits.append((i['start'], i['end'], '.'.join(parts)))
        return edits

    def _iff_alias(self, info, c, m, node, sorry, rename):
        """The theorem to write for an `alias ⟨a, b⟩ := T` command whose `node` is a statement or gets a new name
        (`iff_alias_theorem`; T of the same module), or None."""
        text = info.text_bytes[c.start.byte:c.end.byte].decode('utf-8')
        got = re.search(r':=\s*(\S+)', text)
        full = pubname(node)
        name = next((n for n in re.findall(r'[^\s,⟨⟩]+', text.split(':=')[0]) if full.endswith('.' + n) or n == full), None)
        thm = next((n for n in self.g.nodes[node].deps if n in self.g.nodes and self.g.nodes[n].module == m
                    and got and ('.' + pubname(n)).endswith('.' + got.group(1))), None)
        if not name or not thm:
            return None
        tc = info.commands[self.g.nodes[thm].cmd]
        if tc.value_start is None:
            return None
        return iff_alias_theorem(text, info.text_bytes[tc.start.byte:tc.value_start.byte].decode('utf-8'), name,
                                 rename.get(node, full.rsplit('.', 1)[-1]), sorry)

    def _decl_edits(self, info, c, m, have, alive, opens, dropped_vars, deprivatize, sorry, rename):
        t = info.text_bytes
        if getattr(c, 'short_kind', None) == 'aliasLR':
            node = self.g.cmd_node.get((m, c.index))
            if sorry or node in (rename or {}):
                txt = self._iff_alias(info, c, m, node, sorry, rename or {})
                if txt:
                    return [(c.start.byte, c.end.byte, txt)]
        edits = []
        cut = []                 # heads removed whole
        held = []                # `open private … in` heads: replaced or removed, no other edit inside
        for h in c.heads or []:
            hk = _head_kind(h)
            span = (h['start'], h['end'])
            ids = [i for i in c.idents or [] if span[0] <= i['start'] < span[1]]
            if hk in ('omit', 'include'):
                refs = [i for i in ids if i['role'] in ('ref', 'binder')]
                bad = [i for i in refs if _names_dropped(i['name'], dropped_vars) or
                       self._gone(i['name'], c, m, have, opens, idn=i)]
                if refs and len(bad) == len(refs):
                    cut.append(span)
                elif bad:
                    # `omit [IsOpenImmersion i] in` with `i` gone loses the whole binder (q857)
                    cuts, empty = _binder_cut_edits(t, span[0], span[1], bad)
                    if empty:
                        cut.append(span)
                    else:
                        edits += cuts
            elif hk == 'open':
                r = self._open(info, c, m, alive, span)
                if r is None:
                    cut.append(span)
                else:
                    edits += r + self._hiding_edits(info, c, m, have, rename, span=span, drop_gone=False)
            elif hk == 'openPrivate':
                # `open private x from Solutions.F.M in <decl>` names a port module as the command form
                # does ("unknown module", q684; q685 pilot 2026-12-26): the head becomes that form's
                # aliases, each `… in`, or goes (the carved file holds x itself)
                alias = self._private_aliases(t[span[0]:span[1]].decode('utf-8'), have)
                if alias:
                    edits.append((span[0], span[1], ''.join(a + ' in\n' for a in alias.split('\n'))))
                else:
                    cut.append(span)
                held.append(span)
            elif hk == 'attribute':
                # `attribute [local irreducible] X in <decl>` with X not in the file ("Unknown constant"): the
                # head loses X, or goes when it names nothing else; the declaration and its other heads stay
                a = _attribute_list_end(t, span[0], span[1])
                refs = [i for i in ids if i['role'] == 'ref' and i['start'] >= a]
                bad = [i for i in refs if self._gone(i['name'], c, m, have, opens, idn=i)]
                self._left_out(m, c, bad)
                if refs and len(bad) == len(refs):
                    cut.append(span)
                else:
                    edits += [(i['start'], _skip_ws(t, i['end']), '') for i in bad]
        edits = [e for e in edits if not any(a <= e[0] < b for a, b in cut)]
        edits += [(a, b, '') for a, b in cut]
        if deprivatize and c.private:
            edits.append((c.private['start'], _skip_ws(t, c.private['end']), ''))
        if sorry:
            if c.doc:
                edits.append((c.doc['start'], _skip_ws(t, c.doc['end']), ''))
            if c.private:
                edits.append((c.private['start'], _skip_ws(t, c.private['end']), ''))
            if c.value_start is None:
                raise CarveError('%s: no value to replace by sorry (line %d)' % (m, c.start.line))
            edits.append((c.value_start.byte, c.end.byte, ':= by\n  sorry'))
        body_end = c.value_start.byte if sorry and c.value_start else c.end.byte
        names = [e for e in self._rename_edits(info, c, m, opens, rename) if e[0] < body_end]
        names += self._pin_edits(info, c, m, have, opens, body_end, {e[0] for e in edits + names})
        edits += [e for e in names if not any(a <= e[0] < b for a, b in held)]
        return edits

    def _seen_at(self, n, m, c):
        """Could command c of module m name constant n? A constant of the same module counts only
        when declared before c: KernelEllipsoid's `BlockCount` comes after the commands that meant
        MemoryPrecision.BlockCount, and treating the module as seen whole left them unpinned, so a
        file that also has the later one read it (MemoryPrecision, 2026-10-25)."""
        g = self.g
        if not g.visible(n, m):
            return False
        x = g.consts[n]
        r = x.get('r')
        if x['m'] == m and r and not n.startswith('_private.') and (r[0], r[1]) >= (c.start.line, c.start.col):
            return False
        return True

    def _alias_captures(self, htxt, orig, ns, opens, m, have):
        """Would the text, which meant constant orig in module m, read an alias of an `export` that m never saw, in
        a file that has what it exports? Such an alias is no declaration, so `lean_hits` does not know it (q902
        2026-12-27: `export GetsRules (rows hub …)` in namespace Gen.Gets of a later module took `unfold rows`
        from Gen.rows, and `hub J` from T.hub, in every lemma of that namespace carved beside it)."""
        g = self.g
        alias = getattr(g, 'export_alias', None)
        if not alias:
            return False
        for full in {join(p, htxt) for p in prefixes(ns)} | {join(o, htxt) for o in opens}:
            for ek, targets in alias.get(full, ()):
                em = g.nodes[ek].module
                if em != m and not g.sees(m, em) and pubname(orig) not in targets and any(x in have for x in targets):
                    return True
        return False

    def _library_captures(self, htxt, orig, ns, opens, info, c):
        """Would the text, which meant project constant orig, read a library constant too, or first, in a file
        that imports more of the library than orig's module did? (`g.library_names`, set by the gen step: every
        library name whose last component some project name has. q902 2026-12-27: `translate` under `open Space`
        meant Space.translate; beside a module that imports Mathlib's root `translate`: "Ambiguous term".)"""
        lib = getattr(self.g, 'library_names', None)
        if not lib:
            return False
        for p in prefixes(ns)[:-1]:                       # as Lean reads it: the innermost namespace first
            full = join(p, htxt)
            if full == pubname(orig):
                return False
            if full in lib:
                return True
        # an `open` names a library namespace as written, or under the namespace it stands in
        said = [(oc, i['name']) for _, cs in c.context for oc in (info.commands[x] for x in cs) if oc.short_kind == 'open'
                for i in oc.idents or () if i['role'] == 'open'] + [(c, i['name']) for i in c.idents or () if i['role'] == 'open']
        spaces = set(opens) | {join(p, n) for oc, n in said for p in prefixes(oc.namespace)}
        return any(x in lib and x != pubname(orig) for x in {htxt} | {join(o, htxt) for o in spaces})

    def _pin_edits(self, info, c, m, have, opens, body_end, taken):
        """A reference that meant one declaration in its module but would read ambiguously or
        differently in the carved file, where modules the original never imported sit side by
        side, is written in full (Hecke 7/8 B027: `PrimeIdeal` under `open ProbePhysical
        HeckeInverseAmplification`; a piece: `sourceRowSeries` in namespace ProbePhysical meant the
        opened ProbeEuler's, before a later module declared ProbePhysical.sourceRowSeries)."""
        g = self.g
        # names are read from the declaration's namespace: `def Poly.finite` opens `Poly` (q135)
        ns = decl_ns(c)
        # nor can a command's text name the declarations it declares, which do not exist yet there
        # (CarveDev.Fields: `theorem Outer.cp … : cp …` reads `CD.cp`, never itself)
        own = set(c.names or ())
        binders = {i['name'] for i in c.idents or [] if i['role'] == 'binder'}
        out = []
        for i in c.idents or []:
            tok = i['name']
            if i['role'] != 'ref' or i['start'] >= body_end or tok.startswith('_root_.') or \
                    any(i['start'] <= a < i['end'] for a in taken) or _tactic_binder_name(info, i) or \
                    _included_variable(info, i):
                continue
            r = g.reading(info, c, i)
            if r is not None:
                # Lean's own reading: the constant the name part denotes. Write it in full when the
                # carved file, where modules the original never imported sit side by side, would
                # read that text as some other project declaration (a library constant included:
                # a project `CD.Finset.foo` in the file would capture `Finset.foo`)
                if len(r.head) != 1 or r.field or r.binder or is_field(info, i) or \
                        r.head[0] in self.rename or \
                        (_alternative_name(info, i) and not _match_pattern_head(info, i)):
                    continue      # a field, a declared name, a case name (`| zero =>`): not a reference
                orig = r.head[0]
                a, b = r.span
                if a < i['start'] or info.text_bytes[a:b].startswith(b'.'):
                    continue                       # a dot-identifier: resolved by its expected type
                htxt = info.text_bytes[a:b].decode('utf-8')
                if orig.startswith('_private.'):
                    pub = pubname(orig)
                    if orig not in own and pubname(orig) not in own and ('.' + pub).endswith('.' + htxt) and pub in have and self._captured(htxt, pub, ns, opens):
                        out.append((a, b, '_root_.' + pub))
                    continue
                if orig and (orig == htxt or orig.endswith('.' + htxt)) and self._alias_captures(htxt, orig, ns, opens, m, have):
                    out.append((a, b, '_root_.' + pubname(orig)))
                    continue
                if not g.is_project(orig):
                    # a library constant: pinned only when a project declaration the module did not
                    # see would capture the text in the carved file (oaiq-096: project `norm_nonneg`
                    # over Mathlib's); a local or an unresolvable name is left alone. The text may be
                    # a suffix of the name, reached by an export or an `open` (`some` is
                    # `Option.some`; q135 VertexCover)
                    if not orig or not (orig == htxt or orig.endswith('.' + htxt)):
                        continue
                    if orig.rpartition('.')[0].endswith('Config'):
                        continue      # `decide +kernel`: a tactic's option is written by its bare name (q900)
                    now, k2 = g.lean_hits(htxt, ns, opens, lambda n: pubname(n) in have and n not in own)
                    if k2 or not now:
                        continue
                    src, k = g.lean_hits(htxt, ns, opens, lambda n: self._seen_at(n, m, c))
                    if k == 0 and {pubname(n) for n in src} == {pubname(n) for n in now}:
                        continue
                    out.append((a, b, '_root_.' + orig))
                    continue
                if (orig == htxt or orig.endswith('.' + htxt)) and self._library_captures(htxt, orig, ns, opens, info, c):
                    out.append((a, b, '_root_.' + pubname(orig)))
                    continue
                now, k2 = g.lean_hits(htxt, ns, opens, lambda n: pubname(n) in have and n not in own)
                if k2 or not now or {pubname(n) for n in now} == {pubname(orig)}:
                    continue
                # the same candidates the original module saw: Lean chose among them there and
                # will choose the same way here (PermanentBorder: `Plane` read both
                # FrobeniusPlane.Plane and another, in the port too)
                src, k = g.lean_hits(htxt, ns, opens, lambda n: self._seen_at(n, m, c))
                if k == 0 and {pubname(n) for n in src} == {pubname(n) for n in now}:
                    continue
                out.append((a, b, '_root_.' + pubname(orig)))
                continue
            if tok.split('.')[0] in binders or \
                    (_alternative_name(info, i) and not _match_pattern_head(info, i)):
                continue                           # a case name is no reference here either (OAIQ895SHA644)
            src, k = g.lean_hits(tok, ns, opens, lambda n: self._seen_at(n, m, c))
            if len(src) != 1 or k:
                continue
            now, k2 = g.lean_hits(tok, ns, opens, lambda n: pubname(n) in have and n not in own)
            if (k2 == 0 and now and {pubname(n) for n in now} != {pubname(src[0])}) or \
                    self._alias_captures(tok, src[0], ns, opens, m, have) or \
                    self._library_captures(tok, src[0], ns, opens, info, c):
                out.append((i['start'], i['end'], '_root_.' + pubname(src[0])))
        return out


# ================================================================ generated files

def header(g, mods, bundles=(), thms=(), collapse_mathlib=True, extra=()):
    """The import block: the modules' non-project imports (all of Mathlib as `import Mathlib`
    with collapse_mathlib), then the Definitions bundles, then the Theorems statements."""
    ext = g.ext_imports(mods) + [x for x in extra if x]
    if collapse_mathlib and any(x == 'Mathlib' or x.startswith('Mathlib.') for x in ext):
        ext = ['Mathlib'] + [x for x in ext if not (x == 'Mathlib' or x.startswith('Mathlib.'))]
    ext = list(dict.fromkeys(x for x in ext if not x.startswith(('Definitions.', 'Theorems.')))) + \
        sorted({x for x in ext if x.startswith('Definitions.')}) + \
        ['Definitions.Def_' + b for b in bundles] + \
        sorted({x for x in ext if x.startswith('Theorems.')}) + \
        ['Theorems.Thm_' + slug(n) for n in sorted(thms)]
    return ''.join('import %s\n' % x for x in dict.fromkeys(ext))


def mark_stated(g, names):
    """Forced statements this carve states and leaves Open: a top-down cut publishes each as a leaf and
    carves its proof at a later level, so the graph forgets the proof's dependencies (deps := what the
    statement needs, `sig`, and the notations in force). The plan then puts nothing of the proof in a
    bundle or a piece, where otherwise a forced source lemma's whole proof is carved below it (GRH
    level 3, 2026-11-27: four forced lemmas planned 380 bundles, the rest of the tree)."""
    for n in names:
        k = g.owner.get(n, n)
        if k not in g.nodes:
            raise CarveError('unknown stated declaration %s' % n)
        nd = g.nodes[k]
        if not nd.theorem:
            raise CarveError('stated declaration %s is not a theorem' % n)
        g.__dict__.pop('_implicit', None)
        g.__dict__.pop('_needs_in_b', None)
        nd.deps = (set(nd.sig) | set(nd.ndeps)) - {k}
        nd.stated = True   # make_plan gives it a statement and no piece (q552: its proof may be `sorry`)
        nd.term = set(nd.tdeps)
        nd.sdeps = nd.sdeps & nd.sig
        nd.ideps = nd.ideps & nd.sig


def mark_repaired(g, names):
    """Treat these declarations as sorry-free: a post-carve patch supplies the proof the port
    stubbed (generate then refuses any bundle or piece that still contains `sorry`). `names` is a
    list, or {name: [declarations the patched proof uses]}: the graph read the stub, so it has none
    of the patched proof's dependencies (Erdős 3 v2: a piece kept
    `polynomialVectorMap_second_fderiv_bound` without `polynomialOperator_fderiv_norm_le`)."""
    extra = names if isinstance(names, dict) else {n: [] for n in names}
    for n, deps in extra.items():
        k = g.owner.get(n, n)
        if k not in g.nodes:
            raise CarveError('unknown repaired declaration %s' % n)
        g.nodes[k].sorry = False
        g.__dict__.pop('_implicit', None)
        g.__dict__.pop('_needs_in_b', None)
        for d in deps or ():
            o = g.owner.get(d)
            if o is None:
                raise CarveError('repaired declaration %s: unknown dependency %s' % (n, d))
            g.nodes[k].term.add(o)
            g.nodes[k].sdeps.add(o)
            g.nodes[k].deps.add(o)


def statement_name(plan, node):
    """The published name of a node: `<name><suffix>`, or the name itself for an external statement;
    for a node of `proves` ({node: published name}, config: a native development's theorem that proves
    a statement already published under another name) that published name.
    `statement_suffixes` ({node: suffix}, config) renames single statements, before the plan-wide
    `statement_suffix` (q151: live polymorphic statements published again at `Type` as `<name>_m`)."""
    proves = plan.get('proves') or {}
    if node in proves:
        return proves[node]
    if node in plan.get('external', ()):
        return pubname(node)
    one = (plan.get('statement_suffixes') or {}).get(node, '')
    name = pubname(node)
    # the statement's module is named after it, and Lean refuses `?` and `!` in a module name ("not portable",
    # q888 `absDegree?_flag`); only the last component is renamed (_stmt_renames)
    head, dot, last = name.rpartition('.')
    name = head + dot + last.replace('?', 'Q').replace('!', 'E')
    return name + one + (plan.get('statement_suffix') or '')


def _stmt_renames(g, plan, nodes):
    """{node: new short name} for the suffix rename of these nodes."""
    return {n: statement_name(plan, n).rsplit('.', 1)[-1] for n in nodes
            if statement_name(plan, n) != pubname(n)}


def _ext_imports(g, plan, keys, statement_only=False):
    """Modules of the external definitions these declarations (or their statements) use; with
    `statement_only` (a stub, whose proof is `sorry`) only what their statements use."""
    ext = plan.get('external_defs') or {}
    if not ext:
        return []
    return sorted({ext[d] for k in keys
                   for d in g.nodes[k].sig | (set() if statement_only else g.nodes[k].deps)
                   if d in ext})


def _bundle_have(g, plan, names):
    """The nodes the bundles `names` and what they import declare: their plan nodes, less the local
    instances their text lost (`absent_instances`, set by `generate`)."""
    pos, bimp, _ = _plan_index(plan)
    cl = _bundle_closure(bimp, [pos[n] for n in names])
    absent = plan.get('absent_instances') or {}
    return {k for i in cl for k in plan['bundles'][i]['nodes']
            if k not in absent.get(plan['bundles'][i]['name'], ())}


def absent_instances(g, plan, name, text):
    """The local instance nodes of bundle `name` that its text does not declare: a repair cut the
    command (p2mlib.repair takes a `local instance` for a context command), so a file importing the
    bundle must emit the command again, not `attribute [local instance]` a constant no file declares
    (Lech oaiq-032, Def_OAIQ032L039:289: `scalarComm_p6`, cut from L026)."""
    b = next(x for x in plan['bundles'] if x['name'] == name)
    ren = dict(g.collision_renames())
    inst_names = getattr(g, 'instance_names', None) or {}
    body = strip(text)
    out = set()
    for k in b['nodes']:
        nd = g.nodes.get(k)
        # the command, not nd.instance: DeclGraph reads the environment, where a local instance is
        # no instance once its section ends
        if nd is None or not _local_instance(g.infos[nd.module], g.infos[nd.module].commands[nd.cmd])[0]:
            continue
        short = instance_ref(k, inst_names, ren).rsplit('.', 1)[-1]
        if not re.search(r'\binstance\s+' + re.escape(short) + r"(?![\w'.!?])", body):
            out.add(k)
    return out


def _global_notations(g, m):
    """The commands of module m declaring a global (not local, not scoped) notation."""
    cache = g.__dict__.setdefault('_global_nota', {})
    if m not in cache:
        info = g.infos[m]
        cache[m] = [c for c in info.commands if c.short_kind in NOTATION and (m, c.index) not in g._scoped_cmds
                    and not _is_local(leanedit.text(info, c.index))]
    return cache[m]


def _carried_notations(g, plan, bundles, statements=()):
    """{(module, command index)}: the global and scoped notations that the bundles a file imports (`bundles`,
    those of the statements it imports, and whatever they import) declare. Their tokens are not gone (q895: a
    `variable` written with an imported scoped one was dropped). The file must not declare them
    again: with the notation in force twice, a use elaborates both ways, "Ambiguous term … Possible
    interpretations" (q888 Def_OAIQ888YS011: Yamabe's `infixr:80 " |>+ " => concatPath`, whose module
    was split over bundles 002 and 011). A bundle holding part of the module keeps the notation unless
    it names a declaration out of the bundle's reach (`Carver._drops`), or a bundle it imports has it,
    and that one is in the closure too."""
    pos, bimp, _ = _plan_index(plan)
    names = list(bundles)
    for st in statements:
        names += plan['stubs'][st]['bundles']
    out = set()
    cache = g.__dict__.setdefault('_nota_kept', {})
    for i in _bundle_closure(bimp, [pos[n] for n in names]):
        b = plan['bundles'][i]
        # a scoped one is a node of its own: the bundle holding the node declares it
        out |= {(g.nodes[k].module, g.nodes[k].cmd) for k in b['nodes'] if k in g.scoped}
        mods = {g.nodes[k].module for k in b['nodes'] if k in g.nodes}
        mods = {m for m in mods if _global_notations(g, m)}
        if not mods:
            continue
        key = (b['name'], frozenset(b['nodes']), tuple(b['imports']), tuple(b.get('statements', ())))
        if key not in cache:
            cv = Carver(g)
            cv.external = set(plan.get('external_defs') or ())
            have = _bundle_reach(g, plan, b)
            cache[key] = {(m, c.index) for m in mods for c in _global_notations(g, m)
                          if not cv.gone_refs(m, c, have)}
        out |= cache[key]
    return out


def _bundle_reach(g, plan, b):
    """Every public name bundle b's file declares or imports."""
    keep, sts = set(b['nodes']), list(b.get('statements', ()))
    avail = _bundle_have(g, plan, b['imports']) | set(sts)
    avail |= _ext_have(g, plan, _ext_imports(g, plan, keep), b['imports'], sts)
    for st in sts:
        avail |= _bundle_have(g, plan, plan['stubs'][st]['bundles'])
    return g.have_names(keep | avail)


def _ext_have(g, plan, own, bundles=(), statements=()):
    """The external definitions a file can name: those of the external bundles it imports itself
    (`own`, its `_ext_imports`) or through a bundle or statement it imports. Not every
    external definition: a file that does not import Def_OAIStdSimplexCompat cannot name its
    instances, and hiding them there was "Unknown constant" (Eilenberg–Ganea 2026-10-24)."""
    ext = plan.get('external_defs') or {}
    if not ext:
        return set()
    pos, bimp, _ = _plan_index(plan)
    mods = set(own)
    seen_b, seen_s = set(), set()
    todo_b, todo_s = list(bundles), list(statements)
    while todo_b or todo_s:
        if todo_s:
            st = todo_s.pop()
            if st in seen_s:
                continue
            seen_s.add(st)
            mods.update(_ext_imports(g, plan, [st], statement_only=True))
            todo_b.extend(plan['stubs'].get(st, {}).get('bundles', ()))
            continue
        name = todo_b.pop()
        if name in seen_b or name not in pos:
            continue
        seen_b.add(name)
        b = plan['bundles'][pos[name]]
        mods.update(_ext_imports(g, plan, b['nodes']))
        todo_b.extend(b['imports'])
        todo_s.extend(b.get('statements', ()))
    return {d for d, mod in ext.items() if mod in mods}


def _plan_file_refs(g, plan):
    """{node: the files of the plan whose kept declarations name it}: ('bundle', name), ('piece', node),
    ('stub', node). A declaration naming a lifted proof `x._proof_N` (a value the aux-lemma cache reused, an
    `attribute [...] x._proof_N` or `open private x._proof_N … in` it carries) names x: the graph's
    dependencies already map such auxiliaries to their owner. Cached on the graph for the plan."""
    key = id(plan)
    got = getattr(g, '_plan_file_refs', None)
    if got is not None and got[0] == key and got[1] is plan:
        return got[2]
    refs = collections.defaultdict(set)
    files = [(('bundle', b['name']), b['nodes']) for b in plan['bundles']]
    files += [(('piece', n), p['keep']) for n, p in (plan.get('pieces') or {}).items()]
    files += [(('stub', n), [n]) for n in (plan.get('stubs') or {})]
    for f, ks in files:
        for k in ks:
            nd = g.nodes.get(k)
            if nd is None:
                continue
            for d in nd.deps | nd.sig:
                if d != k:
                    refs[d].add(f)
            if f[0] == 'stub':
                refs[k].add(f)
    g._plan_file_refs = (key, plan, refs)
    return refs


def private_theorems_kept(g, plan, b):
    """The private theorems bundle b keeps `private` under config `keep_private_theorems` (q685
    2026-12-26): Lean's export walks the statement of every public theorem of a module twice
    (LibrarySuggestions: SymbolFrequency, SineQuaNon; private and internal names are skipped), and one
    junction theorem with a huge statement, deprivatized in a bundle, held Packet10's olean for over 20
    minutes. Kept private: a private theorem that no other file of the plan names (another bundle, a
    piece, a statement; naming its lifted proofs counts), named in its bundle only by declarations of its
    own module (they named it as a private name already; another module did so through `open private`),
    with no attribute on its declaration, tagged by no `attribute` command of another module, and not an
    instance. An `attribute [...] x._proof_N` command of x's own module goes with x's part (it names x), so the
    tag of a lifted proof in x's own module does not deprivatize x. Lean makes the copy of a private theorem private, so
    x whose copy (`attribute [to_additive C] x`) another file or another module's declaration names is deprivatized with
    it. Anything else is deprivatized, as without the option."""
    keep = set(b['nodes'])
    refs = _plan_file_refs(g, plan)
    me = ('bundle', b['name'])
    users = collections.defaultdict(set)
    for j in keep:
        nd = g.nodes[j]
        for d in nd.deps | nd.sig:
            if d in keep and d != j:
                users[d].add(nd.module)
    copies = collections.defaultdict(set)        # theorem -> its copies by an attribute line, in this bundle
    for c in set((getattr(g, 'copies', None) or {}).values()) & keep:
        for x in copy_sources(g, c):
            copies[x].add(c)
    out = set()
    for k in sorted(keep):
        nd = g.nodes[k]
        if not (nd.private and nd.theorem) or nd.instance or g.infos[nd.module].commands[nd.cmd].attrs:
            continue
        if any(refs.get(c, set()) - {me} or users[c] - {nd.module} for c in copies.get(k, ())):
            continue
        # named outside its bundle (another bundle, a piece, a statement); named in it by another module's
        # declaration (through `open private`); or tagged by another module's `attribute` command, wherever that
        # lands. An `attribute [...] k._proof_N` line of k's own module goes with k's part (it names k): harmless
        if refs.get(k, set()) - {me} or users[k] - {nd.module} or \
                getattr(g, 'attribute_modules', {}).get(k, set()) - {nd.module}:
            continue
        out.add(k)
    return out


def hide_private(g, plan, frozen_text=None, on=True):
    """Make every file generated from graph g use the names of `hidden_renames` (`on`), or the plain ones."""
    g.hidden_names = hidden_renames(g, plan, frozen_text) if on else {}
    frozen = set(plan.get('frozen') or ())
    g.kept_private = {k for b in plan['bundles'] if b['name'] not in frozen for k in private_theorems_kept(g, plan, b)} if on else set()
    g._collision_renames = dict(collision_renames(g), **g.hidden_names)


def _unread_uses(g, keys):
    """Those of the declarations `keys` that a module naming them may name by a token Lean recorded nothing for (a notation's
    body, the text a macro takes): a token with the same last name part, in a notation of a module with a declaration that
    depends on them, or in that declaration's own command."""
    short = collections.defaultdict(set)
    for k in keys:
        for n in g.nodes[k].names:
            if not AUX_COMPONENT.fullmatch(n.rsplit('.', 1)[-1]):
                short[pubname(n).rsplit('.', 1)[-1]].add(k)
    users = collections.defaultdict(set)              # module -> (command, declaration of keys it depends on)
    for n in g.nodes.values():
        for d in (n.deps | n.sig) & keys:
            users[n.module].add((n.cmd, d))
    out = set()
    for m, us in users.items():
        info = g.infos[m]
        here = {d for _, d in us}
        own = collections.defaultdict(set)
        for i, d in us:
            own[i].add(d)
        for c in info.commands:
            may = here if c.short_kind in NOTATION else own.get(c.index)
            if not may:
                continue
            for i in c.idents or []:
                if i['role'] in ('ref', 'dot'):
                    hit = short.get(i['name'].rsplit('.', 1)[-1], set()) & may
                    if hit and not hit <= out and g.reading(info, c, i) is None:
                        out |= hit
    return out


def hidden_renames(g, plan, frozen_text=None):
    """{env name: new short name} for config `keep_private_theorems`: every private theorem of a bundle that must lose
    `private` there (private_theorems_kept leaves it out), and every private copy an attribute makes of a theorem
    (`to_additive C`), gets a last name part that starts with `_`. Lean's export passes over such a name as it
    does over a private one (`Name.isInternalDetail`), and never walks the statement (q685 2026-12-29: the junction
    `goalAtIssuer'`, public because its copy has a bundle of its own, was stopped after 1844 s). Not renamed: a published
    statement (its name is the published one), an instance, a name that starts with `_` already. A published
    (frozen) bundle's text decides for its own theorems. Nor a theorem that a text may name where Lean records nothing
    (_unread_uses): the text could not be changed with certainty. The new names are the same in every file of the plan, and
    `g.collision_renames()` holds them once `generate` runs."""
    base = collision_renames(g)
    stated = set(plan.get('stubs') or {}) | set(plan.get('nodes') or ())
    copied = {k for k in g.copies.values() if any(g.nodes[t].theorem for t in copy_sources(g, k) if t in g.nodes)} \
        if getattr(g, 'copies', None) else set()
    frozen = set(plan.get('frozen') or ()) & set(frozen_text or ())
    guessed = _unread_uses(g, {k for b in plan['bundles'] if b['name'] not in frozen for k in b['nodes']
                               if g.nodes[k].private and (g.nodes[k].theorem or k in copied)})
    out, taken = {}, set()
    for b in plan['bundles']:
        kept = None if b['name'] in frozen else private_theorems_kept(g, plan, b)
        text = strip(frozen_text[b['name']]) if b['name'] in frozen else ''
        for k in sorted(b['nodes']):
            nd = g.nodes[k]
            if not nd.private or nd.instance or k in stated or not (nd.theorem or k in copied) or \
                    (kept is not None and (k in kept or k in guessed or k in copied and copy_sources(g, k) <= kept)):
                continue              # the copy of a theorem that stays private is private
            # k and what an attribute on its declaration makes of it (`@[to_additive C] private theorem k`)
            made = {x[2] for x in g.infos[nd.module].commands[nd.cmd].resolved or () if len(x) > 3 and x[3] == 'b'}
            for n in [k] + sorted(x for x in nd.names if x != k and x in made and x.startswith('_private.')):
                head, dot, last = pubname(n).rpartition('.')
                last = base.get(n, last)
                if last.startswith(('_', '«')):
                    continue
                new = '_' + last
                if kept is None:
                    if re.search(r"(?<![\w'])%s(?![\w'])" % re.escape(new), text):
                        out[n] = new
                    continue
                i = 0
                while head + dot + new in g.pub or head + dot + new in taken:
                    i += 1
                    new = '_%s_h%d' % (last, i)
                taken.add(head + dot + new)
                out[n] = new
    return out


def gen_bundle(g, plan, name, collapse_mathlib=True, keep_private_theorems=False):
    """Bundle `name`'s file. `keep_private_theorems` (config, off by default): `private_theorems_kept`."""
    b = next(x for x in plan['bundles'] if x['name'] == name)
    keep = set(b['nodes'])
    bad = sorted(k for k in keep if g.nodes[k].sorry)
    if bad:
        raise CarveError('bundle %s would contain sorry: %s (repair the port first)' % (name, bad))
    sts = list(b.get('statements', ()))
    ren = dict(g.collision_renames())
    ren.update(_stmt_renames(g, plan, sts))
    body = Carver(g).carve(keep, _bundle_reach(g, plan, b), deprivatize=True, rename=ren,
                         external=plan.get('external_defs') or (),
                         carried=_carried_notations(g, plan, b['imports'], sts),
                         keep_private=private_theorems_kept(g, plan, b) if keep_private_theorems else ())
    hdr = header(g, {g.nodes[k].module for k in keep}, b['imports'],
                 [statement_name(plan, st) for st in sts], collapse_mathlib,
                 extra=_ext_imports(g, plan, keep))
    return hdr + '\n' + body.rstrip('\n') + '\n'


def gen_stub(g, plan, node, collapse_mathlib=True):
    bs = plan['stubs'][node]['bundles']
    avail = _bundle_have(g, plan, bs)
    avail |= _ext_have(g, plan, _ext_imports(g, plan, [node], statement_only=True), bs)
    ren = dict(g.collision_renames())
    ren.update(_stmt_renames(g, plan, [node]))
    body = Carver(g).carve({node}, g.have_names({node} | avail), sorry={node}, rename=ren,
                         external=plan.get('external_defs') or (),
                         carried=_carried_notations(g, plan, bs))
    # no comments: a statement's formal_statement freezes at publish and api.call refuses one
    # carrying a comment (the `-- module` markers, OpenAI's comments in kept context lines)
    body = re.sub(r'\n\s*\n(\s*\n)+', '\n\n', '\n'.join(l.rstrip() for l in strip(body).split('\n')))
    hdr = header(g, {g.nodes[node].module}, bs, (), collapse_mathlib,
                 extra=_ext_imports(g, plan, [node], statement_only=True))
    return hdr + '\n' + body.strip('\n') + '\n'


def piece_target(plan, node):
    """The full name a piece gives its own proof of `node`: `<published name>_oai` (the verifier's
    environment declares `<published name>`), or, for a node of `proves`, the node's own name: it
    differs from the published one already, so nothing is renamed."""
    if node in (plan.get('proves') or {}):
        return pubname(node)
    return statement_name(plan, node) + '_oai'


STATEMENT_SUFFIX = '_Statement'


def _type_colon(text, i):
    """The index of the first `:` at bracket depth 0 at or after i (the colon between a declaration's
    binders and its type), or -1."""
    depth = 0
    pairs = {'(': 1, '[': 1, '{': 1, '⦃': 1, '⟨': 1, ')': -1, ']': -1, '}': -1, '⦄': -1, '⟩': -1}
    while i < len(text):
        ch = text[i]
        if ch in pairs:
            depth += pairs[ch]
        elif ch == ':' and depth == 0 and text[i + 1:i + 2] != '=':
            return i
        i += 1
    return -1


def target_statement_block(stub_text, name):
    """(import lines, block) from the published statement module of `name` (imports, context,
    `theorem name binders : type := by sorry`): the block is the module's text without its imports,
    the theorem turned into `abbrev <name>_Statement binders : Prop := type`, in the same namespace
    and `open` context. `<name>_Statement args` is then, by unfolding a reducible definition, what
    `type_of% (name args)` is."""
    lines = stub_text.split('\n')
    imports = [l.split()[1] for l in lines if l.startswith('import ') and len(l.split()) > 1]
    body = '\n'.join(l for l in lines if not l.startswith('import ')).strip('\n') + '\n'
    last = name.rsplit('.', 1)[-1]
    m = re.search(r"(?m)^([ \t]*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?)(theorem|lemma)(\s+)((?:[\w'.]*\.)?%s)(\.\{[^}]*\})?(?![\w'.])"
                  % re.escape(last), body)
    if not m:
        raise CarveError('the published statement of %s declares no theorem `%s`' % (name, last))
    c = _type_colon(body, m.end())
    k = body.rfind('sorry')
    j = body.rfind(':=', 0, k if k >= 0 else len(body))
    if c < 0 or k < 0 or j < c or not re.fullmatch(r':=\s*(?:by\s+)?', body[j:k]):
        raise CarveError('the published statement of %s is not `theorem … : type := by sorry`' % name)
    block = (body[:m.start(2)] + 'abbrev' + m.group(3) + m.group(4) + STATEMENT_SUFFIX + (m.group(5) or '')
             + body[m.end():c] + ': Prop :=\n  ' + body[c + 1:j].strip() + body[k + len('sorry'):])
    return imports, block


def inline_target_statement(text, name, stub_text):
    """A piece's text made free of its own published target `name` (config `proves`: the development's
    theorem is stated as `type_of% (name args)`, so the piece imported the statement it proves, which
    the verifier does not have in scope and the platform would record as the target resting on itself;
    Artin KP 2026-11-16). The import of the target's module goes; its statement comes in as the
    reducible definition `<name>_Statement` (target_statement_block), after the imports, with the
    bundle imports it needs; each `type_of% (name args)` becomes `(<name>_Statement args)`.
    Refuses a text that names the target in any other way (a proof that calls it would rest on
    itself)."""
    last = name.rsplit('.', 1)[-1]
    mod = 'Theorems.Thm_' + slug(name)
    if not re.search(r'(?m)^import %s[ \t]*$' % re.escape(mod), text):
        return text
    imports, block = target_statement_block(stub_text, name)
    if has_name(text, last + STATEMENT_SUFFIX):
        raise CarveError('the piece already names `%s%s`' % (last, STATEMENT_SUFFIX))
    use = re.compile(r"type_of%%\s*\(\s*(@?(?:[\w'.]*\.)?%s)(?![\w'.])" % re.escape(last))
    text, n = use.subn(lambda mt: '(' + mt.group(1) + STATEMENT_SUFFIX, text)
    left = [l.strip() for l in strip(text).split('\n')
            if re.search(r"(?<![\w'])%s(?![\w'])" % re.escape(last), l) and not l.startswith('import ')]
    if left or not n:
        raise CarveError(
            'the piece names its own published target %s other than as `type_of%% (%s …)`%s: a proof of a '
            'statement cannot import it. Restate the theorem with the statement written out (and rebuild '
            'before `graph`), or keep what uses the target inside this piece in `type_of%%` form'
            % (name, last, ' (%s)' % left[0][:120] if left else ''))
    head = [l for l in text.split('\n') if l.startswith('import ')]
    have = {l.split()[1] for l in head if len(l.split()) > 1}
    keep = [l for l in head if l.split()[1:2] != [mod]]
    extra = ['import ' + x for x in imports if x not in have and x != 'Init']
    end = text.index(head[-1]) + len(head[-1]) + 1
    rest = '\n'.join(l for l in text[:end].split('\n') if not l.startswith('import ')).strip('\n')
    return ('\n'.join(keep + extra) + '\n' + (rest + '\n' if rest else '') + '\n' + block.rstrip('\n')
            + '\n' + text[end:])


def has_name(text, x):
    return re.search(r"(?<![\w'.])%s(?![\w'])" % re.escape(x), text) is not None


def solution_tail(g, node, plan=None, mono=False):
    nd = g.nodes[node]
    lv = '.{%s}' % ', '.join(nd.univ) if nd.univ and not mono else ''
    full = piece_target(plan, node) if plan else pubname(node) + '_oai'
    return 'theorem solution%s : type_of%% @%s%s := @%s%s\n' % (lv, full, lv, full, lv)


def proves_problems(g, plan):
    """Problems of a plan with `proves` ({node: published name}): the published target is an
    external theorem that the development names only to state its own theorem (`type_of%`), so
    everything resting on it must stay inside the piece that proves it. A statement, bundle or other
    piece using it would import the target below the target's own proof (a cycle on the platform)."""
    out = []
    ext = plan.get('external_defs') or {}
    for node, name in sorted((plan.get('proves') or {}).items()):
        if node not in plan.get('external', ()) or node not in plan['pieces']:
            out.append('proves: %s must be a target listed in `external` (its statement %s is published already)'
                       % (node, name))
            continue
        if name == pubname(node):
            out.append('proves: %s is the published name itself; list it in `external` only' % node)
        tn = g.owner.get(name, name)
        if tn not in g.nodes:
            continue                      # the development never names the published statement
        if tn not in ext:
            out.append('proves: the published statement %s of %s is a node of the graph but not in '
                       '`external_theorems`' % (name, node))
        for b in plan['bundles']:
            for k in b['nodes']:
                if tn in g.nodes[k].deps:
                    out.append('proves: bundle %s holds %s, which uses the published target %s of %s'
                               % (b['name'], k, name, node))
        for n in plan['stubs']:
            if n != node and tn in g.nodes[n].sig and n not in plan.get('external', ()):
                out.append('proves: the statement of %s is written with the published target %s of %s; it must '
                           'stay inside that piece (config no_promote, and never forced)' % (n, name, node))
        for n, p in plan['pieces'].items():
            if n != node and any(tn in g.nodes[k].deps for k in p['keep'] if k in g.nodes):
                out.append('proves: the piece of %s keeps a declaration using the published target %s of %s, '
                           'so it would import the statement its own importer proves; keep what uses it out '
                           'of the plan\'s statements (config no_promote)' % (n, name, node))
    return out


def target_users(g, name):
    """The nodes that depend, through any chain, on the declaration `name` (reverse reachability)."""
    tn = g.owner.get(name, name)
    if tn not in g.nodes:
        return set()
    users = collections.defaultdict(set)
    for k, nd in g.nodes.items():
        for d in nd.deps:
            users[d].add(k)
    out, todo = set(), [tn]
    while todo:
        for u in users.get(todo.pop(), ()):
            if u not in out:
                out.add(u)
                todo.append(u)
    return out


def signature_defs(g, node, external=()):
    """The definitions (every node that is no theorem) a statement's signature needs: those its
    `sig` names and, through each definition's `deps`, the definitions those are built from.
    Declarations of `external` (published elsewhere) are left out and not walked."""
    out, todo = set(), list(g.nodes[node].sig)
    while todo:
        x = todo.pop()
        if x in out or x not in g.nodes or g.nodes[x].theorem or x in external or x == node:
            continue
        out.add(x)
        todo += list(g.nodes[x].deps)
    return out


def signature_view(g, node, external=()):
    """(text, definitions, theorems left out): a definitions-only reading view of a statement's
    signature closure, for a blind read-back (stage_auditor.py --carve-view). The carve's bundles
    hold the definitions with every theorem they rest on, megabytes of proofs no reader can take
    as context (Artin KP 2026-11-16: ten bundles, 1.95 MB; one statement's definitions are 1-79 KB).
    The text is those definitions carved from their modules in import order, each module a section
    with the namespace, `open` and `variable` lines its definitions sit under, headed by `import`
    lines of the source modules (so a probe can import the compiled originals). It is not a file to
    compile: the theorems the definitions use (proof fields, `Classical.choose` of an existence
    lemma) are not in it; their names are returned."""
    defs = signature_defs(g, node, external)
    thms = sorted({d for x in defs for d in g.nodes[x].deps
                   if d in g.nodes and g.nodes[d].theorem and d != node})
    if not defs:
        return '', [], thms
    body = Carver(g).carve(defs, g.have_names(set(g.nodes)), deprivatize=True, external=external)
    mods = g.topo({g.nodes[k].module for k in defs})
    return ''.join('import %s\n' % m for m in mods) + '\n' + body.rstrip('\n') + '\n', sorted(defs), thms


def monomorphize(text):
    """`text` with every universe a binder can bind made concrete: `Type*`, `Type _`, `Sort*`, `Sort _`,
    and `Type u` / `Sort u` for a universe `u` the text declares, all become `Type`; so a declared `u`
    is 0, or 1 where the text writes `Sort u`, and it is replaced by that number in explicit universe
    arguments (`P.{u, v}`) and in level expressions (`Type (max u v)`) too (q151)."""
    names = {u for l in re.findall(r'^[ \t]*universe[ \t]+([^\n]+)', text, re.M) for u in l.split()}
    val = {u: '1' if re.search(r'\bSort[ \t]+%s(?![\w\'.])' % re.escape(u), text) else '0' for u in names}
    pat = r'\b(?:Type|Sort)(?:\*|[ \t]+_(?![\w\'])%s)' % (
        r'|[ \t]+(?:%s)(?![\w\'.])' % '|'.join(map(re.escape, sorted(names))) if names else '')
    text = re.sub(pat, 'Type', text)
    if not names:
        return text
    word = re.compile(r"(?<![\w'.])(%s)(?![\w'.])" % '|'.join(map(re.escape, sorted(names))))

    def levels(m):
        return m.group(1) + word.sub(lambda w: val[w.group(1)], m.group(2)) + m.group(3)
    text = re.sub(r'(\.\{)([^{}\n]*)(\})', levels, text)
    return re.sub(r'(\b(?:Type|Sort)[ \t]*\()([^()\n]*)(\))', levels, text)


def gen_piece(g, plan, node, collapse_mathlib=True, mono=False, target_stub=None):
    """The node's piece: its keep set carved, OpenAI's own declaration of the node renamed
    `<name>_oai` (the verifier's environment already declares `<name>`; a same-named declaration
    that elaborates even slightly differently gives a locationless WA, Chowla 2026-10-08), and
    `theorem solution : type_of% @<name>_oai := @<name>_oai`. A node of `proves` keeps its own
    name (piece_target), and its piece never imports the statement it proves: `target_stub`, that
    statement's published module text, is inlined as a definition (inline_target_statement)."""
    p = plan['pieces'][node]
    keep = set(p['keep'])
    bad = sorted(k for k in keep if g.nodes[k].sorry)
    if bad:
        raise CarveError('piece %s would contain sorry: %s (repair the port first)' % (node, bad))
    avail = _bundle_have(g, plan, p['bundles']) | set(p['imports'])
    avail |= _ext_have(g, plan, _ext_imports(g, plan, keep), p['bundles'], p['imports'])
    for i in p['imports']:
        avail |= _bundle_have(g, plan, plan['stubs'][i]['bundles'])
    ren = dict(g.collision_renames())
    ren.update(_stmt_renames(g, plan, p['imports']))
    proves = (plan.get('proves') or {}).get(node)
    if not proves:
        ren[node] = statement_name(plan, node).rsplit('.', 1)[-1] + '_oai'
    body = Carver(g).carve(keep, g.have_names(keep | avail), rename=ren,
                         external=plan.get('external_defs') or (),
                         carried=_carried_notations(g, plan, p['bundles'], p['imports']))
    hdr = header(g, {g.nodes[k].module for k in keep}, p['bundles'],
                 [statement_name(plan, i) for i in p['imports']], collapse_mathlib,
                 extra=_ext_imports(g, plan, keep))
    txt = hdr + '\n' + body.rstrip('\n') + '\n\n' + solution_tail(g, node, plan, mono)
    if proves and re.search(r'(?m)^import Theorems\.Thm_%s[ \t]*$' % re.escape(slug(proves)), txt):
        if target_stub is None:
            raise CarveError('piece %s imports the statement it proves (%s), and gen was given no published '
                             'text of it to inline (the workspace\'s Theorems/Thm_%s.lean)' % (node, proves, slug(proves)))
        txt = inline_target_statement(txt, proves, target_stub)
    return monomorphize(txt) if mono else txt


_COMPILED_DECL = re.compile(r'(?m)^((?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected)[ \t]+)*)((?:def|abbrev|instance)\b)')


def noncomputable_definitions(text):
    """`text` with `noncomputable` on every `def`, `abbrev` and `instance` starting a line (config
    `noncomputable`). No proof runs the code Lean would compile for them, and where their types need
    heavy `whnf` the compiler dominates a file (q684, 2026-12-04: 442 s -> 142 s for one bundle).
    `noncomputable section` still compiles what it can."""
    return _COMPILED_DECL.sub(r'\1noncomputable \2', text)


def generate(g, plan, out, what=('bundles', 'stubs', 'pieces'), names=None, external=(),
             collapse_mathlib=True, patches=(), repairs=None, frozen_text=None, frozen_stubs=None,
             monomorphic=(), target_stubs=None, noncomputable=False, keep_private_theorems=False):
    """Write out/lib/Def_<bundle>.lean, out/lib/Thm_<slug>.lean (not for `external` nodes,
    published by someone else) and out/solutions/Sol_<slug>.lean. Returns {'files', 'sizes',
    'over_cap'} (files over prove2.me's 1 MiB cap), 'patches_unused', 'left_out', 'unreached', 'renamed'}.

    'left_out': [(file, module, line, name)], the targets that a wrapped attribute line (`set_option … in
    attribute [local irreducible] X`) lost in a file without them. 'unreached': the same for the names a file's
    kept commands still give although it lacks what they need (Lean stops there). 'renamed': [(name in the port,
    public name in the files)] of every declaration the files give another name.

    `patches`: [{'literal_old', 'literal_new'}] text replacements applied to every generated file.
    Proof fixes (a port's leftover `sorry`, a slow proof) go here, never into the port's source: the
    carver cuts modules by the command ranges recorded when the port was compiled, so a source edit
    corrupts every later carve of that module (Erdős 3, 2026-10-16).

    `repairs`: {file name: [cut]}, the cuts carve_measure recorded in work/repairs.json, applied
    after the patches, so a regenerated file is the one that was measured (and published);
    a cut that no longer matches is returned in 'stale_repairs' as (file name, cut).

    `monomorphic`: nodes whose statement and whole piece are written at universe 0 (`monomorphize`)
    with a `solution` that has no universe parameters (config `monomorphic`; q151: the verifier's CoeT
    fallback refuses universe-polymorphic statements with huge types, and a goal stated over `Type`
    never needs its intermediates polymorphic). List the pieces importing such a node too: a
    polymorphic declaration there cannot call it. Bundles keep their universes.

    `noncomputable`: mark every definition of the generated files (`noncomputable_definitions`);
    frozen files are written as published.

    `keep_private_theorems` (config, off by default): bundles keep `private` on the private theorems
    `private_theorems_kept` finds.

    `frozen_stubs`: {file name: text} of live statements, written the same way (a live statement
    cannot change).
    `frozen_text`: {bundle name: text} of published bundles. A published bundle is frozen, so its
    file is written exactly as published; when the generator (with patches and repairs) would
    write something else, the bundle is listed in 'frozen_drift' (Boone-Higman, 2026-10-24: a
    carve extending a published one regenerated its frozen bundles without their repair). A patch
    that matched a frozen file whose published text lacks it counts as used only where it applied
    to a file written from the generator; one that applied nowhere else is in 'patches_frozen'
    [(literal_old, file name)] (q128, 2026-10-30: a patch for a frozen bundle that stopped before it
    was live ran "cleanly", and no copy carried it)."""
    repairs, frozen_text = repairs or {}, frozen_text or {}
    frozen_stubs = frozen_stubs or {}
    stale, drift, frozen_hits, long_left = [], [], [], []
    os.makedirs(os.path.join(out, 'lib'), exist_ok=True)
    os.makedirs(os.path.join(out, 'solutions'), exist_ok=True)
    files = []
    left_out, unreached = [], []

    used = set()

    def fresh(txt_of, *a, **k):
        """The text of one file, with what its carving notes in g.left_out and g.unreached started anew."""
        g.left_out, g.unreached = set(), set()
        return txt_of(*a, **k)

    def put(path, txt, published=None):
        base = os.path.basename(path)
        if published is None:
            left_out.extend((base,) + x for x in sorted(g.left_out))
            unreached.extend((base,) + x for x in sorted(g.unreached))
        if published is None and getattr(g, 'library_hider', None):
            txt = g.library_hider(txt)
        for pt in patches:
            if pt['literal_old'] in txt:
                txt = txt.replace(pt['literal_old'], pt['literal_new'])
                old, new = pt['literal_old'], pt['literal_new']
                carried = noncomputable_definitions(new) if noncomputable else new   # added after the patches (q684)
                if published is None or old not in published or (new and old in new and
                                                                (new in published or carried in published)):
                    used.add(old)          # written, or the published copy carries it already
                else:
                    frozen_hits.append((old, base))
        if noncomputable:
            txt = noncomputable_definitions(txt)
        if base.startswith('Sol_') and published is None:
            txt = LC.flatten(txt)    # quadratic `let` chains (q895); bundles keep the text others have compiled
        if base.startswith(('Sol_', 'Thm_')) and published is None:
            txt = LC.flatten_conclusions(txt)    # the same in a statement's conclusion (q901)
        # q259: prove2.me's token scanner times out on very long lines; break them before the repairs, which
        # measure recorded from the file it compiled (this one), and never in a frozen file (written as published)
        wrapped, left = wrap_long_lines(txt)
        if published is None:
            txt = wrapped
            long_left.extend((base, n) for n in left)
        if repairs.get(base):
            txt, _, bad = RP.apply_cuts(txt, repairs[base])
            stale.extend((base, c) for c in bad)
        if published is not None:
            if txt != published and RP.apply_cuts(wrapped, repairs.get(base) or [])[0] != published:
                drift.append(base)       # a published copy that a hand publish line-broke is not drift
            txt = published
        elif len(txt.encode('utf-8')) > SIZE_CAP and base.startswith(('Thm_', 'Sol_')):
            # q151: a piece four folds made 1,091,190 bytes was 1,016,518 without OpenAI's comments
            txt = strip(txt)
        if os.path.basename(path).startswith(('Def_', 'Sol_')) and re.search(r'\bsorry\b', strip(txt)):
            raise CarveError('%s still contains sorry (a repaired declaration whose patch did not apply?)' % path)
        # what prove2.me's soundness guard refuses, found before publishing (WLTime 2026-10-23: a
        # bundle kept OpenAI's `def prelude`; the port renames it now, oaiport.guard_renames)
        bad = guard_problems(txt)
        if bad:
            raise CarveError('%s: the soundness guard would refuse %s; rename it in the port '
                             '(oaiport.guard_renames) or by a carve patch' % (path, guard_message(bad)))
        with open(path, 'w', encoding='utf-8') as f:
            f.write(txt)
        if len(txt.encode('utf-8')) > SIZE_CAP:          # said at once, not only when gen ends (q857: ~7 h later)
            print('OVER 1 MiB (gen goes on, and will fail): %s, %d bytes' % (path, os.path.getsize(path)), flush=True)
        files.append(path)
        return txt
    # what each bundle's text really declares: a later file activates only those local instances
    # and emits the others again (`absent_instances`); a bundle not written now is read as it stands
    # (published, or the earlier run's file). A caller that knows the losses of files it leaves out says them in the plan
    plan = dict(plan, absent_instances=dict(plan.get('absent_instances') or {}))
    # the names every file of this plan uses: a private theorem a bundle must make public is hidden from Lean's export
    hide_private(g, plan, frozen_text, keep_private_theorems)
    real_imports = {}
    for b in plan['bundles']:
        name = b['name']
        path = os.path.join(out, 'lib', 'Def_%s.lean' % name)
        if 'bundles' in what and (names is None or name in names):
            txt = put(path, fresh(gen_bundle, g, plan, name, collapse_mathlib, keep_private_theorems),
                      frozen_text.get(name))
        elif name in frozen_text:
            txt = frozen_text[name]
        elif os.path.exists(path):
            txt = open(path, encoding='utf-8').read()
        else:
            continue
        lost = absent_instances(g, plan, name, txt)
        plan['absent_instances'].pop(name, None)
        if lost:
            plan['absent_instances'][name] = sorted(lost)
        real_imports[name] = [m for m in re.findall(r'^import Definitions\.Def_(\S+)\s*$', txt, re.M)]
    bof = {k: b['name'] for b in plan['bundles'] for k in b['nodes']}

    def need(kind, n):
        if kind == 'stubs':
            ds = set(g.nodes[n].sig) if n in g.nodes else set()
        else:
            keep = plan['pieces'][n].get('keep', ())
            ds = {d for x in keep if x in g.nodes for d in g.nodes[x].deps | {x}}
        return {bof[d] for d in ds if d in bof}
    plan = restore_cut_bundle_imports(plan, real_imports, need)
    for n in plan['nodes']:
        if names is not None and n not in names:
            continue
        external = set(external) | set(plan.get('external', ()))
        if 'stubs' in what and n not in external:
            fn = 'Thm_%s.lean' % slug(statement_name(plan, n))
            txt = fresh(gen_stub, g, plan, n, collapse_mathlib)
            nd0 = len(drift)
            put(os.path.join(out, 'lib', fn), monomorphize(txt) if n in monomorphic else txt,
                frozen_stubs.get(fn))
            if n in monomorphic and fn in frozen_stubs and len(drift) > nd0:
                # q240: the stub is locked (published, or released to the publisher) as it was, polymorphic,
                # while the piece would be written at `Type`: it would prove another theorem than its statement
                raise CarveError('config monomorphic lists %s, whose statement is frozen (published, or released '
                                 'to the publisher) and polymorphic: its piece would state another theorem. Set '
                                 '`monomorphic` before the first publish; for a live statement publish a copy at '
                                 '`Type` (config statement_suffixes + monomorphic, q151) or fold it' % n)
        if 'pieces' in what and n in plan['pieces']:   # a stated leaf has no piece
            put(os.path.join(out, 'solutions', 'Sol_%s.lean' % slug(statement_name(plan, n))),
                fresh(gen_piece, g, plan, n, collapse_mathlib, mono=n in monomorphic,
                          target_stub=(target_stubs or {}).get(n)))
    g.left_out = g.unreached = None
    sizes = {f: os.path.getsize(f) for f in files}
    ren = g.collision_renames()
    return {'renamed': [(n, instance_ref(n, {}, ren)) for n in sorted(ren)],
            'left_out': left_out, 'unreached': unreached, 'files': files, 'sizes': sizes, 'over_cap': [f for f, s in sizes.items() if s > SIZE_CAP],
            'patches_unused': [pt['literal_old'] for pt in patches
                               if pt['literal_old'] not in used and all(pt['literal_old'] != o for o, _ in frozen_hits)],
            'patches_frozen': [(o, f) for o, f in frozen_hits if o not in used],
            'stale_repairs': stale, 'frozen_drift': drift, 'long_lines_left': long_left}
