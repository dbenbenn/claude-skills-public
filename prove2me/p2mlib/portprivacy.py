"""What Lean's module system hid, made explicit for a port of plain files (option --module-privacy).

OpenAI's files are `module`s: a declaration outside `public section` and not marked `public` is seen by its own
module only, and `import all M` sees everything of M, `private` declarations included. oaiport.demodule drops all
of this. `apply(sources)` first rewrites the raw texts where it matters:

* a `private` declaration that an `import all` importer names loses its `private` (q844, q845, q857, q876: 7 to 17
  modules a port failed with "Unknown identifier", found one build round at a time);
* a module-internal declaration whose full name another module also declares becomes `private` ("environment
  already contains", found when the first module importing both is built; q857). The others stay as they are;
* an anonymous `local instance` becomes `private local instance`: two modules' instances of one type got one
  automatic name (q840);
* a de-metaprogrammed term's `inst…_oAI` (an instance's automatic name ends in its source tree's root) becomes
  `inst…_solutions` (q844).

A carve keeps the setting it was started with (pipeline.json `module_privacy`): changing it rewrites a built port."""
import collections
import re

from .leantext import code_only

_KINDS = r'theorem|lemma|def|abbrev|structure|inductive|class(?:[ \t]+inductive)?|instance|opaque|axiom|irreducible_def'
_ID = r"[^\s(){}\[\]⦃⦄:=,;.|⟨⟩]+"
_HEAD = re.compile(
    r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)?(?P<mods>(?:(?:private|protected|public|noncomputable|meta|partial|unsafe|nonrec|"
    r"local|scoped)[ \t]+)*)(?P<kind>" + _KINDS + r")(?![\w'.])(?:[ \t]*\(priority[^)\n]*\))?"
    r"(?:[ \t]+(?P<name>" + _ID + r"(?:\." + _ID + r")*))?", re.M)
_BLOCK = re.compile(r"^[ \t]*(?:@\[expose\][ \t]*)?(?P<pub>public[ \t]+)?(?:(?:meta|noncomputable)[ \t]+)*"
                    r"(?P<kind>namespace|section|mutual|end)\b[ \t]*(?P<name>[^\s]*)")
_TOKEN = re.compile(r"[^\W\d][\w'!?₀-ₜ]*(?:\.[^\W\d][\w'!?₀-ₜ]*)*")

Decl = collections.namedtuple('Decl', 'full mods_at mods visibility anonymous line')


def declarations(text):
    """The declarations of a file: full name (None when anonymous), offset and text of the modifiers, and visibility
    ('private', 'public', or 'module' for one its own module alone sees). A plain file's are 'public'."""
    code = code_only(text)
    is_module = re.search(r'^module[ \t]*$', code, re.M) is not None
    heads, line, at = {}, 0, 0
    for m in _HEAD.finditer(code):
        line, at = line + code.count('\n', at, m.start('kind')), m.start('kind')
        heads[line] = m
    frames, out = [], []
    for i, l in enumerate(code.split('\n')):
        b = _BLOCK.match(l)
        if b:
            kind, name = b.group('kind'), b.group('name')
            if kind == 'end':
                for _ in range(name.count('.') + 1 if name and frames and frames[-1][0] == 'ns' else 1):
                    if frames:
                        frames.pop()
            elif kind == 'namespace':
                frames += [('ns', q, False) for q in name.split('.')]
            else:
                frames.append(('sec', '', bool(b.group('pub'))))
            continue
        m = heads.get(i)
        if not m:
            continue
        mods, name = m.group('mods').split(), m.group('name')
        ns = '.'.join(f[1] for f in frames if f[0] == 'ns')
        full = None
        if name:
            full = name[7:] if name.startswith('_root_.') else (ns + '.' if ns else '') + name
        vis = 'private' if 'private' in mods else \
            'public' if not is_module or 'public' in mods or any(f[2] for f in frames) else 'module'
        out.append(Decl(full, m.start('mods'), mods, vis, m.group('kind') == 'instance' and not name, i + 1))
    return out


def _import_all(code):
    return re.findall(r'^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+all[ \t]+(\S+)', code, re.M)


def _names(code):
    """The identifiers a file writes, whole and by last component (`open X hiding a`, `x.a`)."""
    out = set()
    for t in _TOKEN.findall(code):
        out.add(t)
        out.add(t.rsplit('.', 1)[-1])
    return out


def apply(sources):
    """(sources with the rewrites above, {'exposed': [(module, name)], 'hidden': [(module, name)], 'clashes':
    {name: [modules]}, 'unsettled': {name: [modules]}}) for oaiport.module_sources' {module: (short, text)}.
    `clashes`: full names two or more modules still declare publicly, harmless unless one module imports both.
    `unsettled`: private names an `import all` importer writes that cannot be made public, because another module has
    the name too; the importer needs a patch."""
    decls = {m: declarations(t) for m, (_, t) in sources.items()}
    code = {}
    wanted = collections.defaultdict(set)
    for m, (_, t) in sources.items():
        if 'import all' not in t:
            continue
        code[m] = code_only(t)
        for x in _import_all(code[m]):
            if x in sources and x != m:
                wanted[x] |= _names(code[m]) - {d.full for d in decls[m] if d.full}
    exposed, hidden, edits = [], [], collections.defaultdict(list)
    seen = collections.defaultdict(set)           # full name -> modules that show it once ported
    for m, ds in decls.items():
        for d in ds:
            if d.full and d.visibility != 'private':
                seen[d.full].add(m)

    def used(m, d):
        return m in wanted and (d.full in wanted[m] or d.full.rsplit('.', 1)[-1] in wanted[m])
    ask = collections.defaultdict(list)
    for m in wanted:
        for d in decls[m]:
            if d.full and d.visibility == 'private' and used(m, d):
                ask[d.full].append((m, d))
    unsettled = {}
    for n, ms in ask.items():
        if len(ms) > 1 or seen[n]:            # made public it would clash (q845: two private `Cost.aspect`)
            unsettled[n] = sorted({m for m, _ in ms} | seen[n])
            continue
        (m, d), = ms
        edits[m].append((d, 'expose'))
        exposed.append((m, n))
        seen[n].add(m)
    for m, ds in decls.items():
        own = collections.Counter(d.full for d in ds)
        for d in ds:
            if d.anonymous and 'local' in d.mods and not {'private', 'public'} & set(d.mods) and _is_module(sources[m][1]):
                edits[m].append((d, 'hide'))
            elif d.full and d.visibility == 'module' and len(seen[d.full]) > 1 and not used(m, d) and \
                    'protected' not in d.mods and own[d.full] == 1:
                edits[m].append((d, 'hide'))
                hidden.append((m, d.full))
                seen[d.full].discard(m)
    out = {}
    for m, (short, t) in sources.items():
        for d, what in sorted(edits.get(m, ()), key=lambda e: -e[0].mods_at):
            if what == 'hide':
                t = t[:d.mods_at] + 'private ' + t[d.mods_at:]
            else:
                t = t[:d.mods_at] + re.sub(r'\bprivate[ \t]+', '', t[d.mods_at:], count=1)
        out[m] = (short, re.sub(r"\b(inst\w*)_oAI\b", r'\1_solutions', t))
    clashes = {n: sorted(ms) for n, ms in seen.items() if len(ms) > 1}
    return out, {'exposed': sorted(exposed), 'hidden': sorted(hidden), 'clashes': clashes, 'unsettled': unsettled}


def _is_module(text):
    return re.search(r'^module[ \t]*(?:--[^\n]*)?$', text, re.M) is not None
