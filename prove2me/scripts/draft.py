#!/usr/bin/env python3
"""Upload a mission proposal Draft from a repo, and verify the live Draft against it.

usage: draft.py MISSION_DIR verify
       draft.py MISSION_DIR upload [--go]        (dry run without --go)
       draft.py MISSION_DIR prune [--go]         (delete live items the repo dropped; dry without --go)

Every mission used to carry its own upload_X.py and verify_X.py, each copied from the last and
edited; eleven verifiers across six repos, most of which only checked that a read-back was
non-empty, so a read-back filed on the wrong item passed. This is the one copy. A mission supplies
data, not code: MISSION_DIR/mission.py defines

  NAME, FIELDS (field ids), MISSION_TYPE ('ResearchPaper' | 'Textbook'), NAMESPACE ('Garrido')
  DEFINITIONS  [{name, title, nls, tags, page, result[, extra, ref, readback=False]}]   code: lib/Def_<name>.lean
               (readback=False: no read-back, only by the human's decision for a republished library;
               republished=True: another project's library verbatim, so its docstrings are not checked)
  THEOREMS     [{name, title, nls, tags, page, result, milestone_title, milestone_description, ...}]
               (optional `namespace`, when an item is another author's, e.g. a cited external result)
  REFERENCES   [{theorem_id, theorem_name[, milestone_title, milestone_description]}]  (no title:
               an item only, e.g. an imported definition bundle); a reference with `page` (and
               `result`, optional `context_pages`) is audited like a theorem by stage_auditor.py
               stage-all and source_audit.py, from its published statement in Theorems/
  GOAL         the goal theorem's short name (never a milestone); 'ref:<theorem_name>' when the
               goal is already published
  GOALS        optional: every goal in display order (at most 5, platform 0.14.0's goal_item_ids),
               GOAL being the first; draft.goals(M) is the list every check uses
  READBACK_MODEL id of the model that wrote the read-backs (default claude-opus-5-6). Set it whenever the
               auditors ran on anything else: subagents of a Sonnet run are Sonnet, and a mission read back
               before 2026-12-21 that relied on the default was claude-opus-5-5. An item's own
               `readback_model` overrides it, when only some read-backs were re-run on another model
  NOT_LEAN     optional set of backticked names in the prose that are not Lean (C identifiers, file
               names, an upstream name the republication changed); the dead-reference check skips them
  CHARACTER_PRONOUNS optional {'<item name as verify prints it>': 'reason'}: items whose prose uses he/him/she/her for a
               fictional character the source itself refers to that way (Mario), never for an author;
               verify's pronoun check skips them, so read their prose once by eye
  WHOLE_MATHLIB optional {'<name>': 'reason'}: statements kept on `import Mathlib` on purpose (verify
               otherwise flags a Draft statement importing all of Mathlib; see narrow_imports.py)
  KEEP_REFS    optional {'<theorem_name>': 'reason'}: references kept on purpose although no statement
               needs them (verify otherwise flags them; see unneeded_refs)
  ORDER        optional item_order as a list of keys (Def names, 'ref:<name>', theorem names);
               the default is definitions, references, theorems; the goal always goes last
  COMPANIONS   optional paths of standalone packages holding the mission's auxiliary results
               (never milestones): verify resolves the prose's Lean names from their lib/
  src(page, result, extra=None, ref=None) -> the `source` string
  payloads()   -> {short_name: (preamble, formal_statement)}; extract_payloads() below does it
               for the usual layout (one statements file, bundles imported by use)

and the repo holds description.md, readbacks/<name>.readback.md (Def_<name> for a bundle), and
proposal.json (the proposal id and item ids, written by upload --go; never by a dry run).

`verify` also requires DECISIONS.md (source_audit.py decisions): every source-audit finding on the
goal and the milestones decided by the human, none stale -- the gap review, a human decision point
like the item-list approval.

`upload` is diff-based. It reads the live Draft first and re-posts only what differs, so an item
that has not changed is never touched and cannot lose a confirmation to a no-op edit. It creates
the proposal on the first run. `verify` compares every field the upload sets, flags live items
and milestones the repo does not have, and ends with `BAD <n>`; its exit status is n != 0.

`prune` is the only deletion: an item dropped from mission.py stays on the live Draft, which upload
reports as a stray and leaves alone, until prune deletes it (DELETE .../items/:id, which also drops
it from item_order and its milestone) and removes it from proposal.json. Deleting is a decision:
run it only for items the human agreed should go.
"""
import glob, importlib.util, json, os, re, subprocess, sys, tempfile, urllib.parse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

READBACK_MODEL = 'claude-opus-5-6'
norm = lambda t: ' '.join((t or '').split())


def extract_payloads(path, namespace, bundles, opens=None):
    """{name: (preamble, formal_statement)} from a statements file of top-level `theorem`s inside
    `namespace <namespace>`. Each preamble imports exactly the bundles whose identifiers its
    statement uses (bundles: {module: [identifier, ...]}) -- never a template, since a preamble
    freezes at publish and an unused import is a permanent false dependency. Its Mathlib imports are
    MISSION_DIR/imports.json's list for the statement (written by narrow_imports.py --write), else
    `import Mathlib`, which verify flags on a Draft: all of Mathlib costs every proof that imports
    the statement ~6.4 GB of the verifier's 7150 MiB (x25519-dalek, 2026-11-23)."""
    # Names and identifiers go by p2mlib.names' one identifier grammar: `theorem (\\w+)` stopped at
    # a prime, and `K\\b` matched inside `K'`. Comments go by the comment-aware stripper (only `--`
    # lines were dropped, so a module doc line beginning "theorem" read as a statement). Not
    # LeanInfo: a mission's statements are extracted while drafting, before its bundles need be built.
    from p2mlib.leantext import strip
    from p2mlib.names import IDENT_START, IDENT_END
    ident = r"[^\W\d][\w'!?₀-ₜ]*(?:\.[^\W\d][\w'!?₀-ₜ]*)*"
    text = strip(open(path, encoding='utf-8').read())
    nj = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(path))), 'imports.json')
    narrowed = json.load(open(nj, encoding='utf-8')) if os.path.exists(nj) else {}
    out = {}
    for part in re.split(r'^(?=theorem\s)', text, flags=re.M):
        m = re.match(r'theorem\s+(%s)' % ident, part)
        if not m:
            continue
        body = re.split(r'^end %s\s*$' % re.escape(namespace), part, flags=re.M)[0].strip()
        mathlib = ['import ' + x for x in narrowed[m.group(1)]] if m.group(1) in narrowed else ['import Mathlib']
        imports = mathlib + ['import ' + mod for mod, ids in bundles.items()
                                         # an id ending in `.` is a namespace prefix ('MooreFoelner.')
                                         if any(re.search(IDENT_START + re.escape(i) + ('' if i.endswith('.') else IDENT_END), body)
                                                for i in ids)]
        pre = '\n'.join(imports)
        used = sorted(o for o, toks in (opens or {}).items() if any(t in body for t in toks))
        if used:
            pre += '\nopen scoped ' + ' '.join(used)
        for u in sorted(set(re.findall(r'Type (u(?:_\d+)?\b|v\b|w\b)', body))):
            pre += '\nuniverse ' + u
        out[m.group(1)] = (pre, 'namespace %s\n\n%s\n\nend %s' % (namespace, body, namespace))
    return out


def whole_mathlib_preambles(M, its, status):
    """[(name, why)] for each theorem whose preamble imports all of Mathlib, while the proposal is a
    Draft (a published preamble is frozen). Every proof that imports such a statement starts at
    ~6.4 GB of the verifier's 7150 MiB; x25519-dalek's contracts needed no Mathlib at all and their
    reductions were split for memory only because of it (2026-11-23). mission.py WHOLE_MATHLIB
    {name: reason} keeps one on purpose."""
    if (status or '').lower() != 'draft':
        return []
    from p2mlib.narrow import whole_mathlib
    keep = getattr(M, 'WHOLE_MATHLIB', {}) or {}
    return [(k, 'preamble imports all of Mathlib (~6.4 GB of every importing proof\'s verifier memory): '
                'run narrow_imports.py MISSION_DIR --write, or list it in mission.py WHOLE_MATHLIB with the reason')
            for k, it in its.items()
            if it.get('kind') == 'theorem' and k not in keep and whole_mathlib(it.get('preamble'))]


def load(mdir):
    """The mission's data with its prose/ files merged (p2mlib.mission: a fresh module each time,
    never the cached `import mission`)."""
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from p2mlib.mission import load as _load
    return _load(mdir)


def desired(M, mdir):
    """What the Draft should contain, keyed the way proposal.json keys item ids."""
    rb = lambda n: open(os.path.join(mdir, 'readbacks', n + '.readback.md'), encoding='utf-8').read()
    pay = M.payloads()
    model = getattr(M, 'READBACK_MODEL', READBACK_MODEL)
    items = {}
    for D in M.DEFINITIONS:
        items[D['name']] = {
            'kind': 'definition', 'definition_name': D['name'], 'definition_title': D['title'],
            'definition': open(os.path.join(mdir, 'lib', 'Def_' + D['name'] + '.lean'), encoding='utf-8').read(),
            'natural_language_statement': D['nls'], 'tags': D.get('tags', getattr(M, 'TAGS', [])),
            'source': M.src(D['page'], D['result'], D.get('extra'), D.get('ref')),
            'readback': rb('Def_' + D['name']) if D.get('readback') is not False else None,
            'readback_model': D.get('readback_model', model)}
        if D.get('readback') is False:
            # a republished library bundle whose fidelity rests on a mechanical identity check, by the
            # human's decision (zlib CRC-32, 2026-11-22: read-backs only for the bundles that give the
            # statements their meaning); no testimony is posted for it
            del items[D['name']]['readback'], items[D['name']]['readback_model']
    for R in M.REFERENCES:
        items['ref:' + R['theorem_name']] = {'kind': 'reference', 'theorem_id': R['theorem_id']}
    for T in M.THEOREMS:
        pre, fs = pay[T['name']]
        items[T['name']] = {
            'kind': 'theorem', 'theorem_name': T.get('namespace', M.NAMESPACE) + '.' + T['name'],
            'theorem_title': T['title'],
            'preamble': pre, 'formal_statement': fs, 'natural_language_statement': T['nls'],
            'tags': T.get('tags', getattr(M, 'TAGS', [])),
            'source': M.src(T['page'], T['result'], T.get('extra'), T.get('ref')),
            'readback': rb(T['name']), 'readback_model': T.get('readback_model', model)}
    miles = {}
    for R in M.REFERENCES:
        # a referenced definition bundle is an item, not an attack target: no milestone_title
        # a published goal is a reference too (QFS): it keeps its milestone text for the audits
        if R.get('milestone_title') and 'ref:' + R['theorem_name'] not in goals(M):
            miles['ref:' + R['theorem_name']] = (R['milestone_title'], R['milestone_description'])
    for T in M.THEOREMS:
        if T['name'] not in goals(M):
            miles[T['name']] = (T['milestone_title'], T['milestone_description'])
    order = getattr(M, 'ORDER', None) or ([D['name'] for D in M.DEFINITIONS]
             + ['ref:' + R['theorem_name'] for R in M.REFERENCES] + [T['name'] for T in M.THEOREMS])
    # the goals are always last, in GOALS order, also when one is a published reference
    order = [k for k in order if k not in goals(M)] + goals(M)
    desc = open(os.path.join(mdir, 'description.md'), encoding='utf-8').read()
    return items, miles, order, desc


# the platform refuses a longer definition_title, theorem_title or milestone_title (400); checked
# before any write, since the Erschler-Zheng upload stopped halfway on eight such titles (2026-10-04)
TITLE_MAX = 200


def too_long(items, miles):
    """[(key, field, length)] for every title longer than the platform accepts."""
    out = [(k, f, len(it[f])) for k, it in items.items() for f in ('definition_title', 'theorem_title')
           if len(it.get(f) or '') > TITLE_MAX]
    out += [(k, 'milestone_title', len(t)) for k, (t, _) in miles.items() if len(t or '') > TITLE_MAX]
    return out


# fields compared per kind; `kind`, `theorem_id` and `readback_model` are identity, not content
FIELDS = {'definition': ['definition_name', 'definition_title', 'definition', 'natural_language_statement',
                         'tags', 'source', 'readback'],
          'theorem': ['theorem_name', 'theorem_title', 'preamble', 'formal_statement',
                      'natural_language_statement', 'tags', 'source', 'readback'],
          'reference': []}


def live_value(it, f):
    v = it.get(f)
    if f == 'definition_title' and v is None:
        v = it.get('theorem_title')
    if f == 'definition_name' and v is None:
        v = it.get('theorem_name')
    return v


def same(a, b):
    if isinstance(a, list) or isinstance(b, list):
        return sorted(a or []) == sorted(b or [])
    return norm(a) == norm(b)


def goals(M):
    """The mission's goal item keys, in display order: M.GOALS when the mission has several (platform
    0.14.0: `goal_item_ids`, at most 5; a source with several main results gets one goal each), else
    [M.GOAL]. M.GOAL is then the first of GOALS."""
    return list(getattr(M, 'GOALS', None) or [M.GOAL])


def diff(M, mdir, call, st):
    """[(key, what)] for everything that differs; also returns the live proposal."""
    items, miles, order, desc = desired(M, mdir)
    d = call('GET', '/mission-proposals/' + st['id'])
    d = d.get('proposal', d)
    live = {it['id']: it for it in d.get('items') or []}
    lm = {m['item_id']: m for m in (call('GET', '/mission-proposals/%s/milestones' % st['id']).get('milestones') or [])}
    bad = []
    ids = st.get('items', {})
    for k, want in items.items():
        it = live.get(ids.get(k))
        if it is None:
            bad.append((k, 'missing item')); continue
        for f in FIELDS[want['kind']]:
            if not same(live_value(it, f), want.get(f)):
                bad.append((k, f))
    for k, (t, dsc) in miles.items():
        m = lm.get(ids.get(k))
        if m is None:
            bad.append((k, 'missing milestone')); continue
        if not same(m.get('title') or m.get('milestone_title'), t):
            bad.append((k, 'milestone title'))
        if not same(m.get('description') or m.get('milestone_description'), dsc):
            bad.append((k, 'milestone description'))
    known = {ids.get(k) for k in items}
    for iid in live:
        if iid not in known:
            bad.append((iid, 'stray live item not in the repo'))
    for iid in lm:
        if iid not in {ids.get(k) for k in miles}:
            bad.append((iid, 'stray milestone (the goal, or an item the repo does not list)'))
    if not same(d.get('description'), desc):
        bad.append(('description', 'text'))
    if d.get('item_order') != [ids.get(k) for k in order]:
        bad.append(('item_order', 'order'))
    if (d.get('goal_item_ids') or []) != [ids.get(g) for g in goals(M)]:
        bad.append(('goal', 'goal_item_ids'))
    return bad, d, lm


def strays(M, mdir, call, st):
    """[(item id, name, confirmed_at)] for live items the repo no longer lists (prune deletes them)."""
    items, _, _, _ = desired(M, mdir)
    d = call('GET', '/mission-proposals/' + st['id'])
    d = d.get('proposal', d)
    known = {st['items'].get(k) for k in items}
    name_of = {v: k for k, v in st['items'].items()}
    return [(it['id'], name_of.get(it['id']) or it.get('theorem_name') or it.get('definition_name') or '?',
             it.get('confirmed_at')) for it in d.get('items') or [] if it['id'] not in known]


def unneeded_refs(M, mdir, items, miles, call):
    """References the Draft does not need: [(key, why)].

    A reference earns its place by being the goal, a milestone, or a definition bundle (or
    theorem) that one of those statements imports, directly or through another bundle. Anything
    else is left over from an earlier design: on QFS (2026-09-26) 18 of 42 references were --
    superseded statements, a dead route, five bundles nothing imported -- and passed BAD 0 because
    verify only compared what the repo listed against what the Draft held, and the repo still
    listed them. mission.py may name deliberate exceptions in KEEP_REFS {name: reason}."""
    from prune_solution import _workspace
    ws = _workspace()
    keep = getattr(M, 'KEEP_REFS', {}) or {}
    imp = lambda t: (set(re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+Definitions\.Def_(\w+)', t or '', re.M)),
                     set(re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+Theorems\.(Thm_[\w']+)", t or '', re.M)))
    roots = set(goals(M)) | set(miles)
    defs, thms, seen_pre = set(), set(), []
    for k in roots:
        it = items.get(k) or {}
        if it.get('kind') == 'theorem':
            seen_pre.append(it['preamble'])
        elif it.get('kind') == 'reference':
            name = k[len('ref:'):]
            r = [t for t in (call('GET', '/theorems?theorem_name=' + name).get('theorems') or [])
                 if t.get('theorem_name') == name]
            seen_pre.append((r[0].get('preamble') or '') if r else '')
    for D in M.DEFINITIONS:                     # a draft bundle is always wanted: its own imports count
        seen_pre.append(items[D['name']]['definition'])
    for t in seen_pre:
        d, th = imp(t)
        defs |= d; thms |= th
    todo = list(defs)
    while todo:                                 # bundles import bundles
        n = todo.pop()
        for f in (os.path.join(ws, 'Definitions', 'Def_%s.lean' % n), os.path.join(mdir, 'lib', 'Def_%s.lean' % n)):
            if os.path.exists(f):
                d, th = imp(open(f, encoding='utf-8').read())
                thms |= th
                for m in d - defs:
                    defs.add(m); todo.append(m)
                break
    out = []
    for R in M.REFERENCES:
        n, k = R['theorem_name'], 'ref:' + R['theorem_name']
        if k in roots or n in defs or 'Thm_' + n.replace('.', '_') in thms or n in keep:
            continue
        kind = 'definition bundle' if os.path.exists(os.path.join(ws, 'Definitions', 'Def_%s.lean' % n)) else 'theorem'
        out.append((k, 'unneeded reference (%s: not the goal, not a milestone, not imported by one); '
                       'remove it, or list it in KEEP_REFS with a reason' % kind))
    for T in M.THEOREMS:                        # the same question for a draft theorem
        if T['name'] not in roots:
            out.append((T['name'], 'draft theorem that is neither the goal nor a milestone'))
    return out


def deprecated_refs(M, items, miles, desc, call):
    """[(where, why)] for uploaded prose that names a deprecated platform theorem.

    A deprecated theorem is hidden from discovery, so a pointer to it sends the reader to a page
    the platform no longer shows; QFS (2026-09-27) kept "the published `QFS.core_induction` gives
    ..." in three statements after retiring 42 superseded theorems. Backticked dotted names
    (`NS.name`) in every natural-language statement, source, milestone text and the description
    are looked up once each."""
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', t + '\n' + d))
    cache, out = {}, []
    for where, t in texts:
        for n in sorted(set(re.findall(r'`((?:[A-Z]\w*\.)+\w+)`', t))):
            if n not in cache:
                r = [x for x in (call('GET', '/theorems?theorem_name=' + n).get('theorems') or [])
                     if x.get('theorem_name') == n]
                cache[n] = bool(r and r[0].get('deprecated_at'))
            if cache[n]:
                out.append((where, 'names the deprecated theorem `%s`' % n))
    return out


def bundle_relation_docstrings(M, mdir):
    """[(where, why)] for a bundle docstring that asserts a relationship to another object.

    A bundle freezes at publish and its docstrings are stripped before every audit, so a sentence
    like "`G = G(ℝ)` is `G ⊤`" is a permanent, unaudited claim; Monod's bundle carried exactly that
    until dbenbenn asked for G and H to be defined (2026-09-29). Relationships belong in the
    natural-language statement or in a proved lemma. Heuristic: a backticked object said to be
    another one, or "equivalent / agrees with / coincides / same as"."""
    out = []
    # one named object said to *be* another ("`G = G(ℝ)` is `G ⊤`"), not a defining phrase like
    # "is `μ`-null" or "agrees with a Möbius map"
    pat = re.compile(r'`[^`]+` is `[^`]+`(?![-\w])|\b(?:equivalent to|coincides with|the same as)\b')
    for D in getattr(M, 'DEFINITIONS', []):
        f = os.path.join(mdir, 'lib', 'Def_%s.lean' % D['name'])
        if not os.path.exists(f) or D.get('republished'):
            # republished: another project's library, published verbatim (its docstrings are the
            # upstream authors' and part of what an identity check compares; zlib CRC-32, 2026-11-22)
            continue
        for doc in re.findall(r'/--(.*?)-/', open(f, encoding='utf-8').read(), re.S):
            m = pat.search(doc)
            if m:
                out.append(('Def_' + D['name'], 'docstring asserts a relationship (%r): %s'
                            % (m.group(0), ' '.join(doc.split())[:120])))
    return out


LEAN_WORDS = {'fun', 'by', 'theorem', 'lemma', 'def', 'let', 'have', 'show', 'Type', 'Prop', 'Sort',
              'sorry', 'rfl', 'at', 'with', 'in', 'if', 'then', 'else', 'do', 'match'}


def _decls(path, seen):
    """Qualified names declared in a Lean file and in the Definitions/Theorems it imports, plus the
    namespaces it opens; `seen` guards the recursion."""
    names, spaces = set(), set()
    if path in seen or not os.path.exists(path):
        return names, spaces
    seen.add(path)
    text = open(path, encoding='utf-8').read()
    stack = []
    for ln in text.split('\n'):
        m = re.match(r'(namespace|end)\s+([\w.]+)\s*$', ln)
        if m and m.group(1) == 'namespace':
            stack.append(m.group(2)); spaces.add(m.group(2)); continue
        if m and stack and stack[-1] == m.group(2):
            stack.pop(); continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                     r"(?:def|theorem|lemma|abbrev|structure|class|inductive|instance)\s+([\w'.]+)", ln)
        if m:
            names.add('.'.join(stack + [m.group(1)]))
    from prune_solution import _workspace
    ws = _workspace()
    for mod in re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+((?:Definitions|Theorems)\.\S+)', text, re.M):
        n, sp = _decls(os.path.join(ws, *mod.split('.')) + '.lean', seen)
        names |= n; spaces |= sp
    return names, spaces


def program_words(M, mdir, cands):
    """The names among `cands` that a program mission's own material uses as words: its sources and
    build inputs (mission.py SOURCE_DIRS, default `source` and `Implementation`; git-ignored trees such as
    a cloned upstream included), all-capital ones (instruction mnemonics `AESE`, `EOR3`) matched without
    case against the disassembly too; and the binders of its statements and bundles (`PRep`, `roA`).
    A dotted name (`cpu.midr`, `gcm128.c`) counts when it occurs whole, or when each part does. A Lean
    name gone stale is in none of these, so the check still finds it."""
    dirs = [os.path.join(mdir, d) for d in getattr(M, 'SOURCE_DIRS', ('source', 'Implementation'))]
    dirs = [d for d in dirs if os.path.isdir(d)]
    lean = sorted(glob.glob(os.path.join(mdir, 'lib', '*.lean')) + glob.glob(os.path.join(mdir, 'statements', '*.lean')))
    parts = sorted({q for h in cands for q in [h] + h.split('.') if q})

    def found(paths, words, extra=()):
        if not paths or not words:
            return set()
        hit = set()
        for i in range(0, len(words), 200):
            cmd = ['rg', '--no-ignore', '-o', '-w', '-F', '-I', '-N', '--no-filename', *extra]
            for w in words[i:i + 200]:
                cmd += ['-e', w]
            r = subprocess.run(cmd + ['--', *paths], capture_output=True, text=True)
            hit |= {x.strip() for x in r.stdout.split('\n') if x.strip()}
        return hit
    seen = found(dirs + lean, parts)
    caps = [q for q in parts if q not in seen and re.fullmatch(r'[A-Z][A-Z0-9]{1,9}', q)]
    seen |= {w.upper() for w in found(dirs, caps, ('-i',))}
    return {h for h in cands if h in seen or all(q in seen for q in h.split('.') if q)}


def dead_lean_refs(M, mdir, its, mls, desc, call):
    """[(where, why)] for a backticked Lean name in the prose that no longer resolves.

    What goes stale when Lean is renamed is the prose that names it: a description or a
    natural-language statement still saying `mem_G_iff'` after the statement became
    `mem_G_iff_isPiecewiseProj`. This replaces a check that demanded the description name every
    bundle definition a statement uses (it pushed milestone-only definitions into the Setting;
    dbenbenn, 2026-09-30: what was wanted is catching *dead* references). Each backticked span's
    head name is resolved against the mission's own declarations and imported bundles, then by
    `#check` in the workspace (Mathlib, open namespaces), then on the platform by exact name
    (a published theorem not fetched locally). Bound variables (`f`, `E₀`) are skipped: only names
    with a dot, an underscore, or an upper-case letter and three or more characters are checked."""
    texts = [('description', desc)]
    for k, it in its.items():
        for f in ('natural_language_statement', 'theorem_title', 'definition_title'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in mls.items():
        texts.append(('milestone ' + k, (t or '') + '\n' + (d or '')))
    refs = {}
    for where, t in texts:
        for span in re.findall(r'`([^`\n]+)`', t):
            m = re.match(r"[(]*([^\s()]+)", span.strip())
            if not m:
                continue
            head = m.group(1).rstrip(',.;:')
            if not re.fullmatch(r"[^\W\d][\w'.]*", head) or head in LEAN_WORDS:
                continue
            if not ('.' in head or '_' in head or (len(head) >= 3 and re.search(r'[A-Z]', head))):
                continue
            refs.setdefault(head, where)
    names, spaces, seen = set(), set(), set()
    # lib/ holds the bundles (and, in older missions, the statements); statements/ the statements
    for f in sorted(glob.glob(os.path.join(mdir, 'lib', '*.lean')) + glob.glob(os.path.join(mdir, 'statements', '*.lean'))):
        n, sp = _decls(f, seen)
        names |= n; spaces |= sp
    # a companion package (mission.py COMPANIONS, paths) holds the mission's auxiliary results, which
    # are never milestones and are published after it; its declarations resolve the notes' names
    # (Erschler-Zheng, 2026-10-04: 28 items moved to the standalone erschler-zheng-readings)
    for c in getattr(M, 'COMPANIONS', []):
        c = os.path.expanduser(c)
        for f in sorted(glob.glob(os.path.join(c, 'lib', '*.lean')) + glob.glob(os.path.join(c, 'statements', '*.lean'))):
            n, _ = _decls(f, seen)
            names |= n
    short = {q.split('.')[-1] for q in names}
    left = [h for h in refs if h not in names and h not in short
            and not any(q.endswith('.' + h) for q in names)]
    # a definition bundle's name (`Garrido_Grigorchuk`) is no Lean declaration: it resolves when it
    # names a bundle of this mission, a referenced item, or a bundle in the workspace (Erschler-Zheng,
    # 2026-10-04: six bundle names in the description and notes were reported dead)
    from prune_solution import _workspace
    ws = _workspace()
    bundles = ({D['name'] for D in getattr(M, 'DEFINITIONS', [])}
               | {R['theorem_name'] for R in getattr(M, 'REFERENCES', [])}
               | {os.path.basename(f)[len('Def_'):-len('.lean')]
                  for f in glob.glob(os.path.join(ws, 'Definitions', 'Def_*.lean'))})
    left = [h for h in left if h not in bundles]
    # a software mission names C identifiers, macros and files in backticks (`crc32_z`, `zlib.h`);
    # mission.py NOT_LEAN lists them, so only Lean-looking names are resolved (zlib CRC-32, 2026-11-22)
    left = [h for h in left if h not in set(getattr(M, 'NOT_LEAN', ()))]
    # a program mission (mission.py PROGRAM) names its C functions, macros, files, instructions and
    # the Lean binders of its statements; listing ~160 of them by hand in NOT_LEAN (AES-GCM D,
    # 2026-12-01) was busywork, so a name found in the mission's own sources is not Lean
    if getattr(M, 'PROGRAM', None) and left:
        left = [h for h in left if h not in program_words(M, mdir, left)]
    if left:
        imps = sorted({l for f in glob.glob(os.path.join(mdir, 'lib', '*.lean')) + glob.glob(os.path.join(mdir, 'statements', '*.lean'))
                       for l in open(f, encoding='utf-8').read().split('\n') if l.startswith('import ')})
        # a workspace module that is not there (an unpublished bundle) is dropped; a library import
        # (`Mathlib.X`, a narrowed preamble) has no file in the workspace root and stays (q517)
        imps = [l for l in imps if os.path.exists(os.path.join(ws, *l.split()[1].split('.')) + '.lean')
                or l.split()[1].split('.')[0] not in ('Definitions', 'Theorems', 'Solutions')]
        body = '\n'.join(imps) + '\n' + ''.join('open %s\n' % sp for sp in sorted(spaces)) + '\n'
        start = body.count('\n') + 1
        body += ''.join('#check @%s\n' % h for h in left)
        # a name of its own: headless workers verify other missions in the same workspace at once (q518)
        fd, probe = tempfile.mkstemp(prefix='.draft_refs_probe_', suffix='.lean', dir=ws)
        try:
            with os.fdopen(fd, 'w', encoding='utf-8') as f:
                f.write(body)
            out = subprocess.run(['lake', 'env', 'lean', probe], cwd=ws, capture_output=True, text=True)
        finally:
            os.remove(probe)
        badlines = {int(n) for n in re.findall(r'\.lean:(\d+):\d+: error', out.stdout + out.stderr)}
        left = [h for i, h in enumerate(left) if start + i in badlines]
    out = []
    for h in left:
        # every name, dotted or not: a published theorem may live in the root namespace
        # (strong convergence, 2026-11-04: `markov_inequality_interval` was reported dead).
        # The platform's search is flaky: the same query has answered with the theorem at
        # limit=20 and with nothing at limit=100 (2026-09-30). Try the short and the full
        # name, three rounds, and call a name dead only when every answer misses it.
        found, errored = False, False
        # the exact-name filter first: the keyword search had not indexed two theorems published
        # an hour earlier (markov-heat-kernels, 2026-10-04)
        try:
            r = call('GET', '/theorems?theorem_name=' + urllib.parse.quote(h))
            items = r.get('theorems', []) if isinstance(r, dict) else r
            found = any(t.get('theorem_name') == h for t in items or [])
        except Exception:  # noqa: BLE001
            pass
        for _ in range(0 if found else 3):
            for q in dict.fromkeys((h.split('.')[-1], h)):
                try:
                    r = call('GET', '/theorems?q=' + urllib.parse.quote(q) + '&limit=20')
                except Exception:  # noqa: BLE001 -- an unreachable platform is not a dead name
                    errored = True
                    continue
                items = r.get('theorems', r.get('items', r.get('data', []))) if isinstance(r, dict) else r
                if any(t.get('theorem_name') == h for t in items or []):
                    found = True
                    break
            if found:
                break
        if found or errored:
            continue
        out.append((refs[h], 'names `%s`, which no longer resolves (renamed or removed?)' % h))
    return out


PRONOUN = re.compile(r'(?<![\w-])(he|him|his|she|her|hers)(?![\w-])', re.I)
QUOTED = re.compile(r'“[^”]*”|"[^"\n]*"|`[^`]*`')


def author_pronouns(its, mls, desc, character=()):
    """[(where, why)] for a pronoun in the published prose, outside quotations and code.

    Authors are *they* unless the source says otherwise. check_pronouns.py covers files, but was
    only as good as its arguments: handed file names it scanned nothing and reported 0 hits while a
    natural-language statement said "his right translate" of Moore (F-amenability, 2026-09-30).
    This runs on exactly what publishes. A quotation is the source's own wording (CFP's "he
    conjectured" of Geoghegan) and is skipped, and so is an item in `character` (mission.py
    CHARACTER_PRONOUNS: a fictional character the source calls "him", Nintendo hardness, 2027-01-01)."""
    texts = [('description', desc)]
    for k, it in its.items():
        for f in ('natural_language_statement', 'theorem_title', 'definition_title'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in mls.items():
        texts.append(('milestone ' + k, (t or '') + '\n' + (d or '')))
    out = []
    for where, t in texts:
        if where.removeprefix('milestone ') in character:
            continue
        hay = QUOTED.sub(lambda m: ' ' * len(m.group(0)), t)
        for m in PRONOUN.finditer(hay):
            a = max(0, m.start() - 50)
            out.append((where, 'pronoun %r: …%s…' % (m.group(0), ' '.join(t[a:m.end() + 40].split()))))
    return out


def short_bundle_names(M, mdir):
    """[(where, why)] for a bundle declaration named with at most two characters.

    The payload builder imports a bundle when a statement mentions one of its names, and a name
    like `s` matches every bound variable `s`: the Moore bundle's string helper `s` made every §3
    statement import `Def_MooreTrees` for nothing (2026-09-30), and a preamble freezes at publish."""
    # only a name some statement actually binds is a problem: Moore's own `x0`, `L_f` are short
    # but bound nowhere, while `s` was bound in every §3 sum (2026-09-30)
    # the statements as the platform will publish them, whichever layout the mission keeps
    texts = [fs for _pre, fs in M.payloads().values()]
    out = []
    # split the statements files into single declarations, so a statement that also uses a longer
    # name of the bundle (and so imports it genuinely) is not flagged: Lodha-Moore's `K` appears as
    # the ascription `(K : Set ...)`, which the binder pattern cannot tell from a binder, in a
    # statement that needs the bundle anyway (2026-10-02)
    decls = []
    for t in texts:
        decls += re.split(r"(?m)^(?=theorem |lemma )", t)
    for D in getattr(M, 'DEFINITIONS', []):
        f = os.path.join(mdir, 'lib', 'Def_%s.lean' % D['name'])
        if os.path.exists(f):
            names = re.findall(r"^(?:noncomputable )?(?:def|abbrev|structure|inductive|instance) ([\w']+)",
                               open(f, encoding='utf-8').read(), re.M)
            longs = [m for m in names if len(m) > 2]
            for n in names:
                if len(n) > 2:
                    continue
                N = re.escape(n)
                binder = re.compile(  # `(a n : T)`, `{n : T}`; `∀ n,`, `∑ n ∈`, `fun n =>`; `{n | …}`
                    r"[(\{⦃]\s*(?:[\w'₀-₉]+\s+)*?%s(?:\s+[\w'₀-₉]+)*\s*:(?!=)" % N
                    + r"|(?:[∀∃∑∏⋃⋂λ]|\bfun\b|\blet\b|\bhave\b)ᶠ?\s*(?:[\w'₀-₉]+\s+)*?%s(?=[\s:,])" % N
                    + r"|\{\s*%s\s*\|" % N)
                if any(binder.search(t) and not any(re.search(r'(?<![\w.])%s(?![\w\'])' % re.escape(m), t)
                                                    for m in longs)
                       for t in decls):
                    out.append(('Def_' + D['name'], 'declaration `%s` has a short name that a statement binds as '
                                'a variable (false imports in preambles); rename it' % n))
    return out


def title_mismatch(items, miles):
    """[(where, why)] for a milestone whose title differs from its theorem's title.

    They are different fields on different endpoints, written at different times, and they drift:
    on Monod (2026-09-29) all 18 differed, and several milestone titles dropped content the
    statement proves (M16 dropped C¹, Proposition 7 dropped its second alternative). The theorem
    title is the one checked against the Lean; the milestone title should repeat it. References
    are skipped: their theorem titles belong to already-published theorems."""
    out = []
    for k, (t, _) in miles.items():
        if k.startswith('ref:') or k not in items:
            continue
        tt = items[k].get('theorem_title')
        if tt and t != tt:
            out.append((k + ' milestone', 'milestone title differs from the theorem title (%r vs %r)' % (t, tt)))
    return out


def double_backslash(items, miles, desc):
    """[(where, why)] for uploaded prose with `\\\\` before a letter inside math.

    A raw-string prose file keeps both backslashes of `\\\\mathbf`, which KaTeX renders as a line
    break followed by the letters "mathbf". Monod's GRat ≅ T statement shipped `$G(\\\\mathbf{Z})$`
    that way and the human caught it in review (2026-09-29). A genuine `\\\\` line break is never
    followed directly by a letter in our prose, so this has no false positives so far."""
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', t + '\n' + d))
    out = []
    for where, t in texts:
        for m in re.finditer(r'\$[^$]*?(\\\\[A-Za-z]+)[^$]*?\$', t):
            out.append((where, 'doubled backslash `%s` in math (renders as a line break)' % m.group(1)))
        # a quote escaped inside a raw string keeps its backslash: Moore's §2(e) milestone shipped
        # `$\Gamma\'$` (KaTeX reads `\'` as an accent), and two patch scripts left `\"` in prose
        # (2026-10-01). Our prose never wants either.
        for m in re.finditer(r'.{0,20}\\[\'"]', t):
            out.append((where, 'escaped quote `%s` (a raw-string backslash leaked into prose)' % m.group(0)))
        # the platform's markdown ends inline math at the next `$`, escaped or not, so `$X \stackrel{\$}{…}$`
        # breaks at `\$`; KaTeX's `\textdollar` is text-mode only and errors in math. Write
        # `\text{\textdollar}` (IOM GCM 2026-11-27: dbenbenn saw both in the Draft; tested with
        # micromark-extension-math + KaTeX)
        for m in re.finditer(r'.{0,20}(?<!\\)\\\$', t):
            out.append((where, '`\\$` in prose `%s` (ends inline math early; write \\text{\\textdollar})' % m.group(0)))
        for m in re.finditer(r'.{0,20}(?<!\\text\{)\\textdollar', t):
            out.append((where, 'bare `\\textdollar` `%s` (text-mode only; write \\text{\\textdollar})' % m.group(0)))
    return out


EXTRACTION_MATH = re.compile(
    r"\b(?!(?:to|in|of|by|as|at|on|or|is|be|so|if)\b)[A-Za-z]{1,2} \([A-Za-z0-9]+ ?\)"  # "F (X)", "Pf (X)", "F (Y )": a function applied, with a stray space; not "to (3)", an equation reference (Kadatch-Jenkins, 2026-11-21)
    r"|\([A-Za-z0-9]+ \)"                          # "(Y )"
    r"|\b[a-zA-Z][0-9]\b"                          # "x0", "g1": a lost subscript
    r"|\b[a-zA-Z][a-z0-9]?−1\b"                     # "g1−1", "gn−1": a lost superscript (or subscript)
    r"|\blimn\b|\brkQ\b|\bZd\b")                # "limn→∞", "rkQ", "Zd"


def extraction_math(items, miles, desc):
    """[(where, why)] for a quotation whose mathematics looks copied from a pdftotext extraction.

    pdftotext keeps the source's words but not its typesetting: "F (X)" gains a space, "x_0" and
    "g_n^{-1}" collapse to "x0" and "gn−1", so a reader cannot tell g_{n-1} from g_n^{-1}. The IET
    Draft shipped 55 such quotes, and dbenbenn caught the first one in review (2026-10-06). The
    skill already says to read quotes off the rendered page; this checks the result. Mathematics
    inside a quotation is typeset as `$…$`, so only text outside math inside “…” is searched."""
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', (t or '') + '\n' + (d or '')))
    out = []
    for where, t in texts:
        for q in re.finditer(r'“[^”]*”', t):
            plain = re.sub(r'\$[^$]*\$', lambda m: ' ' * len(m.group(0)), q.group(0))
            # a code span quoted from source code ("the returned `u8`", x25519-dalek 2026-11-22) is
            # the source's own text, not lost typesetting
            plain = re.sub(r'`[^`]*`', lambda m: ' ' * len(m.group(0)), plain)
            # a citation key "[M3]", "[M3, Corollary 11.4]" is not a lost subscript (Guth-Maynard)
            plain = re.sub(r'\[[A-Z][A-Za-z]*[0-9]*(?:, [^\]]*)?\]', lambda m: ' ' * len(m.group(0)), plain)
            # a colon-separated byte dump "a8:06:1d:…" is data, not a lost subscript (RFC 8439
            # test vectors, Poly1305 B 2026-11-24)
            plain = re.sub(r'\b[0-9A-Fa-f]{2}(?::[0-9A-Fa-f]{2})+\b', lambda m: ' ' * len(m.group(0)), plain)
            hits = sorted({m.group(0) for m in EXTRACTION_MATH.finditer(plain)})
            if hits:
                out.append((where, 'quotation has untypeset (pdftotext) math %s: %s' %
                            (', '.join(repr(h) for h in hits), ' '.join(q.group(0)[:80].split()))))
    return out


# prove2.me's normalizeMathDelimiters (site bundle, 2026-12-21) rewrites every `$$…$$` and `\[…\]` to a
# display block with blank lines around it before markdown parsing
SITE_DISPLAY = re.compile(r'\$\$([^$]+?)\$\$|\\\[([\s\S]+?)\\\]')


def _emphasis_spans_display(para):
    r"""True when an emphasis opener before a site display (`$$…$$`, `\[…\]`) is closed after it.

    A simplified CommonMark delimiter scan over `*`/`_` runs: math, code spans and escapes are blanked;
    a run opens if left-flanking, closes if right-flanking (`_` not inside a word); list items and
    headings start a new inline block. A star that only closes or only opens and never pairs ("C*-algebra",
    "(P*)", "weak-* topology") is literal text and is never flagged."""
    t = re.sub(r'`[^`\n]+`', lambda m: 'x' * len(m.group(0)), para)
    # a display reads as a formula (a word) where it stands, as it would without the site's split
    t = SITE_DISPLAY.sub(lambda m: '\x00' + 'x' * (len(m.group(0)) - 1), t)
    t = re.sub(r'\$[^$\x00]*\$|\\\([\s\S]*?\\\)', lambda m: 'x' * len(m.group(0)), t)
    t = re.sub(r'\\[*_]', 'xx', t)
    punct = set('!"#$%&\'()+,-./:;<=>?@[\\]^`{|}~“”‘’—–')
    stack, crossed = [], 0                       # stack of (char, length, displays seen when opened)
    for line in t.split('\n'):
        if re.match(r'\s*(?:[*+-]|\d+[.)]|#+)\s', line):
            stack = []
            line = re.sub(r'^\s*(?:[*+-]|\d+[.)]|#+)\s', lambda m: ' ' * len(m.group(0)), line)
        for m in re.finditer(r'\x00|\*+|_+', line):
            if m.group(0) == '\x00':
                crossed += 1
                continue
            run, i, j = m.group(0), m.start(), m.end()
            before = line[i - 1] if i else ' '
            after = line[j] if j < len(line) else ' '
            before = 'x' if before == '\x00' else before
            after = 'x' if after == '\x00' else after
            lf = not after.isspace() and (after not in punct or before.isspace() or before in punct)
            rf = not before.isspace() and (before not in punct or after.isspace() or after in punct)
            if run[0] == '_':
                lf, rf = lf and (not rf or before in punct), rf and (not lf or after in punct)
            if before in punct and after in punct:
                continue                         # a label such as "(*)" is meant literally
            n = 2 if len(run) >= 2 else 1
            k = next((x for x in range(len(stack) - 1, -1, -1) if stack[x][:2] == (run[0], n)), None)
            if rf and k is not None:
                if stack[k][2] != crossed:
                    return True
                del stack[k:]
            elif lf:
                stack.append((run[0], n, crossed))
    return False


def emphasis_across_display(items, miles, desc):
    """[(where, why)] for italics or bold that open before a display formula and close after it.

    The site splits every `$$…$$` into a block of its own, so the emphasis's two delimiters land in
    different paragraphs and print as literal asterisks. tatedivisors Draft, 2026-12-21: dbenbenn saw
    "*For every abelian variety … (1.1) *" in the quote of Theorem 1.2, which the paper italicises
    around display (1.1). Close the emphasis before the display and reopen it after."""
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source'):
            if it.get(f):
                texts.append((k + ('' if f == 'natural_language_statement' else ' ' + f), it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', (t or '') + '\n' + (d or '')))
    out = []
    for where, t in texts:
        for para in re.split(r'\n\s*\n', t):
            if not SITE_DISPLAY.search(para):
                continue
            if _emphasis_spans_display(para):
                out.append((where, 'emphasis (`*`/`_`) spans a display formula; p2m puts each `$$…$$` in a '
                            'paragraph of its own, so the delimiters print literally: close it before the '
                            'display and reopen after: %s' % ' '.join(para[:100].split())))
    return out


def goal_unquoted(M, items):
    """[(goal, why)] when the source's sentence for the goal never reaches the platform.

    The goal is never a milestone, so its milestone_description -- where every other item carries
    the quoted source sentence -- is not uploaded. Unless its natural-language statement quotes the
    sentence, the Draft shows the goal only as a paraphrase, and the live-Draft quote recheck
    never sees it (QFS and Monod, 2026-09-27)."""
    out = []
    for g in goals(M):
        it = items.get(g) or {}
        if it.get('kind') != 'theorem':
            continue                            # a published goal: its NLS is patched by hand
        T = [T for T in M.THEOREMS if T['name'] == g][0]
        nls = norm(it.get('natural_language_statement'))
        q = re.search(r'“(.+?)”', norm(T.get('milestone_description')))
        if q and norm(q.group(1))[:80] in nls:
            continue
        if not q and '“' in nls:
            continue
        out.append((g, "goal's natural-language statement does not quote the source sentence "
                       '(the goal has no milestone, so that is the only place it can appear)'))
    return out


def declared_name_mismatch(items):
    """[(item, why)] for a theorem item whose Lean declares a name other than its `theorem_name`.

    check_server_shape compiles each statement but never asks what it is called; the platform
    does, at Submit, and nothing before it. Juschenko-Monod (2026-10-29): four statement modules
    using no bundle name were written without `namespace JuschenkoMonod`, declared their theorems
    at the root, and Submit failed on the first with "Unknown constant JuschenkoMonod.<name>"."""
    out = []
    for k, it in items.items():
        if it.get('kind') != 'theorem':
            continue
        # the namespace line may sit in either field (extract_payloads keeps it in the statement)
        ns, name = [], None
        for line in ((it.get('preamble') or '') + '\n' + (it.get('formal_statement') or '')).split('\n'):
            m = re.match(r'\s*theorem\s+(\S+)', line)
            if m:
                name = m.group(1)
                break
            m = re.match(r'\s*namespace\s+(\S+)', line)
            if m:
                ns.append(m.group(1))
            m = re.match(r'\s*end\s+(\S+)\s*$', line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
        if not name:
            continue
        declared = '.'.join(ns + [name])
        if declared != it.get('theorem_name'):
            out.append((k, 'declares %s, but the item is %s' % (declared, it.get('theorem_name'))))
    return out


def dead_platform_links(items, miles, desc, call):
    """[(where, why)] for each prove2.me theorem link whose id the API does not have, or deprecated.

    The site's theorem page is a client-side app that answers 200 for any id, so a link checker sees
    nothing wrong; the strong-convergence Draft (2026-11-04) linked A. Markov's inequality as
    `32a96b9b-9a79-45f8-8b95-…`, the real eight-digit prefix with an invented tail, and the human
    found it in review. Every `prove2.me/theorems/<uuid>` in the uploaded prose is looked up once."""
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source'):
            if it.get(f):
                texts.append((k, it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', t + '\n' + d))
    uuid = r'[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}'
    cache, out = {}, []
    for where, t in texts:
        for tid in sorted(set(re.findall(r'prove2\.me/theorems/(%s)' % uuid, t))):
            if tid not in cache:
                r = call('GET', '/theorems/' + tid)
                if not isinstance(r, dict) or '__error' in r or not r.get('theorem_name'):
                    cache[tid] = 'links a theorem id the platform does not have: ' + tid
                elif r.get('deprecated_at'):
                    cache[tid] = 'links the deprecated theorem %s (%s)' % (r['theorem_name'], tid)
                else:
                    cache[tid] = None
            if cache[tid]:
                out.append((where, cache[tid]))
    return out


def repo_references(items, miles, desc, visibility=None):
    """[(where, why)] for prose pointing readers at a repository they cannot open: a link to a private or
    missing GitHub repository, or "the mission repository" / a repo path with no public link in its
    paragraph (p2mlib.repolinks). oai-shaav Draft, 2026-12-21: "the check is in `tools/` of the mission
    repository", in two notes; dbenbenn: "we keep hitting this issue". Read-backs are checked too: they
    are published beside draft items."""
    from p2mlib.repolinks import repo_leaks, gh_visibility
    texts = [('description', desc)]
    for k, it in items.items():
        for f in ('natural_language_statement', 'source', 'theorem_title', 'readback'):
            if it.get(f):
                texts.append((k + ('' if f == 'natural_language_statement' else ' ' + f), it[f]))
    for k, (t, d) in miles.items():
        texts.append((k + ' milestone', (t or '') + '\n' + (d or '')))
    return repo_leaks(texts, visibility=visibility or gh_visibility)


def main():
    if len(sys.argv) < 3 or sys.argv[2] not in ('verify', 'upload', 'prune'):
        sys.exit(__doc__)
    mdir, cmd, go = os.path.abspath(sys.argv[1]), sys.argv[2], '--go' in sys.argv[3:]
    M = load(mdir)
    from p2m import call
    stp = os.path.join(mdir, 'proposal.json')
    st = json.load(open(stp)) if os.path.exists(stp) else {}
    st.setdefault('items', {})

    if cmd == 'verify':
        if 'id' not in st:
            sys.exit('no proposal.json -- nothing uploaded yet')
        bad, d, lm = diff(M, mdir, call, st)
        its, mls, _, _ = desired(M, mdir)
        bad += unneeded_refs(M, mdir, its, mls, call)
        bad += goal_unquoted(M, its)
        bad += whole_mathlib_preambles(M, its, d.get('status'))
        bad += declared_name_mismatch(its)
        bad += title_mismatch(its, mls)
        bad += short_bundle_names(M, mdir)
        bad += author_pronouns(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read(),
                               getattr(M, 'CHARACTER_PRONOUNS', {}) or {})
        bad += dead_lean_refs(M, mdir, its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read(), call)
        bad += bundle_relation_docstrings(M, mdir)
        bad += double_backslash(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read())
        bad += extraction_math(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read())
        bad += emphasis_across_display(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read())
        bad += deprecated_refs(M, its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read(), call)
        bad += dead_platform_links(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read(), call)
        bad += repo_references(its, mls, open(os.path.join(mdir, 'description.md'), encoding='utf-8').read())
        import decisions
        bad += decisions.check(mdir)
        # the workspace's statement modules are the plan: a proof compiled against a stale stub
        # proves a statement the Draft no longer has (stubs.py)
        import stubs
        bad += [('stubs', p) for p in stubs.sync(mdir, check=True)[0]]
        for k, what in bad:
            print('BAD', k, what)
        print('items %d  milestones %d  status %s | BAD %d'
              % (len(d.get('items') or []), len(lm), d.get('status'), len(bad)))
        sys.exit(1 if bad else 0)

    if cmd == 'prune':
        if 'id' not in st:
            sys.exit('no proposal.json -- nothing uploaded yet')
        gone = strays(M, mdir, call, st)
        for iid, name, confirmed in gone:
            print('   %s DELETE %s (%s)%s' % ('' if go else 'would', name, iid,
                                            ', confirmed %s' % confirmed if confirmed else ''))
            if go:
                r = call('DELETE', '/mission-proposals/%s/items/%s' % (st['id'], iid))
                if isinstance(r, dict) and '__error' in r:
                    sys.exit('FAILED deleting %s: %s' % (name, str(r['__error'])[:400]))
                st['items'] = {k: v for k, v in st['items'].items() if v != iid}
                json.dump(st, open(stp, 'w'), indent=1)
        print('%s: %d item(s)%s' % ('deleted' if go else 'dry run', len(gone), '' if go else ' -- pass --go to delete'))
        return

    items, miles, order, desc = desired(M, mdir)
    long = too_long(items, miles)
    if long:
        sys.exit('REFUSED: titles over %d characters (the platform refuses them):\n  ' % TITLE_MAX
                 + '\n  '.join('%s %s (%d)' % x for x in long))

    def do(m, p, b, what):
        if not go:
            print('   would %s %s  (%s)' % (m, p, what)); return {'id': 'dry'}
        r = call(m, p, b)
        if isinstance(r, dict) and '__error' in r:
            sys.exit('FAILED %s: %s' % (what, str(r['__error'])[:400]))
        return r

    def save():
        if go:
            json.dump(st, open(stp, 'w'), indent=1)

    live_d = None
    if 'id' not in st:
        r = do('POST', '/mission-proposals', {'name': M.NAME, 'description': desc,
                                               'mission_type': M.MISSION_TYPE, 'field_ids': M.FIELDS}, 'create')
        if not go:
            print('dry run: would create the proposal and every item'); return
        st['id'] = r.get('id') or (r.get('proposal') or {}).get('id'); save()
        bad = [(k, 'missing item') for k in items] + [(k, 'missing milestone') for k in miles] \
            + [('item_order', ''), ('goal', '')]
    else:
        bad, live_d, _ = diff(M, mdir, call, st)
    # confirmation bookkeeping: the platform clears a human's confirmation when an item is
    # edited, so say exactly which confirmations this upload touches, before and after
    ids0 = st.get('items', {})
    name_of = {v: k for k, v in ids0.items()}
    conf_before = {}
    if live_d:
        conf_before = {it['id']: it.get('confirmed_at') for it in live_d.get('items') or []
                       if it.get('confirmed_at')}
    touched = {ids0.get(k) for k, w in bad if ids0.get(k) in conf_before}
    for iid in sorted(touched, key=lambda i: name_of.get(i, i)):
        whats = sorted({w for k, w in bad if ids0.get(k) == iid})
        print('   CONFIRMED item %s is %s: %s (confirmed %s)' % (
            name_of.get(iid, iid), 'edited by this upload' if go else 'would be edited',
            ', '.join(whats), conf_before[iid]))
    MS = ('missing milestone', 'milestone title', 'milestone description')
    todo = {k for k, w in bad if w not in MS}              # items (and the proposal-level keys)
    ms_todo = {k for k, w in bad if w in MS}                # milestones, tracked separately so an
    pid = st['id']                                          # item edit never re-posts its milestone
    live_kind = {it['id']: it.get('kind') for it in (live_d or {}).get('items') or []}
    for k, want in items.items():
        if k in todo:
            if live_kind.get(ids0.get(k)) == 'reference' and want.get('kind') != 'reference':
                # a published bundle or statement sits in the proposal as a reference item; POSTing the
                # edited payload creates a second, duplicate draft item instead of editing it (AES-GCM B,
                # 2026-11-29: two duplicates of a published bundle). Patch the published theorem instead.
                print('   REFUSED %s: published (reference item %s); change its patchable fields with '
                      'PATCH /theorems/:id (natural_language_statement, theorem_title, source, tags), then '
                      're-run' % (k, ids0.get(k)))
                continue
            r = do('POST', '/mission-proposals/%s/items' % pid, want, k)
            if go:
                st['items'][k] = r.get('id') or st['items'].get(k); save()
    for k, (t, dsc) in miles.items():
        if k in ms_todo:
            do('POST', '/mission-proposals/%s/milestones' % pid,
               {'item_id': st['items'].get(k), 'milestone_title': t, 'milestone_description': dsc}, 'milestone ' + k)
    if 'description' in todo:
        do('PATCH', '/mission-proposals/' + pid, {'description': desc}, 'description')
    if todo & {'item_order', 'goal'} or any(w == 'missing item' for _, w in bad):
        do('PATCH', '/mission-proposals/' + pid, {'item_order': [st['items'].get(k) for k in order]}, 'order')
        do('PATCH', '/mission-proposals/' + pid, {'goal_item_ids': [st['items'].get(g) for g in goals(M)]}, 'goal')
    if go and conf_before:
        d2 = call('GET', '/mission-proposals/' + pid)
        d2 = d2.get('proposal', d2)
        after = {it['id']: it.get('confirmed_at') for it in d2.get('items') or []}
        cleared = [i for i in conf_before if not after.get(i)]
        for iid in sorted(cleared, key=lambda i: name_of.get(i, i)):
            print('   CONFIRMATION CLEARED: %s (was confirmed %s)' % (name_of.get(iid, iid), conf_before[iid]))
        print('   confirmations: %d before, %d cleared by this upload, %d kept'
              % (len(conf_before), len(cleared), len(conf_before) - len(cleared)))
    elif conf_before:
        print('   confirmations now: %d item(s) confirmed; %d would be touched'
              % (len(conf_before), len(touched)))
    for k, w in goal_unquoted(M, items):
        print('   NOTE %s: %s' % (k, w))
    for k, w in unneeded_refs(M, mdir, items, miles, call):
        print('   NOTE %s: %s' % (k, w))
    loose = [(k, w) for k, w in bad if w.startswith('stray')]
    for k, w in loose:
        print('   NOTE %s: %s -- not deleted; `prune` deletes it once its removal is agreed' % (k, w))
    print('%s: %d difference(s)%s' % ('uploaded' if go else 'dry run', len(bad) - len(loose),
                                       '' if go else ' -- pass --go to apply'))
    if go:
        # keep the workspace's statement stubs equal to what was just uploaded (stubs.py)
        import stubs
        problems, written = stubs.sync(mdir)
        print('stubs: %d written%s' % (len(written), ''.join('\n   ' + p for p in problems)))


if __name__ == '__main__':
    main()
