"""References to the port's own auxiliary proofs (`X._proof_N`) in de-metaprogrammed terms (option --aux-proofs).

Lean names a proof it abstracts from the definition X `X._proof_N`, unless the file already holds an identical one: in
a merged bundle X then reuses that one and the name does not exist ("Unknown constant", after hours of gen; q840,
q841, q844, q852, q857). The carve graph does not follow such a constant either.

A reference that is a bare argument (`f X._proof_1 a`) is an instance argument (`Nat.AtLeastTwo (1 + 1)`, `CharZero
qbar`: all of them in q840, q844 and q855), so `apply` writes `inferInstance`. Never `by infer_instance`: a tactic
block runs last, so Lean unified a 900 KB term with 85 such holes still open and timed out (q844,
EquationsOnAffinePatches). One applied to arguments (`X._proof_1 a b`) can be an equation: it stays and is reported,
for a port patch naming it as a theorem of its own (openai-ports/q855-schanuel/tools-q857wrap/alias_aux.py).
References to Mathlib's and core's auxiliary proofs are left alone: those exist in every file.

A source that declares one itself (`theorem X._proof_1`, written before X by oai-demeta, family 386) gets it renamed
`X.auxProof_1`, with every reference, shortened or not: LeanInfo's graph skips internal names, so the carve would
neither publish the theorem nor see who uses it."""
import re

from .leantext import code_only
from .portprivacy import declarations

_REF = re.compile(r"(?<![\w.'@])(?P<at>@?)(?P<owner>[^\s()\[\]{},⟨⟩@.]+(?:\.[^\s()\[\]{},⟨⟩@.]+)*)\._proof_\d+(?![\w'.])")
_OPEN = '([{⟨'
_SPLIT = ('↦', '=>', ':=', 'fun', 'by', 'exact', 'refine', 'from', '<|', '$', '=', ':', '→', 'let', 'have', 'show')


def _bare(code, m):
    """Is reference m an argument by itself?"""
    a, b = m.span()
    if m.group('at'):
        return False
    before = code[code.rfind('\n', 0, a) + 1:a]
    if before.endswith('('):                      # (X._proof_1), not (X._proof_1 a)
        return code[b:b + 1] == ')'
    prev = before.split()[-1] if before.strip() else ''
    return before.endswith(' ') and bool(prev) and prev not in _SPLIT and prev[-1] not in _OPEN + ',;|'


def owned(sources):
    """The full names the port's modules declare, for module_sources' {module: (short, text)}."""
    return {d.full for _, t in sources.values() for d in declarations(t) if d.full}


_DECLARED = re.compile(r"\b(?:theorem|lemma)[ \t\n]+(?:_root_\.)?(\S+?\._proof_\d+)(?![\w']|\.[^{])")
_ANY = re.compile(r"(?<![\w.'])(?P<name>[^\s()\[\]{},⟨⟩@.]+(?:\.[^\s()\[\]{},⟨⟩@.]+)*)\._proof_(?P<n>\d+)(?![\w']|\.[^{])")


def rename_declared(sources):
    """(sources, count): each `X._proof_N` the sources declare by its full name, renamed `X.auxProof_N` everywhere. A
    reference may leave out leading components (the namespace it stands in)."""
    names = {n for _, t in sources.values() if '._proof_' in t for n in _DECLARED.findall(code_only(t))}
    if not names:
        return sources, 0
    tails = {'.'.join(n.split('.')[k:]) for n in names for k in range(n.count('.'))}

    def rep(m):
        full = '%s._proof_%s' % (m.group('name'), m.group('n'))
        return m.group('name') + '.auxProof_' + m.group('n') if full.removeprefix('_root_.') in tails else m.group()
    return {m: (s, _ANY.sub(rep, t) if '._proof_' in t else t) for m, (s, t) in sources.items()}, len(names)


def apply(sources):
    """(sources rewritten, {'rewritten': count, 'left': [(module, line, reference)]}, and 'renamed': count when the
    sources declare some themselves)."""
    sources, renamed = rename_declared(sources)
    out, count, left, own = {}, 0, [], None
    for m, (short, t) in sources.items():
        if '._proof_' in t:
            if own is None:
                # a reference inside `namespace OAI.X` may leave out leading components (q895: `ACT.box._proof_1`)
                own = {'.'.join(n.split('.')[k:]) for n in owned(sources) for k in range(n.count('.') + 1)}
            code, edits = code_only(t), []
            for r in _REF.finditer(code):
                if r.group('owner').removeprefix('_root_.') not in own:
                    continue
                if _bare(code, r):
                    edits.append(r.span())
                else:
                    left.append((m, code.count('\n', 0, r.start()) + 1, r.group().lstrip('@')))
            for a, b in reversed(edits):
                t = t[:a] + 'inferInstance' + t[b:]
            count += len(edits)
        out[m] = (short, t)
    return out, {'rewritten': count, 'left': left, **({'renamed': renamed} if renamed else {})}
