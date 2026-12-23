"""References to the port's own auxiliary proofs (`X._proof_N`) in de-metaprogrammed terms (option --aux-proofs).

Lean names a proof it abstracts from the definition X `X._proof_N`, unless the file already holds an identical one: in
a merged bundle X then reuses that one and the name does not exist ("Unknown constant", after hours of gen; q840,
q841, q844, q852, q857). The carve graph does not follow such a constant either.

A reference that is a bare argument (`f X._proof_1 a`) is an instance argument (`Nat.AtLeastTwo (1 + 1)`, `CharZero
qbar`: all of them in q840, q844 and q855), so `apply` writes `inferInstance`. Never `by infer_instance`: a tactic
block runs last, so Lean unified a 900 KB term with 85 such holes still open and timed out (q844,
EquationsOnAffinePatches). One applied to arguments (`X._proof_1 a b`) can be an equation: it stays and is reported,
for a port patch naming it as a theorem of its own (openai-ports/q855-schanuel/tools-q857wrap/alias_aux.py).
References to Mathlib's and core's auxiliary proofs are left alone: those exist in every file."""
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


def apply(sources):
    """(sources rewritten, {'rewritten': count, 'left': [(module, line, reference)]})."""
    out, count, left, own = {}, 0, [], None
    for m, (short, t) in sources.items():
        if '._proof_' in t:
            own = owned(sources) if own is None else own
            code, edits = code_only(t), []
            for r in _REF.finditer(code):
                if r.group('owner') not in own:
                    continue
                if _bare(code, r):
                    edits.append(r.span())
                else:
                    left.append((m, code.count('\n', 0, r.start()) + 1, r.group().lstrip('@')))
            for a, b in reversed(edits):
                t = t[:a] + 'inferInstance' + t[b:]
            count += len(edits)
        out[m] = (short, t)
    return out, {'rewritten': count, 'left': left}
