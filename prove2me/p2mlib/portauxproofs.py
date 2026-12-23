"""References to the port's own auxiliary proofs (`X._proof_N`) in de-metaprogrammed terms (option --aux-proofs).

Lean names a proof it abstracts from the definition X `X._proof_N`, unless the file already holds an identical one: in
a merged bundle X then reuses that one and the name does not exist ("Unknown constant", after hours of gen; q840,
q841, q844, q852, q857). The carve graph does not follow such a constant either. Nearly all are instance arguments
(`Nat.AtLeastTwo (1 + 1)`, `CharZero qbar`), so `apply` writes
`(by first | infer_instance | omega | exact X._proof_N)`: by instance search or arithmetic where that works, else
the name as before. It touches only what is clearly an argument; the rest is reported, for a port patch
naming the proof as a theorem of its own (openai-ports/q855-schanuel/tools-q857wrap/alias_aux.py). References to Mathlib's and core's auxiliary proofs are left alone: those exist in every file."""
import re

from .leantext import code_only
from .portprivacy import declarations

_REF = re.compile(r"(?<![\w.'@])(?P<at>@?)(?P<owner>[^\s()\[\]{},⟨⟩@.]+(?:\.[^\s()\[\]{},⟨⟩@.]+)*)\._proof_\d+(?![\w'.])")
_OPEN, _CLOSE = '([{⟨', ')]}⟩'
_SPLIT = ('↦', '=>', ':=', 'fun', 'by', 'exact', 'refine', 'from', '<|', '$', '=', ':', '→', 'let', 'have', 'show')


def _group_end(code, i):
    """The offset just past the bracket that closes the one at code[i], or None."""
    depth = 0
    for m in re.compile(r'[()\[\]{}⟨⟩]').finditer(code, i):
        depth += 1 if m.group() in _OPEN else -1
        if not depth:
            return m.end() if m.group() == ')' else None
    return None


def _span(code, m):
    """(start, end) of the argument a reference is or heads, or None when that is not plain."""
    a, b = m.span()
    before = code[code.rfind('\n', 0, a) + 1:a]
    if before.endswith('('):                      # (X._proof_1) or (@X._proof_1 a b)
        e = _group_end(code, a - 1)
        inside = code[b:e - 1] if e else None
        if e is None or re.search(r'\bfun\b|\bby\b|[↦,:▸|$]|:=|<\|', re.sub(r'\([^()]*\)', '', inside)):
            return None
        return a - 1, e
    prev = before.split()[-1] if before.strip() else ''
    if m.group('at') or not before.endswith(' ') or not prev or prev in _SPLIT or prev[-1] in _OPEN + ',;|':
        return None
    return a, b


def owned(sources):
    """The full names the port's modules declare, for module_sources' {module: (short, text)}."""
    return {d.full for _, t in sources.values() for d in declarations(t) if d.full}


def apply(sources):
    """(sources rewritten, {'rewritten': count, 'left': [(module, line, reference)]})."""
    out, count, left, own = {}, 0, [], None
    for m, (short, t) in sources.items():
        if '._proof_' in t:
            own = owned(sources) if own is None else own
            code, edits, at = code_only(t), [], 0
            for r in _REF.finditer(code):
                if r.group('owner') not in own or r.start() < at:
                    continue
                s = _span(code, r)
                if s is None:
                    left.append((m, code.count('\n', 0, r.start()) + 1, r.group().lstrip('@')))
                    continue
                edits.append(s)
                at = s[1]
            for a, b in reversed(edits):
                body = t[a + 1:b - 1] if t[a] == '(' else t[a:b]
                t = t[:a] + '(by first | infer_instance | omega | exact ' + body + ')' + t[b:]
            count += len(edits)
        out[m] = (short, t)
    return out, {'rewritten': count, 'left': left}
