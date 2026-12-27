"""Long `let` chains under `exact`, turned into tactic `let`s.

OpenAI's dumped proofs hold chains of hundreds of `let`s. Written as one term, `exact (let a := …; let b := …; body)`,
Lean abstracts the whole rest of the term again at every `let`, so the time grows with the square of the length: 1,628
`let`s took 58 s here and ran past the verifier's 300 s (q895, settle_gates, 2026-12-26). As tactics,
`(let a := …; let b := …; exact (body))`, the same proof takes 7 s. The kernel sees the same term either way.

A module of its own: the carve's graph cache is keyed on the text of carve.py, leantext.py and their siblings.
"""
import re

MIN_LETS = 50

_HEAD = re.compile(r"(?<![\w.'!?])exact \((?=\s*let\s)")
_LET = re.compile(r"let\s+(?:\w+)\s*(?::=|:)")
_CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'")
# what may follow the closing parenthesis when it ends the `exact`
_END = re.compile(r'[ ]*(?:\n(?!\s*(?:\.\w|⁻¹|▸|<\||\|>))|\Z|[;)⟩,}]|<;>|--|/-|\|(?![|>]))')
# what opens a block whose next line is lined up with its first
_BLOCK = re.compile(r"(?<![\w.'!?])(?:by|do|calc)(?![\w'!?])|=>|·")
_OPEN, _CLOSE = '([{⟨⦃', ')]}⟩⦄'


def _skip(s, i):
    """The index after a comment, string or character literal starting at `i`, or `i` itself."""
    if s.startswith('--', i):
        j = s.find('\n', i)
        return len(s) if j < 0 else j
    if s.startswith('/-', i):
        depth, j = 1, i + 2
        while depth and j < len(s):
            if s.startswith('/-', j):
                depth, j = depth + 1, j + 2
            elif s.startswith('-/', j):
                depth, j = depth - 1, j + 2
            else:
                j += 1
        return j
    if s[i] == '"':
        j = i + 1
        while j < len(s) and s[j] != '"':
            j += 2 if s[j] == '\\' else 1
        return j + 1
    if s[i] == "'" and not (i and (s[i - 1].isalnum() or s[i - 1] in "_'!?")):
        m = _CHAR.match(s, i)
        if m:
            return m.end()
    return i


def _chain(s, i):
    """The chain of `let`s whose text starts at `i`, inside a parenthesis: (their number, the index of the body, the index
    of the closing parenthesis, the leftmost column of a `let` or body after the first), or None when it does not read as `let x := v;` one after the other."""
    n, body, depth, at_item, inner, left = 0, None, 0, True, 0, None
    while i < len(s):
        j = _skip(s, i)
        if j > i:
            i = j
            continue
        c = s[i]
        if at_item and not c.isspace():
            at_item = False
            if n:
                col = i - (s.rfind('\n', 0, i) + 1)
                left = col if left is None else min(left, col)
            if _LET.match(s, i):
                n, i = n + 1, i + 3
                continue
            body = i
        if c in _OPEN:
            depth += 1
        elif c in _CLOSE:
            if depth == 0:
                return (n, body, i, left) if c == ')' and body is not None else None
            depth -= 1
        elif body is None and depth == 0:
            if c == ';':
                if inner:
                    inner -= 1   # it ends a `let` inside the value: `fun x ↦ let y := v; …`
                else:
                    at_item = True
            elif (c.isalpha() or c == '_') and not (s[i - 1].isalnum() or s[i - 1] in "_.'!?"):
                word = re.compile(r"[\w'!?]+").match(s, i).group()
                if word in ('by', 'do', 'calc'):
                    return None   # a tactic block would take the next `;` as its own
                inner += word in ('let', 'have', 'letI', 'haveI', 'suffices')
                i += len(word)
                continue
        i += 1
    return None


_FUN = re.compile(r"(?<![\w.'!?])refine \(\s*fun \((\w+) :")


def _closing(s, i):
    """The index of the parenthesis closing the one opened just before `i`, or None."""
    depth = 0
    while i < len(s):
        j = _skip(s, i)
        if j > i:
            i = j
            continue
        if s[i] in _OPEN:
            depth += 1
        elif s[i] in _CLOSE:
            if depth == 0:
                return i if s[i] == ')' else None
            depth -= 1
        i += 1
    return None


def flatten_fun(text, min_lets=MIN_LETS):
    """`text` with every `refine (fun (x : T) ↦ let …; body) ?_` of at least `min_lets` `let`s written as
    `refine (fun (x : T) ↦ by (let …; exact (body))) ?_`: a chain under a term-mode `fun` times out on the
    verifier (q895, ec_U184497_8; q903, Peel.pick_gates), the same steps as tactics do not."""
    out, at = [], 0
    for m in _FUN.finditer(text):
        if m.start() < at:
            continue
        end = _closing(text, m.end())
        arrow = re.compile(r'\s*(?:↦|=>)[ ]*').match(text, end + 1) if end is not None else None
        got = _chain(text, arrow.end()) if arrow else None
        if not got or got[0] < min_lets or not re.match(r'\s*\?_[ ]*(?:\n|\Z)', text[got[2] + 1:]):
            continue
        n, body, close, left = got
        first = arrow.end() + len(text[arrow.end():]) - len(text[arrow.end():].lstrip())
        pad = '\n' + ' ' * left
        own = '\n' + ' ' * (body - (text.rfind('\n', 0, body) + 1)) if '\n' in text[body:close] else ''
        out += [text[at:arrow.end()].rstrip(), ' by (', pad, text[first:body], 'exact (', own, text[body:close], '))']
        at = close
    return ''.join(out) + text[at:]


def flatten(text, min_lets=MIN_LETS):
    """`text` with every `exact (let …; body)` of at least `min_lets` `let`s written as `(let …; exact (body))`,
    and those under a `refine (fun … ↦ …) ?_` too (flatten_fun)."""
    text = flatten_fun(text, min_lets)
    out, at = [], 0
    for m in _HEAD.finditer(text):
        if m.start() < at:
            continue
        got = _chain(text, m.end())
        if not got or got[0] < min_lets:
            continue
        n, body, close, left = got
        if not _END.match(text, close + 1):
            continue   # `(…).1`, `(…) x`, `(…) <| …`: the parenthesis is part of a larger term
        first = m.end() + len(text[m.end():]) - len(text[m.end():].lstrip())
        lead = text[m.end():first]
        if first - (text.rfind('\n', 0, first) + 1) - ('\n' not in lead) * len('exact ') > left:
            lead = '\n' + ' ' * left      # tactics stand at the first one's column or right of it
        col = lambda i: i - (text.rfind('\n', 0, i) + 1)
        # layout is read from columns, so a block opened on a line this lengthens must stay where it was: a body over
        # several lines starts a line of its own, and so does what follows the chain when it opens a block (q895, vol_gust)
        own = '\n' + ' ' * col(body) if '\n' in text[body:close] else ''
        out += [text[at:m.start()], '(', lead, text[first:body], 'exact (', own, text[body:close], '))']
        at = close + 1
        rest = text[at:(text.find('\n', at) + 1 or len(text) + 1) - 1]
        block = _BLOCK.search(rest)
        if block:      # broken right before the block: `.mpr`, `,` and closing parentheses stay with what they follow
            out += [rest[:block.start()].rstrip(' '), '\n', ' ' * col(at + block.start())]
            at += block.start()
    return ''.join(out) + text[at:]


_DECL = re.compile(r"(?m)^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma) \S+")
_STOP = re.compile(r"\n(?:end|theorem|lemma|def|abbrev|instance|section|namespace|@\[|set_option|open|variable)\b")


def _conclusion(text, i):
    """For a declaration whose header ends at `i` (just after its name): (start, end) of its conclusion, the text
    between the binders' colon and the `:=` of a tactic proof, or None (a term proof, or no colon found)."""
    depth, colon = 0, None
    while i < len(text):
        j = _skip(text, i)
        if j > i:
            i = j
            continue
        c = text[i]
        if c in _OPEN:
            depth += 1
        elif c in _CLOSE:
            depth -= 1
        elif depth == 0:
            if _STOP.match(text, i):
                return None
            if colon is None and text.startswith(' :', i) and not text.startswith(' :=', i):
                colon = i + 2
            elif colon is not None and text.startswith(':=', i):
                if re.match(r'\s*by[\s{(]', text[i + 2:i + 40]):
                    return colon, i
        i += 1
    return None


def flatten_conclusions(text, min_lets=MIN_LETS):
    """`text` with every theorem whose conclusion is a chain of at least `min_lets` `let`s written with the
    conclusion `(by (let …; exact (body)) : Prop)`: the same elaborated type (Expr-equal), but the chain is no
    longer abstracted again at every `let`. q901, ec_U45437_4: a 92-let conclusion timed out on the verifier four
    times, as a statement and as a hypothesis; written this way it published (private probe, 188 s)."""
    out, at = [], 0
    for m in _DECL.finditer(text):
        if m.start() < at:
            continue
        got = _conclusion(text, m.end())
        if not got:
            continue
        a, b = got
        concl = text[a:b].strip()
        if not concl.startswith('let '):
            continue
        w = '(' + concl + ')'
        ch = _chain(w, 1)
        if not ch or ch[0] < min_lets:
            continue
        n, body, close, left = ch
        lead = w[1:body].rstrip()
        first, rest = (lead.split('\n', 1) + [''])[:2]
        lead = ' ' * (left or 0) + first.strip() + ('\n' + rest if rest else '')
        own = '\n' + ' ' * (body - (w.rfind('\n', 0, body) + 1)) if '\n' in w[body:close] else ''
        out += [text[at:a].rstrip(), '\n    (by (\n', lead, '\n', ' ' * (left or 0), 'exact (', own, w[body:close].rstrip(),
                ')) : Prop) ']
        at = b
    return ''.join(out) + text[at:]
