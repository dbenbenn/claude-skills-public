"""Cut a context command Lean rejects from a carved file, and nothing else.

A carved file keeps or drops each context command (`variable`, `local notation`, `open`,
`include`, `omit`, `attribute [local …]`) by reading source text, and each sharpened rule exposed
the edge of another (Erdős 3 v2, 2026-10-16/17: a notation kept for a one-letter token match whose
variables were rightly dropped, a variable needing an instance nothing kept brought in, …). Lean's
error points at the exact line. A context command (including a `local instance`, which the carver
re-emits for every kept declaration in its scope) that does not elaborate cannot be what a kept
declaration needs (if it were, that declaration fails next, and an error inside a declaration is
never repaired), so cutting it is safe.

* `error_lines(compiler_output)` -> line numbers of the errors.
* `repair(text, compiler_output_lines)` -> (new text, [cut command texts]), or None when any error
  is outside a context command (a person looks).
* `apply_cuts(text, cuts)` -> (new text, applied, stale): recorded cuts re-applied after the file
  is generated again, each only where its exact text still stands as a command.
"""
import re

ERROR = re.compile(r'^\S*?:(\d+):(\d+): error\b', re.M)
CONTEXT = re.compile(r'(?:variable|include|omit|open|local\s+(?:notation3?|infixl?|infixr|prefix|postfix|instance)|'
                     r'attribute\s*\[\s*local\b)')
STARTS = re.compile(r'^(?:/--|@\[|[A-Za-z_#])')


def error_lines(output):
    return [int(m.group(1)) for m in ERROR.finditer(output)]


def _errors(output):
    """[(line, column)] of the errors (Lean columns count code points, as Python strings do)."""
    if isinstance(output, str):
        return [(int(m.group(1)), int(m.group(2))) for m in ERROR.finditer(output)]
    return [(int(m.group(1)), int(m.group(2))) for o in output for m in [ERROR.match(o)] if m]


OPEN, CLOSE = '([{⦃', ')]}⦄'


def _groups(cmd):
    """[(start, end)] of the top-level binder groups of a `variable` command's text."""
    out, depth, start = [], 0, None
    for i, ch in enumerate(cmd):
        if ch in OPEN:
            if depth == 0:
                start = i
            depth += 1
        elif ch in CLOSE and depth:
            depth -= 1
            if depth == 0:
                out.append((start, i + 1))
    return out


def _without(cmd, a, b):
    """cmd without cmd[a:b] and the blanks it leaves (a line left empty goes)."""
    left, right = cmd[:a].rstrip(' '), cmd[b:].lstrip(' ')
    if left.endswith('\n') and (right.startswith('\n') or not right):
        left = left[:-1]
    elif not left.endswith('\n') and not right.startswith('\n') and right:
        left += ' '
    return left + right


def _commands(text):
    """[(first line, last line, text)] of the top-level commands: a command starts at column 0 and
    runs until the next line that starts one (blank lines end it too)."""
    lines = text.split('\n')
    out, cur = [], None
    for i, l in enumerate(lines, 1):
        if l and not l[0].isspace() and STARTS.match(l):
            if cur:
                out.append(cur)
            cur = [i, i]
        elif cur and l.strip():
            cur[1] = i                                   # a continuation line
        elif cur:
            out.append(cur)
            cur = None
    if cur:
        out.append(cur)
    return [(a, b, '\n'.join(lines[a - 1:b])) for a, b in out]


def _is_context(cmd):
    return bool(CONTEXT.match(cmd)) and not cmd.startswith('scoped[')


LOCAL_NOTATION = re.compile(r'local\s+(?:notation3?|infixl?|infixr|prefix|postfix)\b')


def _declared_twice(output, ln):
    """Does Lean say, at line ln, that something "has already been declared"?"""
    lines = output.split('\n') if isinstance(output, str) else output
    return any(m and int(m.group(1)) == ln and 'has already been declared' in o
               for o in lines for m in [ERROR.match(o)])


def _used_after(text, cmd, last):
    """Does a command after line `last` use a token the notation command cmd declares?"""
    from .carve import _notation_tokens, _uses_token
    from .leantext import strip
    rest = strip('\n'.join(text.split('\n')[last:]))
    return any(_uses_token(rest, tok) for tok in _notation_tokens(cmd))


def repair(text, output, statement=False):
    """statement: the file states a theorem to publish; an `include`/`omit` decides its hypotheses,
    so it is never cut (the proof's type check is what judges any other cut)."""
    errs = _errors(output)
    if not errs:
        return None
    cmds = _commands(text)
    whole, parts = [], []                 # whole commands; (command text, group text) to cut
    for ln, col in errs:
        hit = next((c for c in cmds if c[0] <= ln <= c[1]), None)
        if hit is None or not _is_context(hit[2]):
            return None
        if statement and re.match(r'(?:include|omit)\b', hit[2]):
            return None
        # a local notation declared twice is fine itself, and what follows uses it: cut, it turned
        # the error into "Unknown identifier" at its first use (q142 JointDickman: a named notation
        # in both the piece and its statement, cut from the piece by the server-shape check's repair)
        if LOCAL_NOTATION.match(hit[2]) and _declared_twice(output, ln) and _used_after(text, hit[2], hit[1]):
            return None
        a, _, cmd = hit
        if cmd.startswith('variable'):
            lines = cmd.split('\n')
            off = sum(len(l) + 1 for l in lines[:ln - a]) + col
            gs = _groups(cmd)
            g = next(((x, y) for x, y in gs if x <= off < y), None)
            if g and len(gs) > 1:
                if (cmd, cmd[g[0]:g[1]]) not in parts:
                    parts.append((cmd, cmd[g[0]:g[1]]))
                continue
        if cmd not in whole:
            whole.append(cmd)
    cut = list(whole) + [grp for cmd, grp in parts if cmd not in whole]
    new, applied, _ = apply_cuts(text, cut)
    return new, applied


def apply_cuts(text, cuts):
    """Re-apply recorded cuts: a whole command where its exact text stands as a command, a binder
    group (text starting with a bracket) where it stands as a group of a `variable` command."""
    applied, stale = [], []
    for c in cuts:
        if '\0' in c:                    # `old\\0new`: the command `old` is replaced by `new`
            old, new = c.split('\0', 1)
            pat = re.compile(r'(^|\n)' + re.escape(old) + r'\n')
            if pat.search(text):
                text = pat.sub(lambda m: m.group(1) + new + '\n', text, count=1)
                applied.append(c)
            continue
        pat = re.compile(r'(^|\n)' + re.escape(c) + r'\n(\n?)')
        if pat.search(text):
            text = pat.sub(lambda m: m.group(1), text, count=1)
            applied.append(c)
            continue
        done = False
        if c[:1] in OPEN:
            for a, b, cmd in _commands(text):
                if not cmd.startswith('variable'):
                    continue
                g = next(((x, y) for x, y in _groups(cmd) if cmd[x:y] == c), None)
                if g:
                    new_cmd = _without(cmd, *g)
                    i = text.index(cmd)
                    text = text[:i] + new_cmd + text[i + len(cmd):]
                    done = True
                    break
        (applied if done else stale).append(c)
    return text, applied, stale


HIDING = re.compile(r'attribute \[-(?:instance|simp)\]')


def _hiding(text):
    """[(first line, last line, text)] of the file's `attribute [-instance] …` and `attribute [-simp] …` commands."""
    return [c for c in _commands(text) if HIDING.match(c[2])]


def hidden_names(text, output):
    """The names the file's hiding commands list, when an error in `output` is an unknown constant in one of them, else
    []. The generator hides what a file's imports show and the source module did not see; once `--drop-false-edges` has
    replaced an import, some of those names are gone, and Lean reports one per compile (q901: 25 in one proof)."""
    cmds = _hiding(text)
    lines = [int(m.group(1)) for m in ERROR.finditer(output)
             if 'Unknown constant' in output[m.start():output.find('\n', m.start()) % (len(output) + 1)]]
    if not any(a <= ln <= b for ln in lines for a, b, _ in cmds):
        return []
    return list(dict.fromkeys(n for _, _, c in cmds for n in HIDING.sub('', c).split()))


def hidden_cuts(text, gone):
    """The cuts (apply_cuts) that take the names `gone` out of the file's hiding commands; a command left with none goes."""
    cuts = []
    for _, _, cmd in _hiding(text):
        names = HIDING.sub('', cmd).split()
        left = [n for n in names if n not in gone]
        if len(left) == len(names):
            continue
        lines, cur = [], HIDING.match(cmd).group(0)
        for n in left:
            if len(cur) + len(n) > 1000:
                lines.append(cur)
                cur = ' '
            cur += ' ' + n
        cut = cmd + ('\0' + '\n'.join(lines + [cur]) if left else '')
        if cut not in cuts:
            cuts.append(cut)
    return cuts
