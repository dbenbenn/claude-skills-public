import re


def test_import_names_reads_module_system_forms():
    # OpenAI's sources use `public import`, `meta import` and `import all M` (oaiq-093, RiemannDiskSeed); the closure
    # walkers over raw OpenAI text read them all, and `import all M` is M
    from p2mlib.leantext import import_names
    t = ('module\nimport Mathlib.A\npublic import OAI.B\npublic meta import OAI.C\nimport all OAI.D\n'
         'meta import OAI.E\n-- import OAI.F\n\ndef x := 1\n')
    assert import_names(t) == ['Mathlib.A', 'OAI.B', 'OAI.C', 'OAI.D', 'OAI.E']


def test_strip_leanarchitect_removes_the_blueprint_annotations():
    # oaiq-083, q233: PrimeNumberTheoremAnd's sources carry LeanArchitect annotations (`import Architect`, multi-line
    # `@[blueprint …]` attributes with nested doc comments and strings, `blueprint_comment /-- … -/`, `set_option
    # lang.lemmaCmd`), which our toolchain lacks; oaiq-083's prep_upstream.py stripped them by hand
    from p2mlib.leantext import strip_leanarchitect
    t = ('import Mathlib.Analysis.Complex.Basic\nimport Architect\npublic import Architect.Basic\n\n'
         'set_option lang.lemmaCmd true\n\nopen Complex\n\n'
         'blueprint_comment /--\nIn this section, we prove the Perron formula (see `]` and /- nested -/).\n-/\n\n'
         '@[blueprint\n  (title := "SmoothExistence")\n  (statement := /--\n  A [bracket] "and a quote\n  -/)\n'
         '  (proof := /-- uses \\ref{x} -/)\n  (latexEnv := "lemma")]\n'
         'theorem smooth_existence : True := trivial\n\n'
         '@[blueprint "D" (title := "x]y")] lemma short : True := trivial\n\n'
         '@[simp, blueprint "Z"]\ntheorem kept_simp : True := trivial\n\n'
         '-- @[blueprint\n/- @[blueprint "in a comment"] -/\n'
         'theorem uses_blueprint_word : True := by\n  -- the blueprint proof\n  trivial\n')
    out = strip_leanarchitect(t)
    assert out == ('import Mathlib.Analysis.Complex.Basic\n\n\nopen Complex\n\n\n'
                   'theorem smooth_existence : True := trivial\n\n'
                   'lemma short : True := trivial\n\n'
                   '@[simp]\ntheorem kept_simp : True := trivial\n\n'
                   '-- @[blueprint\n/- @[blueprint "in a comment"] -/\n'
                   'theorem uses_blueprint_word : True := by\n  -- the blueprint proof\n  trivial\n')
    assert strip_leanarchitect(out) == out
    plain = 'import Mathlib\n\ntheorem a : True := trivial\n'
    assert strip_leanarchitect(plain) == plain


def _data_line(n):
    # q259's shape: one `def` whose value is a nested term on a single line
    return 'def big : Nat := ' + 'Nat.add 0 (' * n + '0' + ')' * n


def test_wrap_long_lines_breaks_a_long_data_line_inside_brackets_only():
    from p2mlib.leantext import wrap_long_lines
    line = _data_line(4000)                                  # ~48k characters
    text = 'import Mathlib\n\n%s\n\ntheorem t : True := trivial\n' % line
    out, left = wrap_long_lines(text, limit=20000, width=1500)
    assert left == []
    body = out.split('\n')[2:-3]
    assert max(len(x) for x in body[:-1]) < 1600 and body[-1].rstrip(')').endswith('0')   # a run of `)` has no space
    assert re.sub(r'\s+', ' ', out) == re.sub(r'\s+', ' ', text)       # whitespace only
    for x in body[1:]:
        assert x.startswith('    (') or x.startswith('    Nat.add')   # a continuation, inside the term
    assert out.split('\n')[0] == 'import Mathlib' and 'theorem t : True := trivial' in out
    assert wrap_long_lines(text, limit=len(line)) == (text, [])      # nothing over the limit: unchanged


def test_wrap_long_lines_breaks_inside_brackets_opened_after_a_by(tmp_path=None):
    # q840 (2026-12-15): the de-meta'd family-382 closure prints proofs as one line, `:= by exact (by rename_i h;
    # exact (@f (…) (…) …))`, up to 541k characters; the soundness guard's token scanner timed out on five pieces
    # (31 tries each) because a line with any `by` was left whole. A bracket opened after the `by` is parsed
    # without column positions, so its inside may be broken; the `by` level itself never is.
    from p2mlib.leantext import wrap_long_lines
    term = '(@f ' + ' '.join(['(g a (h b c))'] * 2500) + ')'
    line = 'lemma l : P := by exact (by rename_i h; exact %s)' % term
    out, left = wrap_long_lines(line, limit=20000, width=1500)
    assert left == []
    parts = out.split('\n')
    assert len(parts) > 10 and max(len(x) for x in parts) < 3100
    assert parts[0].startswith('lemma l : P := by exact (by rename_i h; exact (@f ')     # nothing broken before the term
    assert re.sub(r'\s+', ' ', out) == re.sub(r'\s+', ' ', line)
    # a `by` or `|` inside the term taints only its own bracket: no break between its tactics or alternatives
    tac = '(by ' + 'simp; ' * 400 + 'rfl)'
    alt = '(match x with ' + ' '.join(['| %d => 0' % i for i in range(400)]) + ')'
    line2 = 'lemma m : P := by exact (@f %s %s %s)' % (tac, alt, ' '.join(['(g a)'] * 4000))
    out2, left2 = wrap_long_lines(line2, limit=20000, width=1500)
    assert left2 == [] and tac in out2 and alt in out2
    assert re.sub(r'\s+', ' ', out2) == re.sub(r'\s+', ' ', line2)


def test_wrap_long_lines_keeps_literals_comments_and_column_sensitive_lines():
    from p2mlib.leantext import wrap_long_lines
    s = '"' + 'a b (c ' * 400 + '"'
    lit = 'def s : List String := [' + ', '.join([s] * 20) + ']'           # spaces inside strings only... and after commas
    out, left = wrap_long_lines(lit, limit=20000, width=1500)
    assert left == [] and all(s in out for _ in [0])                     # no string was cut
    assert re.sub(r'\s+', ' ', out) == re.sub(r'\s+', ' ', lit)
    tactic = 'theorem x : P := (by ' + 'simp; ' * 5000 + 'rfl)'          # a tactic block: columns matter
    out, left = wrap_long_lines('-- c\n' + tactic, limit=20000)
    assert out == '-- c\n' + tactic and left == [2]
    com = '/- ' + 'x (y ' * 6000 + '-/'                                 # a comment has no code to break
    assert wrap_long_lines(com, limit=20000) == (com, [1])               # reported: every line left long is


def test_longest_line():
    from p2mlib.leantext import longest_line
    assert longest_line('a\n' + 'b' * 30 + '\n' + 'c' * 40 + '\nd', limit=25) == (3, 40)
    assert longest_line('short\nlines', limit=25) is None


def test_wrap_long_lines_never_breaks_directly_in_a_have_value():
    # q844, q857: `(have this := @f (…) (…) … ; this)` on a 129k-character line got a continuation left of the `have`
    # column, and the term ended there ("unexpected token ';'")
    from p2mlib.leantext import wrap_long_lines
    for kw in ('have this :=', 'let x :=', 'show P from', 'suffices h : P from'):
        val = '(%s @f %s ; this)' % (kw, ' '.join(['(g a)'] * 400))
        line = 'lemma m : P := @h %s %s' % (val, '(' + ' '.join(['(g a)'] * 4000) + ')')
        out, left = wrap_long_lines(line, limit=20000, width=1500)
        assert left == [] and val in out, kw


def _block_columns(out):
    """(column of the first tactic, columns of the tactics after a `;` or `|`) of the one `by have` block in `out`."""
    rows = out.split('\n')
    first = next(r.index('have ec_h') for r in rows if 'have ec_h' in r)
    later = [r.index(t) for r in rows for t in ('first | exact ec_h', 'done') if t in r]
    return first, later


def test_wrap_long_lines_keeps_a_later_tactic_right_of_its_block():
    # q900, 2026-12-26 (OAIQ895SHA403, 408 and 388): `((by have ec_h := (huge); first | exact ec_h | (done)))` was broken
    # inside `(huge)`, which is allowed, and `first` came out left of `have`: "unexpected identifier; expected ')'"
    from p2mlib.leantext import wrap_long_lines
    huge = '(' + ' '.join('(f%d x)' % i for i in range(3000)) + ')'
    for lead in (400, 900, 1400):
        line = 'theorem t : g (h ' + 'a' * lead + ' ((by have ec_h := (k ' + huge + '); first | exact ec_h | (done)) z)) := q'
        out, left = wrap_long_lines(line, limit=20000, width=1500)
        assert left == [] and '\n' in out
        assert ' '.join(x.strip() for x in out.split('\n')) == line      # only the white space changed
        first, later = _block_columns(out)
        assert len(later) == 2 and all(c >= first for c in later), (lead, first, later)
    # not in brackets at all: the same block as the whole proof of a one-line lemma
    line = 'theorem t : ' + 'p' * 700 + ' := by have ec_h := (k ' + huge + '); first | exact ec_h | (done)'
    first, later = _block_columns(wrap_long_lines(line, limit=20000, width=1500)[0])
    assert all(c >= first for c in later)


def test_wrap_long_lines_leaves_a_block_alone_that_is_right_already():
    # the padding is only for lines that need it: files measured or published before keep their bytes
    from p2mlib.leantext import wrap_long_lines
    huge = '(' + ' '.join('(f%d x)' % i for i in range(3000)) + ')'
    line = 'theorem t : g (by have ec_h := (k ' + huge + '); first | exact ec_h | (done)) := q'
    out, _ = wrap_long_lines(line, limit=20000, width=1500)
    assert all(r.startswith('    ') and not r.startswith('     ') for r in out.split('\n')[1:])


def test_wrap_long_lines_never_breaks_between_the_tactics_of_a_bracket():
    # q900, the same three bundles: `first | exact ec_h | ((skip); (try …); (try …))`; the bracket holds no `by`, so it
    # counted as a term and was broken after a `;`: "unexpected token '('; expected ')'"
    from p2mlib.leantext import wrap_long_lines
    tail = '((skip); (try unfold %s at ec_h); (try delta c at ec_h); exact ec_h)' % ' '.join(['Aa.b'] * 40)
    huge = '(' + ' '.join('(f%d x)' % i for i in range(3000)) + ')'
    for lead in range(0, 3000, 97):
        line = 'theorem t : g (h ((by have ec_h := (%s); first | exact ec_h | %s) %s)) := q' % ('a' * lead, tail, huge)
        out, left = wrap_long_lines(line, limit=20000, width=1500)
        assert left == [] and tail in out, lead
    # an argument of a tactic in such a bracket is not moved left of the tactic either
    line = 'theorem t : p := by (skip; exact f %s)' % huge
    assert 'by (skip; exact f (' in wrap_long_lines(line, limit=20000, width=1500)[0]


def test_wrap_long_lines_keeps_a_value_right_of_a_let_on_the_line_before():
    # q903, 2026-12-27 (SAV.MX.DynData.price_tor): `let c :=` stood on a line of its own at column 5 (here 12), in a bracket, and its
    # value on the next line was broken between its arguments, which came out at column 4, left of the `let`: they were
    # read as the `let`'s body, "unexpected token ';'"
    from p2mlib.leantext import wrap_long_lines
    huge = ' '.join('(f%d x)' % i for i in range(3000))
    text = 'theorem t : p := (g fun (a : _) ↦\n            let c :=\n              h %s (k %s) w;\n            c)'
    out, left = wrap_long_lines(text % ('(u v)', huge), limit=20000, width=1500)
    assert left == [] and ' '.join(out.split()) == ' '.join((text % ('(u v)', huge)).split())
    assert 'h (u v) (k (f0 x)' in out                               # broken inside `(k …)` only
    out, left = wrap_long_lines(text % (huge, 'y'), limit=20000, width=1500)
    rows = out.split('\n')
    assert left == [] and len(rows) > 5 and not any(r.lstrip().startswith('(f') for r in rows)    # never between them
    assert all(len(r) - len(r.lstrip()) > 12 for r in rows[2:-1])    # and what follows a broken one stays right of `let`
