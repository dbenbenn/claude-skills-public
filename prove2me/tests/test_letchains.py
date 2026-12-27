"""p2mlib.letchains: long `exact (let …; body)` chains as tactic `let`s."""
from p2mlib import letchains as LC


def chain(n, body='c1', value='c0', head='  exact ('):
    return head + '\n' + ''.join(' let c%d := %s;\n' % (i, value) for i in range(n)) + ' ' + body + ')'


def test_a_long_chain_becomes_tactic_lets():
    s = 'theorem t : True := by\n' + chain(60, body='f c1') + '\n\nend X\n'
    t = LC.flatten(s)
    assert 'exact (\n let' not in t
    assert t.startswith('theorem t : True := by\n  (\n let c0 := c0;\n')
    assert t.endswith(' let c59 := c0;\n exact (f c1))\n\nend X\n')
    assert LC.flatten(t) == t


def test_a_short_chain_stays():
    s = 'theorem t : True := by\n' + chain(5)
    assert LC.flatten(s) == s
    assert LC.flatten(s, 5) != s


def test_a_semicolon_inside_a_value_does_not_end_it():
    # settle_gates: `fun … ↦ let c := v; …` in values and in the body, without parentheses around it
    s = chain(60, value='fun (m : c8) ↦ let d := g m; d', body='h fun x ↦ let e := x; e')
    t = LC.flatten(s)
    assert t.count('let d := g m; d;') == 60
    assert t.endswith(' exact (h fun x ↦ let e := x; e))')


def test_brackets_comments_strings_and_chars_are_skipped():
    s = chain(60, value="g (a; b) \");\" ';' ')' x' /- ); -/ h' -- ) ;\n   z")
    t = LC.flatten(s)
    assert t != s and t.count('(') == s.count('(') + 1 and t.endswith('exact (c1))')


def test_a_chain_that_is_part_of_a_larger_term_stays():
    s = chain(60)
    for after in ('.1', '⁻¹', ' x', ' ▸ h', ' <| h', ' |>.1'):
        assert LC.flatten(s + after) == s + after, after
    for after in ('\n', ')', '⟩', ' <;> simp', '; simp', ' }', ' | skip'):
        assert LC.flatten(s + after) != s + after, after


def test_a_tactic_block_in_a_value_is_left_alone():
    s = chain(60, value='by simp')
    assert LC.flatten(s) == s
    assert LC.flatten(chain(60, value='(by simp; rfl)')) != chain(60, value='(by simp; rfl)')


def test_a_word_ending_in_exact_is_not_the_tactic():
    s = chain(60, head='  my.exact (')
    assert LC.flatten(s) == s


def test_an_unclosed_chain_stays():
    s = chain(60)[:-1]
    assert LC.flatten(s) == s


def test_the_first_let_is_not_right_of_the_others():
    # q895, Grid.Good.gx: `exact (let c0 := …;` with `let c1` at the left margin parses as a term, but as tactics
    # every item must stand at the first one's column or to its right
    s = '          | exact (by rename_i h; exact (let c0 := v;\n' + ''.join('let c%d := v;\n' % i for i in range(1, 60)) + '    f c1))\n'
    t = LC.flatten(s)
    assert t.startswith('          | exact (by rename_i h; (\nlet c0 := v;\nlet c1 := v;\n')
    assert t.endswith('    exact (f c1)))\n')
    # a body left of the lets, and a chain that is fine as it stands
    s = '  exact (\n    let c0 := v;\n' + '    let c := v;\n' * 60 + '  f c0)\n'
    assert LC.flatten(s).startswith('  (\n  let c0 := v;\n    let c := v;')
    s = '  exact (\n  let c0 := v;\n' + '    let c := v;\n' * 60 + '  f c0)\n'
    assert LC.flatten(s).startswith('  (\n  let c0 := v;\n    let c := v;')


def test_text_after_the_chain_keeps_its_column():
    # q895, Square.Params.vol_gust: `_ (by (` after the chain opens a block whose next tactic is lined up some lines
    # below; `exact (` and the second `)` pushed the block's first tactic 8 columns right, and the next one fell out
    s = chain(60, body='f c1') + ' _ (by (\n' + ' ' * 16 + 'simp); exact h)'
    s = '  refine g (by ' + s[2:].replace(' c1)', ' c1))', 1)
    t = LC.flatten(s)
    assert t != s
    col = lambda x: [l for l in x.split('\n') if 'by (' in l][-1].rindex('by (')
    assert col(t) == col(s)
    # without a block there is nothing to keep
    assert LC.flatten(chain(60) + '; simp').endswith(' exact (c1)); simp')


def test_a_body_over_several_lines_keeps_its_columns():
    s = chain(60, body='f (by simp\n       rfl)')
    t = LC.flatten(s)
    assert t.endswith(' exact (\n f (by simp\n       rfl)))')


def test_a_projection_stays_on_its_parenthesis():
    # q895, Square.Params.credit_ok: `(le_div_iff₀ (by exact (let …))).mpr e.1, by (`; a line break before `.mpr` leaves
    # "Function expected"
    s = '  exact ⟨(g (by ' + chain(60)[2:] + ')).mpr e.1, by (\n' + ' ' * 20 + 'simp); rfl⟩'
    t = LC.flatten(s)
    assert ')).mpr e.1,' in t and t != s
    col = lambda x: next(l for l in x.split('\n') if 'by (' in l and 'exact ⟨' not in l).index('by (')
    assert col(t) == col(s)


def test_a_chain_under_refine_fun_becomes_tactic_lets():
    # Peel.pick_gates (q903): bundle OAIQ895SHA1286 timed out three times on the verifier
    s = 'theorem t : B := by\n  refine (\n fun (g : (let c := A; c)) ↦ ' + \
        chain(60, body='f c1\n  g', head='')[1:-1].replace(' let c0', 'let c0', 1) + ')\n     ?_\n  exact h\n'
    t = LC.flatten(s)
    assert 'fun (g : (let c := A; c)) ↦ by (\n let c0 := c0;\n' in t
    assert t.endswith('exact (\n f c1\n  g)))\n     ?_\n  exact h\n')
    assert LC.flatten(t) == t
    # applied to a term, or a short chain: left alone
    assert LC.flatten(s.replace('?_', 'h')) == s.replace('?_', 'h')
    assert LC.flatten(s, 100) == s


def concl(n, body='P c1', proof=' := by\n  sorry\n'):
    lets = '\n'.join(('    ' if i == 0 else '') + 'let c%d := v%d;' % (i, i) for i in range(n))
    return 'theorem _root_.ec_U1_4_q895\n    (x : A) (h : B x) :\n' + lets + '\n  ' + body + proof + '\nend X\n'


def test_a_long_let_conclusion_becomes_tactic_lets():
    # q901, ec_U45437_4: a 92-let conclusion timed out on the verifier four times; as tactic lets it published (same Expr)
    s = concl(60)
    t = LC.flatten_conclusions(s)
    assert '(h : B x) :\n    (by (\nlet c0 := v0;\nlet c1 := v1;\n' in t
    assert t.endswith('let c59 := v59;\nexact (P c1)) : Prop) := by\n  sorry\n\nend X\n')
    assert LC.flatten_conclusions(t) == t


def test_a_short_let_conclusion_stays():
    s = concl(5)
    assert LC.flatten_conclusions(s) == s
    assert LC.flatten_conclusions(s, 5) != s


def test_a_piece_copy_of_the_conclusion_is_flattened_and_its_proof_kept():
    s = concl(60, proof=' :=\n  by {\nlet d := 1;\nexact foo }\n').replace('_q895\n', '_q895_oai\n')
    t = LC.flatten_conclusions(s)
    assert 'exact (P c1)) : Prop) :=\n  by {\nlet d := 1;\nexact foo }\n' in t


def test_a_term_proof_or_a_plain_conclusion_stays():
    assert LC.flatten_conclusions(concl(60, proof=' := foo\n')) == concl(60, proof=' := foo\n')
    plain = 'theorem t (x : A) : P x := by\n  sorry\n'
    assert LC.flatten_conclusions(plain) == plain
