"""p2mlib.portauxproofs: the port's own `X._proof_N`, which a merged bundle may not have, proved where they are used."""
from p2mlib import portauxproofs as A

OWN = 'namespace OAI.L\ndef two : Nat := 2\nend OAI.L\n'


def go(body):
    out, notes = A.apply({'OAI.A': ('A', OWN), 'OAI.B': ('B', body)})
    assert out['OAI.A'] == ('A', OWN)
    return out['OAI.B'][1], notes


def test_a_bare_argument_becomes_inferInstance():
    # q840: `Unknown constant ...maxDepth._proof_1` in a bundle where Lean reused an earlier identical proof. A term,
    # not `by infer_instance`: 85 open tactic holes in one term timed out at isDefEq (q844)
    assert go('def a := f (g OAI.L.two._proof_1) OAI.L.two._proof_2 x (OAI.L.two._proof_1)\n') == (
        'def a := f (g inferInstance) inferInstance x (inferInstance)\n', {'rewritten': 3, 'left': []})


def test_an_applied_one_or_a_whole_body_is_reported():
    for b in ('def a := fun i ↦ @OAI.L.two._proof_1 i j\n', 'def a := by have h := OAI.L.two._proof_1; exact h\n',
              'theorem a : p := OAI.L.two._proof_1\n', 'def a := f (@OAI.L.two._proof_1 i)\n',
              'def a := f (OAI.L.two._proof_1 i)\n'):
        assert go('\n' + b) == ('\n' + b, {'rewritten': 0, 'left': [('OAI.B', 2, 'OAI.L.two._proof_1')]}), b


def test_mathlibs_and_commented_ones_are_left_alone():
    b = 'def a := f Fin.addCases._proof_1 -- g OAI.L.two._proof_1\n/- g OAI.L.two._proof_1 -/\ndef c := OAI.L.two\n'
    assert go(b) == (b, {'rewritten': 0, 'left': []})


def test_a_declared_one_gets_an_ordinary_name():
    # family 386 (oai-demeta): `theorem X._proof_1` written out before X. The carve graph skips internal names, and a
    # reference is a real one, not to be proved in place
    a = ('namespace OAI.L\ntheorem _root_.OAI.L.two._proof_1 : 1 < 2 := by decide\ndef two : Nat := 2\n'
         'def b := f two._proof_1 (@L.two._proof_1) xtwo._proof_1\nend OAI.L\n')
    b = 'def a := f OAI.L.two._proof_1 (L.two._proof_12) OAI.L.two._proof_2 Fin.addCases._proof_1\n'
    out, notes = A.apply({'OAI.A': ('A', a), 'OAI.B': ('B', b)})
    assert out['OAI.A'][1] == a.replace('._proof_1', '.auxProof_1').replace('xtwo.auxProof_1', 'xtwo._proof_1')
    assert out['OAI.B'][1] == ('def a := f OAI.L.two.auxProof_1 (inferInstance) inferInstance '
                               'Fin.addCases._proof_1\n')
    assert notes == {'rewritten': 2, 'left': [], 'renamed': 1}


def test_a_declared_one_with_universe_parameters_is_renamed_too():
    a = 'theorem _root_.OAI.L.two._proof_1.{u}\n    (x : Type u) : 1 < 2 := by decide\n'
    b = 'def a := f (@L.two._proof_1.{0} x) (L.two._proof_1.foo)\n'
    out, notes = A.apply({'OAI.A': ('A', a), 'OAI.B': ('B', b)})
    assert out['OAI.A'][1] == a.replace('._proof_1', '.auxProof_1') and notes['renamed'] == 1
    assert out['OAI.B'][1] == 'def a := f (@L.two.auxProof_1.{0} x) (L.two._proof_1.foo)\n'


def test_a_shortened_name_is_the_ports_own_too():
    # q895: `Apex.ACT.box._proof_1` inside `namespace OAI.NumberTheory.EllipticRank` failed after hours of measuring
    src = {'M': ('M', 'namespace OAI.E\ndef ACT.box : Nat := 1\ntheorem t : P := f (g Real.instNatCast ACT.box._proof_1) '
                      '(h Fin.castLE._proof_1)\nend OAI.E\n')}
    out, rep = A.apply(src)
    assert 'g Real.instNatCast inferInstance)' in out['M'][1]
    assert 'h Fin.castLE._proof_1' in out['M'][1]
    assert rep['rewritten'] == 1
