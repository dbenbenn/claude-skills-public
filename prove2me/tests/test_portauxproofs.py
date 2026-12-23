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
