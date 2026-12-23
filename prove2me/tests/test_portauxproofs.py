"""p2mlib.portauxproofs: the port's own `X._proof_N`, which a merged bundle may not have, proved where they are used."""
from p2mlib import portauxproofs as A

OWN = 'namespace OAI.L\ndef two : Nat := 2\nend OAI.L\n'


def go(body):
    out, notes = A.apply({'OAI.A': ('A', OWN), 'OAI.B': ('B', body)})
    assert out['OAI.A'] == ('A', OWN)
    return out['OAI.B'][1], notes


def by(x):
    return '(by first | infer_instance | omega | exact %s)' % x


def test_an_argument_is_proved_in_place():
    # q840: `Unknown constant ...maxDepth._proof_1` in a bundle where Lean reused an earlier identical proof
    t, n = go('def a := f (g OAI.L.two._proof_1) OAI.L.two._proof_2 x\n')
    assert t == 'def a := f (g %s) %s x\n' % (by('OAI.L.two._proof_1'), by('OAI.L.two._proof_2'))
    assert n == {'rewritten': 2, 'left': []}


def test_a_bracketed_application_goes_whole():
    t, n = go('def a := f (@OAI.L.two._proof_1 (h i) j) (OAI.L.two._proof_1)\n')
    assert t == 'def a := f %s %s\n' % (by('@OAI.L.two._proof_1 (h i) j'), by('OAI.L.two._proof_1'))
    # a reference inside the arguments is covered by the outer one
    t, n = go('def a := f (@OAI.L.two._proof_1 (OAI.L.two._proof_2) j)\n')
    assert t == 'def a := f %s\n' % by('@OAI.L.two._proof_1 (OAI.L.two._proof_2) j') and n['rewritten'] == 1


def test_what_is_not_plainly_an_argument_is_reported():
    for b in ('def a := fun i ↦ @OAI.L.two._proof_1 i j\n', 'def a := by have h := OAI.L.two._proof_1; exact h\n',
              'theorem a : p := OAI.L.two._proof_1\n', 'def a := f @OAI.L.two._proof_1 x\n'):
        t, n = go('\n' + b)
        assert t == '\n' + b and n == {'rewritten': 0, 'left': [('OAI.B', 2, 'OAI.L.two._proof_1')]}, b


def test_mathlibs_and_commented_ones_are_left_alone():
    b = 'def a := f Fin.addCases._proof_1 -- g OAI.L.two._proof_1\n/- g OAI.L.two._proof_1 -/\ndef c := OAI.L.two\n'
    assert go(b) == (b, {'rewritten': 0, 'left': []})
