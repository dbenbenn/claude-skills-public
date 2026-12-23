"""p2mlib.portprivacy: what Lean's module system hid or let through, written out for a plain-file port."""
import pytest

from p2mlib import oaiport as O
from p2mlib import portprivacy as V


def srcs(**kw):
    return {'OAI.N.' + k: (k, t) for k, t in kw.items()}


def text(out, k):
    return out['OAI.N.' + k][1]


INTERNAL = """module

public import OAI.N.B

noncomputable section

namespace OAI.L

/-- def eval in prose -/
abbrev Base.eval : Nat := 1

@[simp] lemma helper : True := trivial

public theorem main : Base.eval = 1 := rfl

end OAI.L
"""


def test_visibility_and_full_names():
    t = INTERNAL + "\npublic section\nnamespace OAI.M\nprivate def a := 1\ndef b := 1\nend OAI.M\nend\ndef _root_.c := 1\n"
    got = [(d.full, d.visibility) for d in V.declarations(t)]
    assert got == [('OAI.L.Base.eval', 'module'), ('OAI.L.helper', 'module'), ('OAI.L.main', 'public'),
                   ('OAI.M.a', 'private'), ('OAI.M.b', 'public'), ('c', 'module')]
    assert [d.visibility for d in V.declarations(t.replace('module\n', '', 1))][:3] == ['public'] * 3    # a plain file


def test_a_module_internal_name_another_module_declares_becomes_private():
    # q857: MumfordTate/L/WholeProof's internal `Base.eval` and F/Line's public one, both public in the port:
    # "environment already contains", in pass 13 of a 6,300-module build
    s = srcs(A=INTERNAL, B='module\n\n@[expose] public section\nnamespace OAI.L.Base\ndef eval := 2\nend OAI.L.Base\n')
    out, rep = V.apply(s)
    assert text(out, 'A') == INTERNAL.replace('\nabbrev Base.eval', '\nprivate abbrev Base.eval')      # helper has no namesake
    assert text(out, 'B') == s['OAI.N.B'][1]
    assert rep['hidden'] == [('OAI.N.A', 'OAI.L.Base.eval')] and rep['clashes'] == {}


def test_two_public_namesakes_are_reported_not_changed():
    s = srcs(A='module\npublic section\ndef x := 1\n', B='module\npublic section\ndef x := 2\n')
    out, rep = V.apply(s)
    assert out == s and rep['clashes'] == {'x': ['OAI.N.A', 'OAI.N.B']}


def test_import_all_exposes_the_private_names_the_importer_writes():
    # q845: `ABC.Decoder.pow_small`, and a private name in `open … hiding`; a name only a comment has stays private
    dec = ('module\npublic section\nnamespace D\n@[simp] private noncomputable def pow := 1\nprivate lemma hid : True := trivial\n'
           'private lemma prose : True := trivial\nend D\n')
    use = 'module\nimport all OAI.N.D\n-- prose\nopen D hiding hid\ntheorem t := D.pow\n'
    out, rep = V.apply(srcs(D=dec, U=use))
    assert text(out, 'D') == dec.replace('private noncomputable', 'noncomputable').replace('private lemma hid', 'lemma hid')
    assert rep['exposed'] == [('OAI.N.D', 'D.hid'), ('OAI.N.D', 'D.pow')]
    out, rep = V.apply(srcs(D=dec, U=use.replace('import all', 'import')))
    assert text(out, 'D') == dec and rep['exposed'] == []


def test_a_private_name_two_modules_share_is_not_exposed():
    # q845: two private `Cost.aspect`, each reached by `import all`; made public they clash
    d = 'module\npublic section\nprivate lemma aspect : True := trivial\n'
    s = srcs(D=d, E=d, U='module\nimport all OAI.N.D\ntheorem t := aspect\n', W='module\nimport all OAI.N.E\ntheorem u := aspect\n')
    out, rep = V.apply(s)
    assert out == s and rep['unsettled'] == {'aspect': ['OAI.N.D', 'OAI.N.E']}


def test_an_anonymous_local_instance_of_a_module_file_becomes_private():
    # q840: two modules' `local instance (priority := 2000) : SMul ℚ ℂ_[p]` got one automatic name
    t = 'module\npublic section\nlocal instance (priority := 2000) : SMul A B := x\nlocal instance named : C := y\n'
    out, _ = V.apply(srcs(A=t))
    assert text(out, 'A') == t.replace('local instance (p', 'private local instance (p')
    plain = t.replace('module\npublic section\n', '')
    assert text(V.apply(srcs(A=plain))[0], 'A') == plain


def test_automatic_instance_names_follow_the_ports_root():
    out, _ = V.apply(srcs(A='theorem t := @f instSeminormedCommRingMvPolynomial_oAI x_oAI\n'))
    assert text(out, 'A') == 'theorem t := @f instSeminormedCommRingMvPolynomial_solutions x_oAI\n'


def test_the_port_applies_it_only_when_asked():
    s = srcs(A=INTERNAL.replace('public import OAI.N.B\n', ''), B='module\npublic section\ndef OAI.L.Base.eval := 2\n')
    assert 'private' not in O.module_texts(s, 'Solutions.X')['A.lean']           # an existing port keeps its text
    notes = {}
    on = O.module_texts(s, 'Solutions.X', privacy='on', notes=notes)['A.lean']
    assert 'private abbrev Base.eval' in on and '\ntheorem main' in on and notes['hidden']
    with pytest.raises(O.PortError):
        O.module_texts(s, 'Solutions.X', privacy='yes')
