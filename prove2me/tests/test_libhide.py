"""p2mlib/libhide.py: a listed library instance is hidden in the sections whose module never imported it."""
from p2mlib import libhide as H


def _hide(tmp_path):
    for m, t in {'Mathlib/A': 'module\npublic import Mathlib.B\n', 'Mathlib/B': '', 'Mathlib/C': 'import Mathlib.A\n'}.items():
        p = tmp_path / (m + '.lean')
        p.parent.mkdir(exist_ok=True)
        p.write_text(t)
    mods = {'P.sees': ['Mathlib.C'], 'P.blind': ['Mathlib.B']}
    return H.hider({'Lib.loop': 'Mathlib.A'}, H.Library([str(tmp_path)]), mods.get,
                   lambda x: {'Definitions.Def_far': ['Mathlib.C'], 'Definitions.Def_near': ['Mathlib.B']}.get(x, []))


BODY = 'section\n-- module P.sees\nx\nend\nsection\n-- module P.blind\ny\nend\n'


def test_the_instance_is_hidden_only_where_the_module_did_not_see_it(tmp_path):
    hide = _hide(tmp_path)
    for imp in ('import Mathlib.C\n', 'import Definitions.Def_far\n'):
        assert hide(imp + BODY) == imp + BODY.replace('P.blind\n', 'P.blind\nattribute [-instance] _root_.Lib.loop\n')


def test_a_file_that_does_not_import_it_is_left_alone(tmp_path):
    # naming an instance the file does not have is an error
    hide = _hide(tmp_path)
    assert hide('import Mathlib.B\nimport Definitions.Def_near\n' + BODY) == 'import Mathlib.B\nimport Definitions.Def_near\n' + BODY


def test_an_import_line_quoted_in_a_comment_closes_no_endless_loop(tmp_path):
    (tmp_path / 'X.lean').write_text('import Y\nimport Z\n')
    (tmp_path / 'Y.lean').write_text('/- example:\nimport X\n-/\n')
    (tmp_path / 'Z.lean').write_text('')
    lib = H.Library([str(tmp_path)])
    assert not lib.reaches(['X'], 'W') and lib.reaches(['X'], 'Z')


def test_a_module_hands_on_only_its_public_imports(tmp_path):
    (tmp_path / 'X.lean').write_text('/- Copyright -/\nmodule\n\npublic import Y\nimport Z\npublic meta import W\n')
    lib = H.Library([str(tmp_path)])
    assert lib.reaches(['X'], 'Y') and not lib.reaches(['X'], 'Z') and not lib.reaches(['X'], 'W')
