"""p2mlib/libnames.py: the library's constant names, listed once per Mathlib version."""
import importlib.util
import json
import os
from pathlib import Path
from types import SimpleNamespace as NS

from p2mlib import libnames as L

HERE = os.path.dirname(os.path.abspath(__file__))


def test_names_are_listed_once_and_kept(tmp_path, monkeypatch):
    monkeypatch.setattr(L, 'FOLDER', str(tmp_path / 'kept'))
    ws = tmp_path / 'ws'
    ws.mkdir()
    (ws / 'lean-toolchain').write_text('v1')
    runs = []

    def ok(cmd, **k):
        runs.append(cmd)
        (Path(cmd[-1]).parent / 'names.txt').write_text('Nat.succ\ntranslate\na b\n')
        return NS(returncode=0, stdout='', stderr='lean-cap: slot 1')
    assert L.library_names(str(ws), ok) == {'Nat.succ', 'translate'} == L.library_names(str(ws), ok) and len(runs) == 1
    (ws / 'lean-toolchain').write_text('v2')                 # another version: listed again; a failed run is not kept
    bad = lambda *a, **k: NS(returncode=1, stdout='', stderr='unknown module')
    assert L.library_names(str(ws), bad) is None and L.library_names(str(ws), ok) and len(runs) == 2


def test_only_names_that_can_clash_are_kept():
    assert L.shared_names({'translate', 'Set.image', 'Nat.succ'}, ['P.Space.translate', 'P.image']) == {'translate', 'Set.image'}
    assert L.shared_names(None, ['a']) == set()


def test_names_of_a_parents_modules_outside_our_closure_count_as_the_librarys(tmp_path):
    # q902 (BSD, 2026-12-27): ShaFiniteness.Vec, in a bundle of the parent carve but in no module of ours
    from types import SimpleNamespace as NS
    spec = importlib.util.spec_from_file_location('carve_script', os.path.join(os.path.dirname(HERE), 'scripts', 'carve.py'))
    cv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cv)
    (tmp_path / 'plan.json').write_text(json.dumps({'bundles': [{'name': 'B', 'nodes': ['S.Vec', 'S.shared', '_private.M.0.S.h']}]}))
    cfg = {'parents': [{'plan': str(tmp_path / 'plan.json'), 'state': 'x'}, {'plan': str(tmp_path / 'none.json')}]}
    assert cv.foreign_names(cfg, NS(pub={'S.shared': ['S.shared']})) == {'S.Vec', 'S.h'}
    assert cv.foreign_names({}, NS(pub={})) == set()
