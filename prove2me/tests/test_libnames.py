"""p2mlib/libnames.py: the library's constant names, listed once per Mathlib version."""
from pathlib import Path
from types import SimpleNamespace as NS

from p2mlib import libnames as L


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
