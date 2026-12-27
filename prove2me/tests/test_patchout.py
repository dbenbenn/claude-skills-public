"""Patch rows added after gen, applied to the generated files (p2mlib.patchout; q900)."""
import json
import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from p2mlib import carve as C, patchout as P  # noqa: E402

row = lambda a, b: {'literal_old': a, 'literal_new': b}


@pytest.fixture
def out(tmp_path):
    for f, t in {'lib/Def_A.lean': 'def a := 1\n', 'lib/Def_F.lean': 'def f := old\n', 'lib/Thm_t.lean': 'theorem t : old := by sorry\n',
                 'solutions/Sol_t.lean': 'theorem solution : old := by simp [x]\n'}.items():
        p = tmp_path / f
        p.parent.mkdir(exist_ok=True)
        p.write_text(t)
    return tmp_path


def test_rows_reach_every_file_but_the_frozen_ones(out):
    hits, unused, frozen = P.apply_rows(str(out), [row('old', 'new'), row('nowhere', 'x'), row('def f', 'def g')], {'Def_F.lean'})
    assert sorted(os.path.basename(p) for p in hits) == ['Sol_t.lean', 'Thm_t.lean']
    assert unused == ['nowhere'] and frozen == ['def f']
    assert (out / 'lib/Def_F.lean').read_text() == 'def f := old\n'
    assert 'new' in (out / 'solutions/Sol_t.lean').read_text()


@pytest.mark.parametrize('r', [row('def a := 1', 'instance : Inhabited Nat := ⟨1⟩'), row('def a := 1', 'def a := sorry'),
                               row('def a := 1', '/-' + 'x' * (1 << 20) + '-/')])
def test_what_needs_the_generator_writes_nothing(out, r):
    with pytest.raises(P.NeedGen):
        P.apply_rows(str(out), [row('old', 'new'), r])
    assert 'old' in (out / 'solutions/Sol_t.lean').read_text()


def test_added_rows():
    a, b, c = row('a', '1'), row('b', '2'), row('c', '3')
    assert P.added_rows([a, b], [a, dict(c, why='x'), b]) == [dict(c, why='x')]
    for new in ([a], [b, a], [a, row('b', '9')]):
        with pytest.raises(P.NeedGen):
            P.added_rows([a, b], new)


def test_same_files_as_a_generation_with_all_rows(tmp_path):
    """The text steps after the patches in carve.generate and here agree."""
    src = open(C.__file__, encoding='utf-8').read()
    put = src[src.index('    def put(path, txt, published=None):'):src.index("    plan = dict(plan, absent_instances={})")]
    steps = [s for s in ('noncomputable_definitions(txt)', 'LC.flatten(txt)', 'LC.flatten_conclusions(txt)',
                         'wrap_long_lines(txt)', 'RP.apply_cuts(txt', 'strip(txt)\n', 'guard_problems(txt)') if s in put]
    assert put.index('g.library_hider(txt)') < put.index('for pt in patches')     # before the patches: in the files already
    assert len(steps) == 7 and put.count('            txt = ') == 8, 'carve.generate has another step: see p2mlib/patchout.py'
