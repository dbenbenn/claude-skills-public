"""live_milestones: adding milestones to a live mission and editing them, from .md files.

A standalone theorem published after launch joins a mission as a milestone (Chornyi, T finitely
presented, Garrido I and Chou at full strength, 2026-10-03); its prose lives in a file, never in a
Python string, and the insertion keeps the captain's reading order."""
import pytest

import live_milestones as L


def test_read_spec(tmp_path):
    f = tmp_path / 'm.md'
    f.write_text('---\ntitle: Theorem 2.6 — as printed\ntheorem: Garrido.foo_of_bar\n---\n\n'
                 'Garrido, p. 7: “If $G$ is amenable …”\n\n*Route.* Take $\\bar\\mu$.\n')
    s = L.read_spec(str(f))
    assert s == {'title': 'Theorem 2.6 — as printed', 'theorem': 'Garrido.foo_of_bar',
                 'description': 'Garrido, p. 7: “If $G$ is amenable …”\n\n*Route.* Take $\\bar\\mu$.'}


def test_read_spec_without_front_matter_is_refused(tmp_path):
    f = tmp_path / 'm.md'
    f.write_text('Just a body\n')
    with pytest.raises(ValueError):
        L.read_spec(str(f))


def test_read_spec_title_only_for_an_edit(tmp_path):
    f = tmp_path / 'm.md'
    f.write_text('---\ntitle: Theorem 2.6 (power-set form) — x\n---\n')
    assert L.read_spec(str(f)) == {'title': 'Theorem 2.6 (power-set form) — x', 'description': ''}


MS = [dict(id='a', sort_order=0), dict(id='b', sort_order=1), dict(id='c', sort_order=2),
      dict(id='d', sort_order=3)]


def test_plan_insert_after_a_middle_milestone():
    new, moves = L.plan_insert(MS, 'b', 2)
    assert new == [2, 3]
    assert moves == [('c', 2, 4), ('d', 3, 5)]


def test_plan_insert_after_the_last_needs_no_moves():
    assert L.plan_insert(MS, 'd', 1) == ([4], [])


def test_plan_insert_renumbers_ties_and_gaps_in_reading_order():
    # the platform orders by (sort_order, id); a tie with the anchor, or a gap, must not let a
    # later milestone land between the new ones
    ms = [dict(id='a', sort_order=0), dict(id='b', sort_order=5), dict(id='bb', sort_order=5),
          dict(id='c', sort_order=9)]
    new, moves = L.plan_insert(ms, 'b', 2)
    assert new == [6, 7]
    assert moves == [('bb', 5, 8)]                     # c (9) already follows; it stays


def test_plan_insert_unknown_anchor_is_refused():
    with pytest.raises(KeyError):
        L.plan_insert(MS, 'zz', 1)


def test_linked_theorem_ids():
    ms = [dict(id='a', theorem=dict(id='t1')), dict(id='b', theorem=None), dict(id='c', theorem_id='t3')]
    assert L.linked_theorem_ids(ms) == {'t1', 't3'}


def test_all_pages_reads_past_the_default_page():
    # GET /missions/:id/milestones pages at 20 by default: Garrido I has 24 milestones, and the
    # first dry run planned moves for the first 20 only (2026-10-04)
    data = [dict(id=str(i), sort_order=i) for i in range(24)]
    calls = []

    def fetch(offset, limit):
        calls.append(offset)
        return data[offset:offset + limit]
    assert L.all_pages(fetch, limit=10) == data and calls == [0, 10, 20]


def test_edit_body_relinks_when_the_file_names_another_theorem():
    # 2026-11-06: the Choi milestone moved from the indirect statement to the direct one; `edit` could
    # change only title and description, so a relink meant a hand-made PATCH
    m = {'id': 'm1', 'title': 'T', 'milestone_description': 'D', 'theorem': {'id': 'old'}}
    spec = {'title': 'T', 'description': 'D', 'theorem': 'Ns.new'}
    assert L.edit_body(spec, m, 'new') == {'theorem_id': 'new'}
    assert L.edit_body(spec, m, 'old') == {}
    assert L.edit_body(dict(spec, theorem=None), m, None) == {}
    assert L.edit_body(dict(spec, title='T2'), m, 'old') == {'title': 'T2'}


def test_plan_insert_at_the_start():
    # `--after -`: right after the goal, before every milestone (oai-shaav had none, 2026-12-21)
    assert L.plan_insert([], None, 1) == ([0], [])
    assert L.plan_insert(MS, None, 1) == ([0], [('a', 0, 1), ('b', 1, 2), ('c', 2, 3), ('d', 3, 4)])
