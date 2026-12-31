import check_flag
END = ' (Audit prepared with Claude.)'
U = '00000000-0000-4000-8000-000000000001'


def p(t, **k):
    return check_flag.problems(t, online=False, **k)


def test_clean():
    assert p('Only `γ = 0` fails; `he` is code. The exercise is fine.' + END) == []


def test_pronoun():
    assert any('pronoun' in x for x in p('Thomason disproved it. His theorem is open.' + END))


def test_ending():
    assert p('Fine.') and p('Fine. (Prepared with Claude.)', comment=True) == []


def test_spelling_dash_links():
    r = p('The colour \u2014 see @[A.b] and ' + U + '.' + END)
    assert len(r) == 4


def test_online(monkeypatch):
    import p2m
    monkeypatch.setattr(p2m, 'call', lambda *a, **k: {'theorem_name': 'A.foo', 'status': 'Open'})
    link = '[%s](https://prove2.me/theorems/' + U + ')'
    assert check_flag.problems(link % 'foo' + ', which is Open.' + END) == []
    assert len(check_flag.problems(link % 'foo' + ', is Proved.' + END)) == 1
    assert len(check_flag.problems(link % 'bar' + ' is new.' + END)) == 1


def test_mission_link_by_id():
    base = 'See [the mission](https://prove2.me/missions/%s).' + END
    assert any('by title' in x for x in p(base % U))
    assert p(base % 'Treatment_Locality_in_A%2FB_Testing') == []
