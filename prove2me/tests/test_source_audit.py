"""source_audit.py: what the auditor is given, the phase gates, rephase2, collect's verdict."""
import os
import types

import pytest

import source_audit as SRC
import stage_auditor as SA
from mini import make_mission

DESC = ('p. 2, Lemma 1: “One holds for every $n$:\n\n$$n = n,$$\n\nwhich is all we need.”\n\n'
        '*Route.* The proof says “a different quoted sentence” and that is not under audit.')


RENDERED = []


@pytest.fixture
def mdir(tmp_path, monkeypatch):
    m = make_mission(tmp_path / 'm')
    (m / 'paper.pdf').write_bytes(b'%PDF fake')
    s = (m / 'mission.py').read_text()
    s = s.replace("milestone_description='p. 2: “One holds.”'", 'milestone_description=%r' % DESC)
    (m / 'mission.py').write_text(s + "\nSOURCE_PDF = 'paper.pdf'\nCONTEXT_PAGES = '1'\n")
    root = str(tmp_path / 'auditors')
    monkeypatch.setattr(SRC, 'ROOT', root)          # imported by name from stage_auditor: two copies
    monkeypatch.setattr(SA, 'ROOT', root)
    RENDERED.clear()
    rendered = RENDERED

    def fake_run(args, check=False, **k):           # pdftoppm: record the page, write a stand-in image
        rendered.append(int(args[2]))
        open(args[-1] + '.png', 'w').write('img')
        return types.SimpleNamespace(returncode=0)
    monkeypatch.setattr(SRC.subprocess, 'run', fake_run)
    return m


def test_pages():
    assert SRC.pages('12-14, 4,7') == [4, 7, 12, 13, 14] and SRC.pages('3–4') == [3, 4]


def test_stage_gives_only_the_opening_quote_and_the_pages(mdir, capsys):
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    src = open(os.path.join(d, 'source.md')).read()
    # Monod Prop 9: a quote containing a displayed formula set off by blank lines is kept whole;
    # Monod M7: quotes in a *Route* paragraph are not the sentence under audit
    assert 'One holds for every $n$: $$n = n,$$ which is all we need.' in src
    assert 'different quoted sentence' not in src
    assert sorted(RENDERED) == [1, 2] and 'PHASE 1 only' in capsys.readouterr().out
    assert not os.path.exists(os.path.join(d, 'readback.md'))          # phase 1 never sees the Lean


def test_reveal_refuses_until_claims_are_complete(mdir):
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    open(os.path.join(d, 'claims.md'), 'w').write('- C1. One holds.\n')        # still being written
    with pytest.raises(SystemExit):
        SRC.reveal(str(mdir), 't1')
    open(os.path.join(d, 'claims.md'), 'a').write('END OF CLAIMS\n')
    SRC.reveal(str(mdir), 't1')
    assert os.path.exists(os.path.join(d, 'readback.md'))


def test_rephase2_keeps_claims_and_supersedes_coverage(mdir, capsys):
    r = mdir / 'readbacks'
    (r / 't1.claims.md').write_text('- C1. One holds.\nEND OF CLAIMS\n')
    (r / 't1.coverage.md').write_text('VERDICT: WEAKER: C1\n')
    SRC.rephase2(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    assert open(os.path.join(d, 'claims.md')).read().endswith('END OF CLAIMS\n')
    assert os.path.exists(os.path.join(d, 'readback.md'))
    assert not (r / 't1.coverage.md').exists() and (r / 'superseded' / 't1.coverage.md').exists()
    assert 'PHASE 1 is already done' in capsys.readouterr().out


def test_rephase2_serves_a_first_audit_from_its_staged_claims(mdir, capsys):
    # q517-q523, q816-q821: a headless run gives phase 2 to a fresh agent; rephase2 wanted collected claims
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    cp = os.path.join(d, 'claims.md')
    open(cp, 'w').write('- C1. One holds.\n')
    with pytest.raises(SystemExit):
        SRC.rephase2(str(mdir), 't1')                                          # phase 1 still writing
    open(cp, 'a').write('END OF CLAIMS\n')
    capsys.readouterr()
    SRC.rephase2(str(mdir), 't1')
    assert os.path.exists(os.path.join(d, 'readback.md')) and 'PHASE 1 is already done' in capsys.readouterr().out
    open(os.path.join(d, 'coverage.md'), 'w').write('VERDICT: faithful\n')
    with pytest.raises(SystemExit, match='collect'):
        SRC.rephase2(str(mdir), 't1')


@pytest.mark.parametrize('cov,ok', [('VERDICT: faithful\nDIRECTNESS: direct\n', True),
                                    ('VERDICT: WEAKER: C1\nDIRECTNESS: direct\n', False)])
def test_collect_verdict(mdir, cov, ok):
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    open(os.path.join(d, 'claims.md'), 'w').write('- C1. x\nEND OF CLAIMS\n')
    open(os.path.join(d, 'coverage.md'), 'w').write(cov)
    assert bool(SRC.collect(str(mdir), 't1')) is ok
    assert (mdir / 'readbacks' / 't1.coverage.md').read_text() == cov and not os.path.exists(d)



def test_collect_prints_a_strongest_reading_advisory(mdir, capsys):
    # q168 (Viterbo Remark 1.8): "not symplectomorphic" was COVERED by the weakest notion of map, the
    # strongest claim, which the paper's cited proof does not reach. Advisory only: the verdict stands.
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    open(os.path.join(d, 'claims.md'), 'w').write('- C1. x\nEND OF CLAIMS\n')
    open(os.path.join(d, 'coverage.md'), 'w').write(
        'VERDICT: faithful\nDIRECTNESS: direct\nSTRENGTH: strongest: C1 negated, read with maps of the open interiors\n')
    assert SRC.collect(str(mdir), 't1')
    out = capsys.readouterr().out
    assert 'STRENGTH strongest: C1' in out and "source's proof" in out


def test_collect_is_quiet_about_an_as_stated_reading(mdir, capsys):
    SRC.stage(str(mdir), 't1')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    open(os.path.join(d, 'claims.md'), 'w').write('- C1. x\nEND OF CLAIMS\n')
    open(os.path.join(d, 'coverage.md'), 'w').write('VERDICT: faithful\nDIRECTNESS: direct\nSTRENGTH: as stated\n')
    assert SRC.collect(str(mdir), 't1')
    assert 'STRENGTH' not in capsys.readouterr().out

def test_stage_warns_when_the_bundle_has_no_source_audit_yet(mdir, capsys):
    # CFW 2026-10-03: every statement was audited before the bundle; verify caught it only at the
    # gap review. The skill runs the bundle's audit first (statement audits skip bundle encodings).
    s = (mdir / 'mission.py').read_text()
    (mdir / 'mission.py').write_text(s.replace("result='Def 1')", "result='Def 1', source_pages='1')"))
    SRC.stage(str(mdir), 't1')
    assert 'Def_Mini has no source audit yet' in capsys.readouterr().out
    os.makedirs(mdir / 'readbacks', exist_ok=True)
    (mdir / 'readbacks' / 'Def_Mini.coverage.md').write_text('VERDICT: faithful\n')
    SRC.stage(str(mdir), 'goal')
    assert 'no source audit yet' not in capsys.readouterr().out


def test_bundle_phase2_gets_the_bundle_note(mdir):
    # CFW 2026-10-03: the note quoted Definition 1(2) without its subject ("the discrete measured
    # equivalence relation R"), hiding a presupposition; phase 2 now checks the note's quotes
    s = (mdir / 'mission.py').read_text()
    (mdir / 'mission.py').write_text(s.replace("result='Def 1')", "result='Def 1', source_pages='1')"))
    SRC.stage(str(mdir), 'Def_Mini')
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 'Def_Mini'))
    open(os.path.join(d, 'claims.md'), 'w').write('- D1. k.\nEND OF CLAIMS\n')
    os.makedirs(mdir / 'readbacks', exist_ok=True)
    (mdir / 'readbacks' / 'Def_Mini.readback.md').write_text('k is 1.\n')
    SRC.reveal(str(mdir), 'Def_Mini')
    assert 'Defines $k$.' in open(os.path.join(d, 'note.md')).read()
    assert os.path.exists(os.path.join(d, 'context.md'))


def test_stage_force_restages_unworked_but_never_discards_claims(mdir):
    # Erschler–Zheng 2026-10-04: context_pages were added to mission.py after 58 audits were
    # staged; stage refused the existing directories and had no --force, so they were torn down
    # by hand. --force re-stages a directory whose phase 1 has not produced claims.md.
    SRC.stage(str(mdir), 't1')
    with pytest.raises(SystemExit):
        SRC.stage(str(mdir), 't1')                       # still refuses without force
    RENDERED.clear()
    SRC.stage(str(mdir), 't1', force=True)
    assert sorted(RENDERED) == [1, 2]
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    open(os.path.join(d, 'claims.md'), 'w').write('C1\nEND OF CLAIMS\n')
    with pytest.raises(SystemExit, match='claims.md'):
        SRC.stage(str(mdir), 't1', force=True)           # a phase-1 result is never discarded
    assert os.path.exists(os.path.join(d, 'claims.md'))


def test_stage_external_renders_cited_and_citing_pages(mdir, monkeypatch):
    # strong convergence wave 2 (2026-11-05): for a cited result the auditor needs the cited paper's
    # pages (audit_pages, in that paper's numbering) AND the citing paper's page that quotes it; both
    # were added to five stagings by hand, and the Source line named the cited PDF with the citing page
    (mdir / 'cited.pdf').write_bytes(b'%PDF fake')
    s = (mdir / 'mission.py').read_text()
    (mdir / 'mission.py').write_text(
        s + "\nfor _T in THEOREMS:\n    if _T['name'] == 't1':\n"
            "        _T.update(source_pdf='cited.pdf', audit_pages='5-6', page='31')\n")
    calls = []

    def fake_run(args, check=False, **k):
        calls.append((os.path.basename(args[-2]), int(args[2]), os.path.basename(args[-1])))
        open(args[-1] + '.png', 'w').write('img')
        return types.SimpleNamespace(returncode=0)
    monkeypatch.setattr(SRC.subprocess, 'run', fake_run)
    SRC.stage(str(mdir), 't1')
    assert sorted(calls) == [('cited.pdf', 5, 'page-005'), ('cited.pdf', 6, 'page-006'),
                             ('paper.pdf', 31, 'citing-page-031')]
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    src = open(os.path.join(d, 'source.md')).read()
    assert 'citing paper' in src and 'paper.pdf, p. 31' in src and 'cited.pdf' in src
    assert 'citing-page-*.png' in src and 'pp. 5-6' in src


def test_stage_external_with_pages_keeps_the_citing_page_and_names_both_papers(mdir, monkeypatch):
    # 2026-11-06: `--pages` (which the strong-convergence RESUME told workers to pass for an External)
    # switched the cited-result staging off, so the citing page was missing again and the Source line
    # read "cited.pdf, p. <citing page>" (Choi and HP B.2 stagings were fixed by hand)
    (mdir / 'cited.pdf').write_bytes(b'%PDF fake')
    s = (mdir / 'mission.py').read_text()
    (mdir / 'mission.py').write_text(
        s + "\nfor _T in THEOREMS:\n    if _T['name'] == 't1':\n"
            "        _T.update(source_pdf='cited.pdf', audit_pages='5-6', page='31')\n")
    calls = []

    def fake_run(args, check=False, **k):
        calls.append((os.path.basename(args[-2]), int(args[2]), os.path.basename(args[-1])))
        open(args[-1] + '.png', 'w').write('img')
        return types.SimpleNamespace(returncode=0)
    monkeypatch.setattr(SRC.subprocess, 'run', fake_run)
    SRC.stage(str(mdir), 't1', page_spec='7')
    assert sorted(calls) == [('cited.pdf', 7, 'page-007'), ('paper.pdf', 31, 'citing-page-031')]
    d = os.path.join(SRC.ROOT, SRC.slug(str(mdir), 't1'))
    src = open(os.path.join(d, 'source.md')).read()
    assert 'cited.pdf, p. 31' not in src
    assert 'paper.pdf, p. 31' in src and 'citing-page-*.png' in src and 'pp. 7' in src
