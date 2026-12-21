"""p2mlib.repolinks: prose that points readers at a repository they cannot open."""
from p2mlib.repolinks import repo_leaks

PUBLIC = {('dbenbenn', 'arm64-semantics-p2m'), ('openai', 'math')}
PRIVATE = {('dbenbenn', 'some-private-mission')}


def vis(owner, repo):
    if (owner, repo) in PUBLIC:
        return 'public'
    if (owner, repo) in PRIVATE:
        return 'private'
    return None


def where(texts):
    return [w for w, _ in repo_leaks(texts, visibility=vis)]


def test_unlinked_mission_repository_flagged():
    # oai-shaav Draft, 2026-12-21: dbenbenn found "the check is in `tools/` of the mission repository"
    t = [('ShaAV', 'Checked equal (the check is in `tools/` of the mission repository), and so on.')]
    assert where(t) == ['ShaAV']


def test_phrasings_of_our_repository_flagged():
    for s in ('See our repository.', 'Details are in the mission\'s repository.', 'as recorded in this repo',
              'kept in a private repository', 'the decision is in QUESTIONS.md',
              'see `readbacks/foo.md`', 'under ~/claude/oai-x-mission', 'in `proofs/Part1.lean`'):
        assert where([('x', s)]) == ['x'], s


def test_private_github_link_flagged_public_link_fine():
    priv = 'Code: [repo](https://github.com/dbenbenn/some-private-mission/blob/main/tools/check.py).'
    pub = 'Code: [compare_consts.py](https://github.com/dbenbenn/arm64-semantics-p2m/blob/675d/tools/c.py).'
    gone = 'Code: https://github.com/dbenbenn/no-such-repo'
    assert where([('a', priv)]) == ['a']
    assert where([('b', pub)]) == []
    assert where([('c', gone)]) == ['c']


def test_paragraph_with_public_link_may_name_its_paths():
    # chacha20-poly1305-boringssl-ct: "paths such as `driver/` and `checks/` ... are relative to" its public repo
    t = ('The harness is in the mission\'s public repository (paths such as `tools/` are relative to it): '
         '[github.com/dbenbenn/arm64-semantics-p2m](https://github.com/dbenbenn/arm64-semantics-p2m).')
    assert where([('d', t)]) == []
    # but a public link in another paragraph does not excuse this one
    t2 = 'See [it](https://github.com/dbenbenn/arm64-semantics-p2m).\n\nThe check is in the mission repository.'
    assert where([('e', t2)]) == ['e']


def test_ordinary_prose_not_flagged():
    for s in ("OpenAI's repository contains a Lean proof ([openai/math](https://github.com/openai/math)).",
              'The Lean repository of the paper is cited.', 'A repository of results.',
              'Mathlib’s `Mathlib/Tactic/` folder.'):
        assert where([('x', s)]) == [], s


def test_repository_named_without_url():
    ok = 'with three local patches to the exporter (`tools/rust-obj2lean` of dbenbenn/arm64-semantics-p2m)'
    bad = 'the build script `build.sh` of dbenbenn/some-private-mission'
    assert where([('a', ok)]) == []
    assert where([('b', bad)]) == ['b']
