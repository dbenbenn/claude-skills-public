"""Prose that points the reader at a repository they cannot open.

Every mission of ours has a private GitHub repository (`dbenbenn/<mission>`), and drafting agents keep
writing it into public text: "the check is in `tools/` of the mission repository" (oai-shaav Draft,
2026-12-21, two notes; dbenbenn: "we keep hitting this issue"). A reader of prove2.me cannot open it, so
such a sentence is a dangling reference; anything it supports belongs in the text, in a published
statement, or in a public repository linked by URL.

`repo_leaks(texts)` takes `[(where, text)]` and returns `[(where, why)]` for
- a GitHub link (`github.com/OWNER/REPO…`) to a repository that is private or does not exist, asked of
  `gh api repos/OWNER/REPO` (the CLI's own login sees our private repos as private, not as missing);
- a mention of our repository ("the mission repository", "our repo", "this repository", "a private
  repository", …) or a repo-internal path (`QUESTIONS.md`, `readbacks/`, `proofs/`, `tools/`, `~/claude`, …)
  in a paragraph that links no public repository. A paragraph that does link one may name paths in it
  (chacha20-poly1305-boringssl-ct: "paths such as `driver/` … are relative to it").
"""
import json
import re
import subprocess

GITHUB = re.compile(r'github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)'
                    # a repository named in plain text, "`tools/rust-obj2lean` of dbenbenn/arm64-semantics-p2m"
                    # (AES-GCM all-CPU), is checked like a link
                    r'|(?<![\w/.-])(dbenbenn|openai)/([A-Za-z0-9_.-]*[A-Za-z0-9_-])')

MENTION = re.compile(
    r"\b(?:the\s+|a\s+|our\s+|this\s+|its\s+)?mission(?:'s|’s)?\s+(?:git\s+|GitHub\s+)?repo(?:sitory)?\b"
    r"|\b(?:our|this)\s+(?:own\s+)?(?:git\s+|GitHub\s+)?repo(?:sitory)?\b"
    r"|\bprivate\s+(?:git\s+|GitHub\s+)?repo(?:sitory)?\b"
    r"|\bthe\s+repo\b"
    r"|\bin\s+the\s+repo(?:sitory)?\b", re.I)

PATHS = re.compile(
    r"\b(?:QUESTIONS|RESUME|DECISIONS|ITEMS|NOTES|PLAN|HOLD|FALSE)\.md\b"
    r"|(?<![\w/])(?:readbacks|audits|explanations|proofs|tools|scratch|statements|prose|comparisons|solutions)/"
    r"|~/claude\b|/home/\w+|\bp2m-standalone\b|\bproposal(?:_state)?\.json\b|\bmission\.py\b")


def gh_visibility(owner, repo, _cache={}):
    """'public', 'private', or None (not found / not visible to our GitHub login)."""
    key = (owner.lower(), repo.lower())
    if key not in _cache:
        try:
            r = subprocess.run(['gh', 'api', 'repos/%s/%s' % (owner, repo)], capture_output=True, text=True,
                               timeout=30)
            d = json.loads(r.stdout) if r.returncode == 0 else {}
            _cache[key] = ('private' if d.get('private') else 'public') if d.get('full_name') else None
        except (OSError, ValueError, subprocess.TimeoutExpired):
            _cache[key] = None
    return _cache[key]


def _repo(owner, repo):
    repo = re.sub(r'\.git$', '', repo.rstrip('.'))
    return owner, repo


def repo_leaks(texts, visibility=gh_visibility):
    out = []
    for where, text in texts:
        if not text:
            continue
        for para in re.split(r'\n\s*\n', text):
            public = False
            for m in GITHUB.finditer(para):
                owner, repo = _repo(m.group(1) or m.group(3), m.group(2) or m.group(4))
                v = visibility(owner, repo)
                if v == 'public':
                    public = True
                elif v == 'private':
                    out.append((where, 'links the private repository %s/%s (readers cannot open it)' % (owner, repo)))
                else:
                    out.append((where, 'links %s/%s, which GitHub does not show' % (owner, repo)))
            if public:
                continue
            hits = sorted(list(MENTION.finditer(para)) + list(PATHS.finditer(para)), key=lambda m: m.start())
            if hits:                            # one finding per paragraph, quoting the first hit
                m = hits[0]
                s = max(0, m.start() - 40)
                ctx = ' '.join(para[s:m.end() + 40].split())
                out.append((where, 'refers to a repository readers cannot open (%s): “%s” (say it in the text, '
                            'publish it, or link a public repository)'
                            % (', '.join(sorted({h.group(0) for h in hits})), ctx)))
    return out
