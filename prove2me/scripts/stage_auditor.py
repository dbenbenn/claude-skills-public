#!/usr/bin/env python3
"""Stage a sealed working directory for one blind auditor, and tear it down after.

Why: a blind read-back is only blind if the auditor cannot casually reach the things it must
not see — the doctrine file, the mission repo, a sibling auditor's scratch. Containers or a
mount namespace would enforce that, but neither is available here (no docker group, uid_map
writes refused), and a Claude Code subagent's own file tools would run outside a container
anyway. So this enforces what it can, structurally rather than by instruction:

  * the auditor is pointed at ONE staged directory containing only the brief, its task files
    and an empty scratch/ -- it never visits the mission repo or the captain's private notes, so the
    brief's captain-only rationale is unreachable in practice rather than merely forbidden;
  * every path in the prompt is relative to that directory, which is also what stops absolute
    paths leaking into the published citations;
  * scratch/ is per-auditor, so concurrent auditors cannot collide;
  * every staged Lean file is stripped of comments (see strip()). One leak remains by design:
    ./probe elaborates against the workspace's compiled modules, which keep their docstrings, so
    an auditor that goes looking (meta code calling findDocString?) could read them. Probes are
    for #check/#reduce/rfl, and the brief does not invite that;
  * teardown is the captain's job, not the auditor's. Auditors are demonstrably unreliable
    about cleanup: thirteen probe files were once left in the shared workspace by auditors
    that reported having tidied up.

Usage:
  stage_auditor.py stage <slug> <artifact.lean> [imported-def.lean ...] [--force]
                                                                    -> prints the prompt
                                                                       (refuses an existing slug
                                                                        without --force)
  stage_auditor.py collect <slug> <dest-dir>                        -> moves testimony out, named
                                                                       by SLUG; for a mission item use
                                                                       collect-all MISSION_DIR NAME, which
                                                                       names by key as source_audit expects
  stage_auditor.py stage-all MISSION_DIR [NAME ...] [--force]         -> one auditor per item of
                                                                       mission.py (draft.py's), each
                                                                       prompt saved to _prompts/
  stage_auditor.py collect-all MISSION_DIR [NAME ...] [--teardown]    -> every staged item into
                                                                       MISSION_DIR/readbacks/; exit 1
                                                                       on any MISSING or FAIL
  stage_auditor.py teardown <slug> [--force]                        -> removes the staging dir
                                                                       (refuses while readback.md or
                                                                        audit.md is missing)
  stage_auditor.py carve-view CONFIG.json NAME [OUT.lean]           -> a carved statement's definitions
                                                                       only (p2mlib.carve.signature_view),
                                                                       to stage beside it in place of
                                                                       the carve's bundles

A carved statement (carve.py) imports bundles that hold its definitions together with every theorem they
rest on: megabytes of proofs no reader can take as context (Artin KP, 2026-11-16: ten bundles, 1.95 MB,
for definitions of 1-79 KB per statement). `carve-view` writes the definitions of the statement's
signature closure alone, read from the carve graph's `sig`/`deps` (NAME is the graph node or its
published name; OUT defaults to DIR/readback_views/<slug>.defs.lean beside the config), and lists the
theorems those definitions use, which the view leaves out. Stage it as the imported file:
  stage_auditor.py stage <slug> out/lib/Thm_<slug>.lean readback_views/<slug>.defs.lean
"""
import os, shutil, sys, subprocess
import re


sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # p2mlib
from p2mlib.leantext import strip  # noqa: E402  -- the one comment stripper (moved from here)


def write_stripped(dst, src):
    """Copy a Lean file into the staging directory with its comments removed."""
    open(dst, 'w', encoding='utf-8').write(strip(open(src, encoding='utf-8').read()))


def stripped_sha(path):
    """sha256 of a Lean file as an auditor sees it (comments removed): what a read-back is of."""
    import hashlib
    return hashlib.sha256(strip(open(path, encoding='utf-8').read()).encode()).hexdigest()


def bundle_names(text):
    """(declared, members) of a definition bundle's stripped Lean: the short names of its declarations,
    each of which its read-back must name (dbenbenn, 2027-01-02: the reader could not find `memchrSpec`),
    and the structure fields and constructors, which it may name."""
    decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|partial|unsafe)\s+)*"
                      r"(def|abbrev|structure|class|inductive|theorem|lemma|opaque)\s+([^\s:({\[⦃]+)")
    declared, members, inside = [], set(), False
    for line in text.split('\n'):
        m = decl.match(line)
        if m:
            declared.append(m.group(2).split('.')[-1])
            inside = m.group(1) in ('structure', 'class', 'inductive')
        elif line[:1].strip():
            inside = False
        if inside:
            f = re.match(r'\s+([^\s:({\[|]+(?:\s+[^\s:({\[|]+)*)\s*[:({\[]', line)
            members.update(f.group(1).split() if f and not m else ())
            members.update(re.findall(r'\|\s*([^\s:({\[|]+)', line))
    return declared, {m for m in members if re.fullmatch(r"[A-Za-z_][\w'!?]*", m)}


def conventions_section(audit_text):
    """The '## Conventions settled' section of an audit.md (heading included), or None."""
    m = re.search(r'^## Conventions settled\s*$.*?(?=^## |\Z)', audit_text, re.M | re.S)
    return m.group(0).rstrip('\n') + '\n' if m else None


HERE = os.path.dirname(os.path.abspath(__file__))
BRIEF = os.path.join(HERE, 'readback-brief.md')
ROOT = os.environ.get('AUDITOR_STAGE_ROOT') or os.path.join(
    os.environ.get('CLAUDE_JOB_DIR', '/tmp'), 'auditors')
def _workspace():
    from p2mlib.workspace import workspace
    return workspace()


WS = _workspace()
# The box-wide Lean cap (3 processes, 28 GiB): its `lake`/`lean` wrappers queue for a slot. A
# session's shell may predate it and resolve `lake` to elan's, so the probe names it itself.
LEAN_CAP = os.path.expanduser('~/claude/claude-private/tools/lean-cap')
LIBS = os.path.join(WS, '.lake', 'packages')

def _toolchain():
    try: tc = open(os.path.join(WS, 'lean-toolchain')).read().strip().replace('/', '--').replace(':', '---')
    except OSError: return ''
    p = os.path.expanduser('~/.elan/toolchains/' + tc)
    return p if os.path.isdir(p) else ''
TOOLCHAIN = _toolchain()

def _rev():
    import json
    try:
        m = json.load(open(os.path.join(WS, 'lake-manifest.json')))
        for pk in m.get('packages', []):
            if pk.get('name', '').lower() == 'mathlib': return 'mathlib ' + pk.get('rev', '?')
    except Exception: pass
    return 'unknown'
REV = _rev()

def fresh_oleans(files):
    """Build the project library modules this auditor will read, before sealing anything.

    The auditor reads the .lean text we stage, but `./probe` elaborates against the workspace's
    *compiled* libraries. Those two can disagree: edit a definition, stage the new text, and the
    probe still sees the old .olean. Nothing in the staged directory reveals it, so the auditor
    reasons about one artifact and tests another, and its testimony can be confidently wrong.
    That happened on the Garrido re-audit; an auditor noticed the mismatch itself, which is luck
    rather than a check.

    `lake build` is the authority on what is out of date -- it tracks content, not timestamps,
    so this is a no-op when everything is current and a rebuild exactly when one is needed. An
    earlier version of this gate compared mtimes instead and refused to stage after `touch`ing a
    file whose content had not changed, because lake correctly declined to rebuild it.
    """
    mods = set()
    for f in files:
        rel = os.path.relpath(os.path.abspath(f), WS)
        if not rel.startswith('..') and rel.endswith('.lean'):
            mods.add(rel[:-5].replace(os.sep, '.'))
        try:
            text = open(f, encoding='utf-8').read()
        except OSError:
            continue
        for m in re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+((?:Definitions|Theorems)\.\S+)', text, re.M):
            if os.path.exists(os.path.join(WS, m.replace('.', os.sep) + '.lean')):
                mods.add(m)
    if not mods:
        return
    r = subprocess.run(['lake', 'build'] + sorted(mods), cwd=WS,
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write((r.stdout + r.stderr)[-1200:] + '\n')
        raise SystemExit('REFUSING TO STAGE: %s does not build' % ', '.join(sorted(mods)))
    built = [l for l in (r.stdout + r.stderr).split('\n') if 'Built' in l]
    print('library checked (%d module%s)%s'
          % (len(mods), '' if len(mods) == 1 else 's',
             '; rebuilt %d' % len(built) if built else '; already current'))


def stage(slug, statement, extras, force=False, settled=None):
    d = os.path.join(ROOT, slug)
    # Re-staging over a live directory is the teardown hazard by another door: an auditor still
    # working there loses its files mid-flight. Tear down first (which has the guard), or --force.
    if os.path.exists(d) and not force:
        sys.exit(f"REFUSING to stage {slug}: {d} exists -- tear it down first, or pass --force")
    bases = [os.path.basename(f) for f in [statement] + list(extras)]
    if len(set(bases)) != len(bases):
        sys.exit(f"REFUSING to stage {slug}: two staged files share a basename: {bases}")
    fresh_oleans([statement] + list(extras))
    if os.path.exists(d): teardown(slug, force=True)
    os.makedirs(os.path.join(d, 'scratch'))
    shutil.copy(BRIEF, os.path.join(d, 'readback-brief.md'))
    names = []
    for f in [statement] + list(extras):
        b = os.path.basename(f)
        # stripped, not copied: until 2026-09-24 this was a plain copy and strip() sat unused,
        # so every bundle auditor read the docstrings it was meant to reconstruct blind
        write_stripped(os.path.join(d, b), f)
        names.append(b)
    if names[0].startswith('Def_'):
        import json
        declared, members = bundle_names(open(os.path.join(d, names[0]), encoding='utf-8').read())
        with open(os.path.join(d, 'BUNDLE_NAMES.json'), 'w', encoding='utf-8') as f:
            json.dump([declared, sorted(members)], f, ensure_ascii=False)
    # what this read-back is of, so a later statement read-back can trust its settled conventions
    # only while the bundle is unchanged (collect-all keeps it as readbacks/<key>.artifact.sha256)
    with open(os.path.join(d, 'ARTIFACT.sha256'), 'w') as f:
        f.write(stripped_sha(statement) + '\n')
    # Viterbo 2026-10-30: 19 statement auditors each re-derived the same conventions (ENNReal
    # division, junk values, empty infima) that the bundle's blind read-back had already settled
    # from source; settled = [(bundle file, its '## Conventions settled' section)]
    if settled:
        with open(os.path.join(d, 'settled-conventions.md'), 'w', encoding='utf-8') as f:
            f.write('# Conventions already settled for the imported definitions\n\n'
                    'Settled from library source by an earlier blind read-back of each file below.\n')
            for b, sec in settled:
                f.write('\n# From the read-back of %s\n\n%s' % (b, sec.replace('## Conventions settled', '', 1).lstrip('\n')))
    # Expose each library at its CANONICAL root, so the auditor's natural relative path is
    # already the citation form everyone else can resolve (`Mathlib/Algebra/...:76`). The layout
    # does the work that an instruction in the brief used to ask for, which is why the brief no
    # longer has to forbid absolute paths or explain how to strip a prefix.
    roots = 0
    for pkg in sorted(os.listdir(LIBS)):
        pdir = os.path.join(LIBS, pkg)
        if not os.path.isdir(pdir): continue
        for sub in sorted(os.listdir(pdir)):
            # a Lean library root is a capitalised directory matching the package name
            if (os.path.isdir(os.path.join(pdir, sub)) and sub[:1].isupper()
                    and sub.lower() == pkg.lower()):
                os.symlink(os.path.join(pdir, sub), os.path.join(d, sub)); roots += 1
    core = os.path.join(TOOLCHAIN, 'src', 'lean', 'Init')
    if os.path.isdir(core):
        os.symlink(core, os.path.join(d, 'Init')); roots += 1
    # the revision, so "say which revision you read" is answerable from inside the seal
    with open(os.path.join(d, 'REVISION'), 'w') as f:
        f.write(REV + '\n')
    # A wrapper so the auditor can ELABORATE probes without knowing where the lake project is.
    # Sealing it off otherwise costs the rfl/#synth probes, which are where the best testimony
    # comes from -- an auditor that can only grep takes an instance declaration on trust.
    probe = os.path.join(d, 'probe')
    with open(probe, 'w') as f:
        f.write('#!/bin/sh\n'
                '# usage: ./probe scratch/p.lean   -- elaborates the file, prints Lean output\n'
                'set -e\n'
                'export PATH="%s:$PATH"\n'
                'test -n "$1" || { echo "usage: ./probe <file.lean>" >&2; exit 2; }\n'
                'exec sh -c \'cd "%s" && exec lake env lean "$1"\' _ "$(cd "$(dirname "$0")" '
                '&& pwd)/$1"\n' % (LEAN_CAP, WS))
    os.chmod(probe, 0o755)
    print(f"STAGED {d}  ({roots} library roots, {REV})\n")
    # Name the artifact and its imports separately. Listed together as "task files", an
    # auditor given a definition bundle plus the bundle it imports rendered both -- seven
    # definitions in a read-back that gets published beside six (Chou mission, 2026-09-18).
    imports = ('' if len(names) == 1 else
               '\nImported definitions, already published, given so you can expand what the artifact uses: '
               + ', '.join(names[1:]) + '. Do not render their declarations on their own; expand them '
               'inline where the artifact uses them.')
    if settled:
        imports += ('\nsettled-conventions.md lists conventions of those definitions that an earlier blind '
                    'read-back already settled from source; the brief says how to use it.')
    print(f"""Work only inside {d}. Everything below is relative to it.

Read readback-brief.md and follow it exactly. Library source is here at its normal root, so
Mathlib/... and Init/... resolve directly; REVISION names the revision you are reading.
To elaborate a probe, write it to scratch/ and run  ./probe scratch/yourfile.lean
Leave probe files where they are -- you do not need to clean up.

Artifact: {names[0]} -- render every declaration in this file.{imports}

Write two files in this directory: readback.md (the publishable testimony) and audit.md
(your working notes). The brief says what belongs in each; do not merge them.

Do not read or write anything outside this directory. Reply with at most five lines:
conventions you settled and whether source settled them; anything unsettled; whether the
declaration's name is an accurate label; which imported definition files, if any, the
artifact does not use. Write the same five lines to reply.md before you reply.""")

def collect(slug, dest):
    """Pull both artifacts out, and check the publishable one against the platform's spec.

    readback.md goes in the `readback` field of a draft item; audit.md never does. The checks
    below are the ones a moderator would apply to it: mission_auditor.md asks for plain
    mathematical English in Markdown+KaTeX with no judgment, so Lean identifiers and a verdict
    on the naming are signs the two artifacts have been merged again."""
    import re
    d = os.path.join(ROOT, slug)
    os.makedirs(dest, exist_ok=True)
    out, failed = {}, False
    # the five-line reply used to live only in the captain's session transcript; keep it beside
    # the testimony (optional: auditors staged before 2026-09-24 did not write it)
    rp = os.path.join(d, 'reply.md')
    if os.path.exists(rp):
        shutil.copy(rp, os.path.join(dest, slug + '.reply.md'))
        print(f"COLLECTED {os.path.join(dest, slug + '.reply.md')}")
    for name, tgt in (('readback.md', slug + '.readback.md'), ('audit.md', slug + '.audit.md')):
        src = os.path.join(d, name)
        if not os.path.exists(src):
            print(f"MISSING {name}"); failed = True; continue
        shutil.copy(src, os.path.join(dest, tgt)); out[name] = os.path.join(dest, tgt)
        print(f"COLLECTED {os.path.join(dest, tgt)}")
    au = out.get('audit.md')
    if au:
        # An unused `import Definitions.*` is a dependency the statement would carry forever
        # once its preamble freezes; the auditor reports it, so print it where it gets read.
        # The flag exists to surface an import the artifact does not use. Auditors answer the
        # question either way, so most matching lines are denials -- "No imported definition
        # file goes entirely unused", "a used file, not an unused import" -- and printing those
        # buries the real ones. Drop a line whose unusedness is itself negated.
        # NB: inline (?i) is only legal at the start of a pattern in modern Python, so the
        # flag goes in the compile call.
        # `no` followed by a comma is an answer ("No, the import ... is not used"), not a denial
        denial = re.compile(r'\b(?:no(?!,)|none)\b.{0,120}?(?:unused|not use)'
                            r'|not an unused'
                            r'|\bis\b\W{0,2}used\b', re.I)
        for l in open(au).read().splitlines():
            # a bullet may name the file ("Def_Bar is not used") without the word "import"
            if not (re.search(r'(?i)import|\bDef_\w+|definition file|\.lean\b', l)
                    and re.search(r'(?i)unused|not used|uses nothing|nothing from|never used'
                                  r'|does not use', l)):
                continue
            if denial.search(l):
                continue
            print('IMPORTS ' + l.strip()[:160])
    rb = out.get('readback.md')
    if rb:
        t = whole = open(rb).read()
        # Naming the declaration in a heading is legitimate -- the testimony has to say what
        # it is about. Scan the body only, or the check cries wolf and stops being read.
        t = '\n'.join(l for l in t.splitlines() if not l.lstrip().startswith('#'))
        ticked, missing = re.findall(r'`([^`]+)`', t), None
        nf = os.path.join(d, 'BUNDLE_NAMES.json')
        if os.path.exists(nf):      # a bundle's read-back names the bundle's own declarations, and only those
            import json
            declared, members = json.load(open(nf, encoding='utf-8'))
            own = set(declared) | set(members)
            ticked = [x for x in ticked if x.split('.')[-1] not in own]
            named = {x.split('.')[-1] for x in re.findall(r'`([^`]+)`', whole)}
            missing = [x for x in dict.fromkeys(declared) if x not in named]
        checks = [
            ("Lean identifiers (want 0; use $math$)", len(ticked)),
            ("absolute paths (want 0)", len(re.findall(r'/home/[a-z]+/', t))),
            ("naming verdicts (want 0; belongs in audit.md)",
             len(re.findall(r'(?i)name (?:check|is accurate|is an accurate)|accurate label', t))),
            ("file:line citations (want 0; belongs in audit.md)",
             len(re.findall(r'\.lean:\d+', t))),
            ("KaTeX math spans (want > 0)", len(re.findall(r'\$[^$]+\$', t))),
        ]
        if missing is not None:
            checks.append(("declarations of the bundle not named (want 0)%s"
                           % (': ' + ', '.join(missing) if missing else ''), len(missing)))
        print("\nreadback.md against mission_auditor.md:")
        for label, n in checks:
            want_zero = "want 0" in label
            ok = (n == 0) if want_zero else (n > 0)
            print(f"  {'ok ' if ok else 'FAIL'} {label}: {n}")
            failed = failed or not ok
    n = sum(len(fs) for _, _, fs in os.walk(os.path.join(d, 'scratch')))
    print(f"\nprobe files left in scratch/: {n} (discarded at teardown)")
    return failed

def teardown(slug, force=False):
    """Remove a staging directory -- but refuse while the auditor may still be writing.

    An auditor writes readback.md first and audit.md second, so a directory holding the
    first but not the second belongs to an agent that has not finished. Tearing it down
    then destroys its task files, library symlinks and probes mid-flight: the agent
    notices the deletion and rewrites its deliverables from memory, unable to re-run a
    single probe. Worse, a `collect` racing the same window copies a draft readback and
    silently misses audit.md, and that draft is what gets published.

    This happened: four auditors were torn down while finalising, two published read-backs
    were pre-final, and two sets of working notes were lost outright. Waiting on the
    filesystem is the wrong signal -- wait for the agent's completion notification -- but
    the guard belongs here too, because attention is not a mechanism."""
    # Viterbo 2026-10-30: `teardown --force . NAME` took '.' as the slug, so d was ROOT itself
    # and every live auditor's directory went with it. Only one plain child of ROOT is removable.
    if (not slug or slug in ('.', '..') or os.sep in slug or (os.altsep and os.altsep in slug)
            or os.path.dirname(os.path.abspath(os.path.join(ROOT, slug))) != os.path.abspath(ROOT)):
        sys.exit(f"REFUSING to tear down {slug!r}: a slug names one staging directory, "
                 f"a plain name under {ROOT}")
    d = os.path.join(ROOT, slug)
    if not force and os.path.isdir(d):
        missing = [f for f in ('readback.md', 'audit.md') if not os.path.exists(os.path.join(d, f))]
        if missing:
            sys.exit(f"REFUSING to tear down {slug}: missing {', '.join(missing)} "
                     f"-- the auditor may still be writing. Pass --force to override.")
    if not os.path.isdir(d):
        sys.exit(f"NO SUCH staging directory: {d}")
    for e in os.listdir(d) if os.path.isdir(d) else []:   # never follow into shared libraries
        q = os.path.join(d, e)
        if os.path.islink(q): os.unlink(q)
    shutil.rmtree(d, ignore_errors=True)
    print(f"TORN DOWN {d}")

def mission_items(mdir):
    """[(key, artifact path, [imported bundle paths])] for every item of MISSION_DIR/mission.py:
    each definition bundle as its lib/ file, each theorem as its exact publish payload (preamble +
    formal_statement) written to a scratch file -- what the platform will freeze is what the
    auditor reads. Keys are the read-back names draft.py expects: Def_<name> or <name>."""
    import draft
    M = draft.load(os.path.abspath(mdir))
    src = os.path.join(ROOT, '_src', os.path.basename(os.path.abspath(mdir)))
    os.makedirs(src, exist_ok=True)
    def bundles(text):
        # transitively: a bundle's own imports are needed to expand it (CFP §5's T bundle uses
        # IsDyadic and mapA from the F bundle, which a statement about T never imports itself)
        out, todo = [], re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(Definitions\.\S+)', text, re.M)
        while todo:
            p = os.path.join(WS, todo.pop(0).replace('.', os.sep) + '.lean')
            if p not in out:
                out.append(p)
                todo += re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(Definitions\.\S+)', open(p, encoding='utf-8').read(), re.M)
        return out
    out = []
    for D in M.DEFINITIONS:
        path = os.path.join(os.path.abspath(mdir), 'lib', 'Def_%s.lean' % D['name'])
        out.append(('Def_' + D['name'], path, bundles(open(path, encoding='utf-8').read())))
    pay = M.payloads()
    for T in M.THEOREMS:
        pre, fs = pay[T['name']]
        path = os.path.join(src, T['name'] + '.lean')
        open(path, 'w', encoding='utf-8').write(pre + '\n\n' + fs + '\n')
        out.append((T['name'], path, bundles(pre)))
    # published items the mission audits too (a mission redone around frozen statements): the
    # artifact is the published statement in server shape, as fetch_theorems.py writes it
    for R in getattr(M, 'REFERENCES', []):
        if R.get('page') or R.get('audit'):
            path = os.path.join(WS, 'Theorems', 'Thm_%s.lean' % R['theorem_name'].replace('.', '_'))
            if not os.path.exists(path):
                sys.exit('%s is not in Theorems/: run fetch_theorems.py first' % R['theorem_name'])
            out.append((R['theorem_name'], path, bundles(open(path, encoding='utf-8').read())))
    return out


def slug_of(mdir, key):
    return ('%s-%s' % (os.path.basename(os.path.abspath(mdir)), key))[:150]


def stage_all(mdir, names, force=False):
    """Stage one auditor per item (or per NAME given); each prompt goes to _prompts/<slug>.txt."""
    import io, contextlib
    pdir = os.path.join(ROOT, '_prompts'); os.makedirs(pdir, exist_ok=True)
    items = [i for i in mission_items(mdir) if not names or i[0] in names]
    if names and len(items) != len(set(names)):
        sys.exit('unknown item(s): %s' % sorted(set(names) - {i[0] for i in items}))
    paths = {key: art for key, art, _ in mission_items(mdir)}
    for key, art, extras in items:
        slug = slug_of(mdir, key)
        settled = None if key.startswith('Def_') else settled_conventions(mdir, extras, paths)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            stage(slug, art, extras, force=force, settled=settled)
        prompt = buf.getvalue().split('\n\n', 1)[-1] if buf.getvalue().startswith('library') else buf.getvalue()
        prompt = prompt[prompt.find('Work only inside'):]
        open(os.path.join(pdir, slug + '.txt'), 'w').write(prompt)
        print('staged %-60s %d bundle(s)   prompt: %s' % (key[:60], len(extras), os.path.join(pdir, slug + '.txt')))


def settled_conventions(mdir, extras, paths):
    """[(bundle file, conventions section)] for each imported bundle of this mission whose collected
    read-back is of the bundle as it now is; a stale or missing one is named and left out."""
    out = []
    for e in extras:
        key = os.path.basename(e)[:-len('.lean')]
        rb = os.path.join(os.path.abspath(mdir), 'readbacks', key)
        if key not in paths or not os.path.exists(rb + '.audit.md'):
            continue
        sha = open(rb + '.artifact.sha256').read().strip() if os.path.exists(rb + '.artifact.sha256') else None
        if sha != stripped_sha(paths[key]):
            print('NOTE %s: its read-back is not of the current file, so its conventions are not passed on '
                  '(re-run that read-back first)' % key)
            continue
        sec = conventions_section(open(rb + '.audit.md', encoding='utf-8').read())
        if sec:
            out.append((os.path.basename(e), sec))
    return out


def stale_stagings(mdir):
    """Staging directories of this mission whose item mission.py no longer has (renamed or dropped):
    their testimony is of Lean that no longer exists, and collect-all, going by the current names,
    never reaches them (dense-subgroups, 2026-10-03)."""
    current = {slug_of(mdir, key) for key, _, _ in mission_items(mdir)}
    prefix = os.path.basename(os.path.abspath(mdir)) + '-'
    if not os.path.isdir(ROOT):
        return []
    return sorted(d for d in os.listdir(ROOT)
                  if d.startswith(prefix) and d not in current and os.path.isdir(os.path.join(ROOT, d)))


def collect_all(mdir, names, teardown_after=False):
    """Collect every staged item into MISSION_DIR/readbacks/<key>.{readback,audit}.md; exit 1 if
    any item is missing a file or fails a check, printing every IMPORTS line."""
    import tempfile
    rdir = os.path.join(os.path.abspath(mdir), 'readbacks'); os.makedirs(rdir, exist_ok=True)
    bad = []
    for key, _, _ in mission_items(mdir):
        if names and key not in names:
            continue
        slug = slug_of(mdir, key)
        if not os.path.isdir(os.path.join(ROOT, slug)):
            if names:
                bad.append(key); print('NOT STAGED', key)
            continue
        tmp = tempfile.mkdtemp()
        print('== %s' % key)
        shaf = os.path.join(ROOT, slug, 'ARTIFACT.sha256')
        sha = open(shaf).read() if os.path.exists(shaf) else None
        failed = collect(slug, tmp)
        # a failing pair never replaces the read-back in readbacks/ (it may be an auditor that has
        # not finished, or testimony that breaks the spec); it goes to readbacks/_failed/ to inspect
        dest = os.path.join(rdir, '_failed') if failed else rdir
        os.makedirs(dest, exist_ok=True)
        for kind in ('readback', 'audit', 'reply'):
            f = os.path.join(tmp, '%s.%s.md' % (slug, kind))
            if os.path.exists(f):
                shutil.move(f, os.path.join(dest, '%s.%s.md' % (key, kind)))
        shutil.rmtree(tmp, ignore_errors=True)
        if sha and not failed:
            open(os.path.join(dest, '%s.artifact.sha256' % key), 'w').write(sha)
        if failed:
            bad.append(key)
        elif teardown_after:
            teardown(slug)
    for d in stale_stagings(mdir):
        print('STALE %s: staged for an item mission.py no longer has; its testimony is of the old Lean '
              '(teardown %s --force)' % (d, d))
    print('\ncollected into %s; %s' % (rdir, 'FAILED: ' + ', '.join(bad) if bad else 'all clean'))
    return not bad


def carve_view(config, name, out=None):
    """Write the definitions-only view of a carved statement's signature closure (see the usage) and
    return its path. `name` is a node of the carve graph, or the published name the plan gives one."""
    import importlib.util
    import json
    spec = importlib.util.spec_from_file_location('carve_cli', os.path.join(HERE, 'carve.py'))
    cv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cv)
    from p2mlib import carve as C
    cfg = cv.load_config(config)
    g = cv.load_graph(cfg)
    plan = {}
    if os.path.exists(cv.plan_path(cfg)):
        plan = json.load(open(cv.plan_path(cfg), encoding='utf-8'))
    node = name if name in g.nodes else None
    if node is None:
        for n in list(plan.get('stubs') or ()) + list(plan.get('pieces') or ()):
            if C.statement_name(plan, n) == name:
                node = n
                break
    if node is None or node not in g.nodes:
        sys.exit('carve-view: %s is neither a node of the carve graph nor the published name of a planned '
                 'statement' % name)
    text, defs, thms = C.signature_view(g, node, external=cv.external_map(cfg))
    pub = C.statement_name(plan, node) if plan else C.pubname(node)
    if out is None:
        out = os.path.join(os.path.dirname(os.path.abspath(config)), 'readback_views',
                           '%s.defs.lean' % C.slug(pub))
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, 'w', encoding='utf-8') as f:
        f.write(text)
    print('%s: %d definitions of the signature of %s (%d bytes)' % (out, len(defs), pub, len(text.encode())))
    if thms:
        print('theorems the definitions use, left out of the view: %s' % ', '.join(thms))
    return out


def main():
    args = [a for a in sys.argv[1:] if a not in ('--force', '--teardown')]
    force = '--force' in sys.argv[1:]
    if args and args[0] == 'carve-view':
        if len(args) not in (3, 4):
            sys.exit(__doc__)
        carve_view(args[1], args[2], args[3] if len(args) == 4 else None)
        sys.exit(0)
    if args and args[0] in ('stage-all', 'collect-all'):
        if len(args) < 2:
            sys.exit(__doc__)
        if args[0] == 'stage-all':
            stage_all(args[1], args[2:], force=force)
        else:
            sys.exit(0 if collect_all(args[1], [a for a in args[2:] if a != '--teardown'],
                                      teardown_after='--teardown' in sys.argv) else 1)
        sys.exit(0)
    need = {'stage': 3, 'collect': 3, 'teardown': 2}
    if not args or args[0] not in need or len(args) < need[args[0]]:
        sys.exit(__doc__)
    cmd = args[0]
    if cmd == 'stage': stage(args[1], args[2], args[3:], force=force)
    elif cmd == 'collect':
        if os.path.basename(os.path.normpath(args[2])) == 'readbacks':
            # QFS 2026-09-26: files landed as mission-QFS.x.readback.md, and source_audit.py
            # reveal (which looks for QFS.x.readback.md) failed on them
            print('WARNING: collect names files by slug; for a mission item use collect-all '
                  'MISSION_DIR NAME, which names them by key')
        sys.exit(1 if collect(args[1], args[2]) else 0)
    else:
        if len(args) != 2:              # `teardown MISSION_DIR NAME` is the collect-all shape, not this
            sys.exit(f"teardown takes exactly one slug, got {args[1:]}")
        teardown(args[1], force=force)


if __name__ == '__main__':
    main()
