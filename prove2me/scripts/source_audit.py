#!/usr/bin/env python3
"""Source-side audit: what does the source sentence claim, and does the formalization say it?

usage: source_audit.py stage   MISSION_DIR NAME [--pages 12-14] [--force]  -> phase 1 prompt
       (--force re-stages a directory whose phase 1 has not written claims.md)
       source_audit.py decisions MISSION_DIR                   -> DECISIONS.md: every finding on the
                                                                  goal and milestones, for the human
                                                                  to decide (the gap review; see
                                                                  decisions.py)
       source_audit.py reveal  MISSION_DIR NAME                   -> phase 2 message
       source_audit.py collect MISSION_DIR NAME                   -> claims/coverage into readbacks/
       source_audit.py rephase2 MISSION_DIR NAME                  -> phase 2 again, for a fresh agent,
                                                                  after the Lean (or a bundle it
                                                                  uses) changed and was read back

The blind read-back (stage_auditor.py) says what the Lean says, and by design never sees the
source, so it cannot notice that the Lean says less than the source. Garrido III's M3 showed the
cost: "aua = (u_1, u_0)" also asserts aua in St(1), the statement dropped it, the natural-language
statement's "that is" hid the drop, and the read-back auditor's notes listed "Not that a u a in
St(1)" among five boilerplate non-claims where nobody would notice it.

This auditor works from the other side, in two enforced phases:

  1. `stage` gives it only the source: the quoted sentence (the “…” of the milestone description,
     never the captain's Route prose or the natural-language statement) and page images, context
     pages included, since notation is set there. It writes claims.md -- every atomic claim,
     notation-carried ones marked -- and replies.
  2. `reveal` then copies the item's blind readback.md into its directory and prints the message
     to continue it with; it writes coverage.md: each claim COVERED / WEAKER / MISSING, a near-miss
     object for each gap, and a VERDICT line.

`collect` files claims.md and coverage.md beside the item's read-back and exits 1 unless the
verdict is `faithful`. mission.py (draft.py's) may set SOURCE_PDF (path relative to MISSION_DIR)
CONTEXT_PAGES ('12-13') and PDF_PAGE_OFFSET (PDF page minus printed page, for a journal
reprint whose PDF does not start at the printed page 1); an item may add `context_pages` (e.g. '4,7', where the notions it
uses are defined), and a cited external result its own `source_pdf` (and `pdf_page_offset`);
--pages overrides the item's own page field.

The goal is audited like any milestone: it keeps its milestone_description (the quoted sentence)
in the mission data even though draft.py never posts it as a milestone.
"""
import os, re, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # p2mlib
from stage_auditor import ROOT, teardown  # same staging root as the read-back auditors
import draft


def item(M, name):
    # a definitions bundle is audited too, under the key of its read-back (`Def_<name>`): its
    # `source_pages` are where the source sets up its objects (Monod 2026-09-29: G, H and amenable
    # relations were never defined, and nothing compared the bundle with the source)
    if name.startswith('Def_'):
        for D in getattr(M, 'DEFINITIONS', []):
            if 'Def_' + D['name'] == name:
                if not D.get('source_pages'):
                    sys.exit('%s: give the bundle `source_pages` in mission.py' % name)
                return dict(D, name=name, page=D['source_pages'], bundle=True)
    for T in M.THEOREMS:
        if T['name'] == name:
            return T
    for R in getattr(M, 'REFERENCES', []):   # a published item the mission audits (has `page`)
        if R['theorem_name'] == name and R.get('page'):
            return dict(R, name=name)
    sys.exit('no theorem %s in mission.py' % name)


def pages(spec):
    out = set()
    for part in str(spec).replace('–', '-').split(','):
        m = re.match(r'\s*(\d+)(?:\s*-\s*(\d+))?', part)
        if m:
            a, b = int(m.group(1)), int(m.group(2) or m.group(1))
            out |= set(range(a, b + 1))
    return sorted(out)


def slug(mdir, name):
    return ('src-%s-%s' % (os.path.basename(os.path.abspath(mdir)), name))[:150]


def stage(mdir, name, page_spec=None, force=False):
    mdir = os.path.abspath(mdir)
    if force:
        # re-stage after the item's pages or quote changed (EZ 2026-10-04: context_pages added
        # after 58 audits were staged); a finished phase 1 is an auditor's work, never discarded
        d0 = os.path.join(ROOT, slug(mdir, name))
        if os.path.exists(os.path.join(d0, 'claims.md')):
            sys.exit('REFUSING to re-stage %s: its claims.md exists (phase 1 ran) -- collect it, '
                     'or run rephase2 if only the Lean changed' % slug(mdir, name))
        if os.path.isdir(d0):
            teardown(slug(mdir, name), force=True)
    M = draft.load(mdir)
    T = item(M, name)
    if not T.get('bundle'):
        # the bundle's audit comes first: statement audits skip bundle-level encodings, so without
        # it nobody compares the bundle with the source (CFW 2026-10-03 ran it last; verify caught it)
        for D in getattr(M, 'DEFINITIONS', []):
            if D.get('source_pages') and not os.path.exists(
                    os.path.join(mdir, 'readbacks', 'Def_%s.coverage.md' % D['name'])):
                print('NOTE Def_%s has no source audit yet: the skill runs it before the statement '
                      'audits (source_audit.py stage MISSION_DIR Def_%s)' % (D['name'], D['name']))
    # an item from another source (a cited external result) names its own PDF, and then the
    # mission's context pages and page offset do not apply to it
    own = bool(T.get('source_pdf'))
    pdf = os.path.join(mdir, T.get('source_pdf') or getattr(M, 'SOURCE_PDF', ''))
    if not os.path.isfile(pdf):
        sys.exit('set SOURCE_PDF in mission.py, or source_pdf on the item (path to the source PDF)')
    # the goal is a milestone for auditing purposes; an older mission's goal may carry no
    # milestone description, so an item may give its sentence directly as `source_quote`
    # the opening paragraph only: that is where the source's sentence is quoted; quotations in a
    # later *Route* or *External* paragraph explain how the source gets there and are not claims of
    # this statement (Monod M7 handed its auditor two Route quotes as "the sentence under audit")
    # (cut at the first *Route* / *External* paragraph, not at a blank line: a quoted sentence may
    # contain a displayed formula set off by blank lines, as Monod's Proposition 9 does)
    # (also cut at a *Formalization note* or *Correction*: its quotations explain a reading)
    opening = re.split(r'\n\n\*\*?(?:Route|External|Formalization note|Correction)\b',
                       T.get('milestone_description') or '')[0]
    # curly quotes delimit when present, so a straight quote inside a quotation (RFC 8439's
    # called "r" and "s") does not end it (Poly1305 B, 2026-11-24)
    quote = (re.findall(r'“(.+?)”', opening, re.S) if '“' in opening
             else re.findall(r'"(.+?)"', opening, re.S))
    if not quote and T.get('source_quote'):
        quote = [T['source_quote']]
    if not quote and not T.get('bundle'):
        sys.exit('%s: no quoted sentence (milestone description or source_quote)' % name)
    from p2mlib.staging import fresh_dir, render_pages
    d = fresh_dir(ROOT, slug(mdir, name))
    # a machine-code mission (mission.py PROGRAM = dict(property=..., companion=...), prove2me-program)
    # gets the program brief: claims tagged by kind, only the mission's property and the caller
    # interface judged, plus caller / result / public-secret / degenerate-input checks; no
    # DIRECTNESS or STRENGTH line, and code is never UNQUOTED (dbenbenn 2026-11-29, after AES-GCM C's
    # 155 rows, almost all functional content or unquoted code)
    prog = getattr(M, 'PROGRAM', None)
    if T.get('bundle'):
        brief = open(os.path.join(HERE, 'source-audit-bundle-brief.md'), encoding='utf-8').read()
        if prog:
            brief += open(os.path.join(HERE, 'source-audit-program-bundle-addendum.md'), encoding='utf-8').read()
        open(os.path.join(d, 'brief.md'), 'w', encoding='utf-8').write(brief)
    else:
        shutil.copy(os.path.join(HERE, 'source-audit-program-brief.md' if prog else 'source-audit-brief.md'),
                    os.path.join(d, 'brief.md'))
    # the item's own page, the mission's context pages, and the item's own context pages -- where
    # the notions its sentence uses are defined (Γ ∉ EG's auditor could not see EG's definition)
    # a cited result: `page` is the citing paper's page and `audit_pages` the cited paper's; the
    # auditor gets both, the citing page tagged `citing-` (strong convergence 2026-11-05: five
    # stagings had the citing page added by hand)
    # (`--pages` replaces the cited pages and keeps the citing one: 2026-11-06, it used to switch
    # the whole cited staging off, and two more stagings were fixed by hand)
    cited = own and bool(T.get('audit_pages') or page_spec) and T.get('page')
    cited_pages = page_spec or T.get('audit_pages')
    want = (pages(page_spec or (cited_pages if cited else T['page']))
            + ([] if own else pages(getattr(M, 'CONTEXT_PAGES', '')))
            + pages(T.get('context_pages', '')))
    citing_pdf = os.path.join(mdir, getattr(M, 'SOURCE_PDF', '') or '') if cited else ''
    if citing_pdf and not os.path.isfile(citing_pdf):
        citing_pdf = ''
    # pages are the source's own numbers (what `source` cites); a journal reprint's PDF starts
    # elsewhere, so mission.py sets PDF_PAGE_OFFSET = PDF page - printed page (CFP: -213)
    off = T.get('pdf_page_offset', 0) if own else getattr(M, 'PDF_PAGE_OFFSET', 0)
    # a bundle may draw on several papers: `source_parts` = [(pdf, pages, pdf_page_offset), ...],
    # each rendered as `<tag>-page-NNN` so the auditor can tell them apart (F-amenability, 2026-09-30)
    parts = T.get('source_parts')
    if parts:
        want = []
        for part_pdf, part_pages, part_off in parts:
            tag = os.path.splitext(os.path.basename(part_pdf))[0]
            render_pages(os.path.join(mdir, part_pdf), pages(part_pages), part_off, d, tag=tag)
            want += ['%s p. %d' % (tag, p) for p in pages(part_pages)]
    else:
        render_pages(pdf, sorted(set(want)), off, d)
    if citing_pdf:
        render_pages(citing_pdf, pages(T['page']), getattr(M, 'PDF_PAGE_OFFSET', 0), d, tag='citing')
    with open(os.path.join(d, 'source.md'), 'w', encoding='utf-8') as f:
        if T.get('bundle'):
            where = ('; '.join('%s pp. %s' % (os.path.basename(pp), pg) for pp, pg, _ in parts) if parts
                     else '%s, pp. %s' % (os.path.basename(pdf), T['page']))
            f.write('# Definitions under audit\n\nSources: %s: where the sources set up the objects '
                    'the results are about.\n\n' % where)
        else:
            if citing_pdf:
                where = '%s, p. %s, citing %s, pp. %s' % (os.path.basename(citing_pdf), T['page'],
                                                         os.path.basename(pdf), cited_pages)
            else:
                where = '%s, p. %s' % (os.path.basename(pdf), T['page'])
            f.write('# Sentence under audit\n\nSource: %s (%s)\n\n' % (where, T.get('result', '')))
            for q in quote:
                f.write('> %s\n\n' % ' '.join(q.split()))
        f.write('Page images of %s are in this directory.\n' % ', '.join(map(str, want if parts else sorted(set(want)))))
        if prog:
            f.write('\n## This mission\n\nThe property this mission states: %s.\n\nThe program\'s other '
                    'properties are stated elsewhere: %s.\n' % (prog['property'], prog['companion']))
        if citing_pdf:
            f.write('\n## Which paper is which\n\nThe sentences quoted above are from the *citing paper*, '
                    '%s, p. %s; its page images are the files `citing-page-*.png`.\n\nThe result under '
                    'audit is the one it cites from %s, pp. %s; those page images are the files '
                    '`page-*.png`. List the claims of the cited result in the form the citing paper '
                    'applies it, marking where the cited paper\'s own statement says more or less than '
                    'the citing sentence.\n' % (os.path.basename(citing_pdf), T['page'],
                                                os.path.basename(pdf), cited_pages))
    print('Work only inside %s. Everything below is relative to it.\n\n'
          'Read brief.md and do PHASE 1 only: read source.md and the page images, write claims.md,\n'
          'then reply in at most five lines. There is no formalization in your directory yet, and\n'
          'you must not look for one. Do not read or write anything outside this directory.' % d)


def reveal(mdir, name):
    mdir = os.path.abspath(mdir)
    d = os.path.join(ROOT, slug(mdir, name))
    cp = os.path.join(d, 'claims.md')
    # phase 2 starts from a COMPLETE claims list, not an existing file: an agent creates the file
    # before it has finished writing it, so the brief makes `END OF CLAIMS` the last line written
    if not (os.path.exists(cp) and 'END OF CLAIMS' in open(cp, encoding='utf-8').read()):
        sys.exit('REFUSING: %s is %s -- phase 1 is not finished'
                 % (cp, 'incomplete' if os.path.exists(cp) else 'missing'))
    shutil.copy(os.path.join(mdir, 'readbacks', name + '.readback.md'), os.path.join(d, 'readback.md'))
    if name.startswith('Def_'):
        write_bundle_context(mdir, name, os.path.join(d, 'context.md'))
        write_bundle_note(mdir, name, os.path.join(d, 'note.md'))
        print('Continue with PHASE 2 of brief.md: readback.md, context.md and note.md are now in your\n'
              'directory. Compare them with claims.md, write coverage.md exactly as Phase 2 specifies, and\n'
              'reply in at most five lines. Do not change claims.md.')
        return
    if getattr(draft.load(mdir), 'PROGRAM', None):
        print('Continue with PHASE 2 of brief.md: readback.md is now in your directory. Compare it with\n'
              'claims.md, write coverage.md exactly as Phase 2 specifies (the claims of the mission\'s\n'
              'kinds, the checks, the VERDICT line), and reply in at most six lines. Do not change claims.md.')
        return
    print('Continue with PHASE 2 of brief.md: readback.md is now in your directory. Compare it with\n'
          'claims.md, write coverage.md (with near-misses and the VERDICT, DIRECTNESS and STRENGTH\n'
          'lines), and reply in at most six lines. Do not change claims.md.')


def rephase2(mdir, name):
    """Phase 2 for a fresh agent: of a first audit staged with a complete claims.md, or again after the
    formalization changed and was read back anew.

    The claims were written from the source alone, so phase 1 stands; only the comparison is
    stale. Moore 2026-09-30: the partial-action bundle was strengthened after seven audits had
    been collected against read-backs of the old axiom. This stages the item afresh, restores its
    collected claims.md, moves the old coverage.md to readbacks/superseded/, reveals the current
    read-back and prints the prompt for a NEW agent (the phase-1 agent is gone)."""
    import contextlib, io
    mdir = os.path.abspath(mdir)
    rdir = os.path.join(mdir, 'readbacks')
    claims = os.path.join(rdir, name + '.claims.md')
    d = os.path.join(ROOT, slug(mdir, name))
    staged = os.path.join(d, 'claims.md')
    if os.path.exists(staged) and 'END OF CLAIMS' in open(staged, encoding='utf-8').read():
        # a first audit whose phase-1 agent has ended (a headless run cannot continue it): the staged
        # directory already is what phase 2 needs (q517-q523, q543, q544, q816, q820, q821)
        if os.path.exists(os.path.join(d, 'coverage.md')):
            sys.exit('REFUSING: phase 2 of %s has already written coverage.md -- collect it first' % name)
        with contextlib.redirect_stdout(io.StringIO()):
            reveal(mdir, name)
        print_phase2(d, name)
        return
    if not (os.path.exists(claims) and 'END OF CLAIMS' in open(claims, encoding='utf-8').read()):
        sys.exit('REFUSING: %s is missing or incomplete -- run phase 1 (stage) instead' % claims)
    cov = os.path.join(rdir, name + '.coverage.md')
    if os.path.exists(cov):
        sup = os.path.join(rdir, 'superseded')
        os.makedirs(sup, exist_ok=True)
        k, dst = 1, os.path.join(sup, name + '.coverage.md')
        while os.path.exists(dst):
            k += 1
            dst = os.path.join(sup, '%s.coverage.%d.md' % (name, k))
        shutil.move(cov, dst)
    with contextlib.redirect_stdout(io.StringIO()):
        stage(mdir, name)
    shutil.copy(claims, staged)
    with contextlib.redirect_stdout(io.StringIO()):
        reveal(mdir, name)
    print_phase2(d, name)


def print_phase2(d, name):
    """The prompt for a phase-2 agent that did not write the claims."""
    extra = ', context.md and note.md' if name.startswith('Def_') else ''
    print('Work only inside %s. Everything below is relative to it.\n\n'
          'Read brief.md. PHASE 1 is already done: claims.md in this directory is the complete claims\n'
          'list, written from the source alone; do not change it. Do PHASE 2 only: readback.md%s %s now\n'
          'in your directory. Compare with claims.md, write coverage.md (with near-misses and the VERDICT\n'
          'line) exactly as Phase 2 specifies, and reply in at most six lines. Do not read or write\n'
          'anything outside this directory.' % (d, extra, 'are' if extra else 'is'))


# The bundle brief's role check and QUOTES check (2026-10-03, dbenbenn): CFW's IsHyperfinite was
# judged EQUIVALENT "within the source's setting" because every statement that ASSUMED it also
# assumed "discrete measured"; Corollaries 12-13 CONCLUDED it of tail relations that need not be,
# and the bundle note had quoted Definition 1(2) without its subject "the discrete measured
# equivalence relation R". The brief's examples are deliberately not the CFW case, so that the
# regression run on the old CFW bundle tests the check rather than recognizes the answer.
def write_bundle_note(mdir, name, dst):
    """note.md for phase 2 of a bundle audit: the bundle's own note (its natural-language statement),
    which quotes the source's defining sentence for each definition. CFW (2026-10-03) quoted
    Definition 1(2) as "up to a null set, a countable increasing union of type I equivalence
    relations", without its subject "the discrete measured equivalence relation R", and the
    presupposition it carried was lost from IsHyperfinite; phase 2 checks the quotes."""
    M = draft.load(mdir)
    D = next((D for D in getattr(M, 'DEFINITIONS', []) if 'Def_' + D['name'] == name), {})
    open(dst, 'w', encoding='utf-8').write('# The bundle note\n\n' + (D.get('nls') or '(no note)') + '\n')


def write_bundle_context(mdir, name, dst):
    """context.md for phase 2 of a bundle audit: what else the formalization has.

    The first bundle audit (Monod, 2026-09-29) saw only the bundle's read-back and flagged 27 rows,
    most of them notions provided by another bundle, by Mathlib, or inline in a statement, or needed
    only by proofs or by results the mission leaves out. This gives phase 2 that context."""
    M = draft.load(mdir)
    # statement preambles from the payloads, not draft.desired(): that needs every read-back, and
    # the bundle is audited before (or while) the statements get theirs
    pre = [p for p, _ in (M.payloads().values() if hasattr(M, 'payloads') else [])]
    ws = draft.WS if hasattr(draft, 'WS') else os.path.expanduser('~/claude/prove2me_workspace')
    mods = set()
    for f in [os.path.join(mdir, 'lib', name + '.lean')]:
        if os.path.exists(f):
            mods |= set(re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+Definitions\.(Def_\w+)', open(f, encoding='utf-8').read(), re.M))
    for pr in pre:
        mods |= set(re.findall(r'^import Definitions\.(Def_\w+)', pr or '', re.M))
    mods.discard(name)
    out = ['# Context for the definitions audit\n',
           '## Other definition files the formalization imports\n']
    for m in sorted(mods):
        f = os.path.join(ws, 'Definitions', m + '.lean')
        names = re.findall(r'^(?:noncomputable )?(?:def|structure|abbrev|class|inductive) (\S+)',
                           open(f, encoding='utf-8').read(), re.M) if os.path.exists(f) else []
        out.append('- `%s`: %s' % (m, ', '.join('`%s`' % n for n in names) or '(file not found)'))
    out.append('\nMathlib\'s own notions (groups, subgroups, commutators and derived subgroups, free '
               'groups, orders, measures, …) count as available.\n')
    out.append('## The statements of the formalization\n')
    for T in M.THEOREMS:
        out.append('### %s\n\n%s\n' % (T.get('title') or T['name'], T.get('nls') or ''))
    desc = os.path.join(mdir, 'description.md')
    if os.path.exists(desc):
        m = re.search(r'^## (?:Formalization scope|What is left out)\s*\n(.*?)(?=^## |\Z)', open(desc, encoding='utf-8').read(), re.M | re.S)
        if m:
            out.append('## What the formalization leaves out\n\n' + m.group(1).strip() + '\n')
    open(dst, 'w', encoding='utf-8').write('\n'.join(out))


def collect(mdir, name):
    mdir = os.path.abspath(mdir)
    d = os.path.join(ROOT, slug(mdir, name))
    rdir = os.path.join(mdir, 'readbacks')
    ok = True
    for f, tgt in (('claims.md', name + '.claims.md'), ('coverage.md', name + '.coverage.md')):
        p = os.path.join(d, f)
        if not os.path.exists(p):
            print('MISSING', f); ok = False; continue
        shutil.copy(p, os.path.join(rdir, tgt))
    cov = os.path.join(rdir, name + '.coverage.md')
    verdict = re.search(r'VERDICT:\s*(.+)', open(cov, encoding='utf-8').read()) if os.path.exists(cov) else None
    print('VERDICT', verdict.group(1).strip() if verdict else '(none)')
    # advisory: a faithful statement can still hide the source's object (CFP §7's 𝒯′ was a
    # bijection with binary words; the graph was never named). Printed, never a failure.
    direct = re.search(r'DIRECTNESS:\s*(.+)', open(cov, encoding='utf-8').read()) if os.path.exists(cov) else None
    if direct and not direct.group(1).strip().lower().startswith('direct'):
        print('DIRECTNESS', direct.group(1).strip(), '  <- consider restating to name the source object')
    # advisory: a claim covered only by its strongest reading (a negated existence read with the weakest
    # notion of map) may outrun the source's proof (q168, Viterbo Remark 1.8, 2026-11-04). Never a failure.
    strength = re.search(r'STRENGTH:\s*(.+)', open(cov, encoding='utf-8').read()) if os.path.exists(cov) else None
    if strength and strength.group(1).strip().lower().startswith('strongest'):
        print('STRENGTH', strength.group(1).strip(),
              "  <- check that the source's proof, with what it cites, reaches this reading "
              '(SKILL.md, When the sentence outruns its citation)')
    if ok:
        teardown(slug(mdir, name), force=True)
    return ok and verdict and verdict.group(1).strip().lower().startswith(('faithful', 'literal'))


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == 'decisions':
        import decisions
        decisions.build(os.path.abspath(a[1]))
        sys.exit(0)
    if len(a) < 3 or a[0] not in ('stage', 'reveal', 'collect', 'rephase2'):
        sys.exit(__doc__)
    if a[0] == 'stage':
        stage(a[1], a[2], a[a.index('--pages') + 1] if '--pages' in a else None, force='--force' in a)
    elif a[0] == 'reveal':
        reveal(a[1], a[2])
    elif a[0] == 'rephase2':
        rephase2(a[1], a[2])
    else:
        sys.exit(0 if collect(a[1], a[2]) else 1)
