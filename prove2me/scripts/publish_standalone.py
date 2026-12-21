#!/usr/bin/env python3
"""Publish a folder's standalone statements (POST /submit-problem), wait for the jobs, record ids in
published_ids.json, and verify every published field against the folder.

usage: publish_standalone.py DIR [--go] [--only=NAME[,NAME...]]

Without --go it is a dry run, as draft.py upload is: it checks everything, lists what it would publish,
and sends nothing (`--dry` is accepted and changes nothing). A folder with nothing new to publish is only
verified, which writes nothing, so that needs no --go. Until 2026-12-01 the default was to publish and
`--dry` opted out; twice a call meant as a dry run published (mission D's ten Def_Arm64V2_* bundles,
2026-11-30, among them), so the default was turned round.

DIR/mission.py supplies NAMESPACE, TAGS, THEOREMS [{name, page, result, ...}; optional namespace, and theorem
when the declared name differs from the file key name, e.g. two `special_identity` in two namespaces], src(page, result, extra,
ref), and DIR/prose/<name>.md each item's title (front matter) and natural-language statement (body);
a PROSE {name: {title, nls}} dict in mission.py is read only to verify a folder published before
2026-10-03, and a new item whose prose is in Python is refused (Python string escapes put a literal
backslash into five Lusin-Novikov statements). Also and optionally DEFINITIONS [{name, title, nls, page, result[,
extra, tags]}] with code in DIR/lib/Def_<name>.lean, published first; DIR/lib/Thm_<name>.lean holds the statement (imports, then
the namespaced `theorem … := by sorry`). Already-published names (published_ids.json) are skipped,
so a rerun only verifies. Before anything is sent (and under --dry), a new item's title or statement with a
gendered pronoun is refused, by the check submit_solution.py runs on explanations (q286, q338), and so is an
`import Definitions.Def_X` whose bundle is neither published nor a DEFINITIONS entry (q324), and a new
statement whose preamble imports all of Mathlib (narrow_imports.py; WHOLE_MATHLIB keeps one on purpose). Generalised 2026-09-30 from the per-folder publish.py of
p2m-standalone/t-finitely-presented and grigorchuk-growth.
"""
import json, os, sys, time

SK = os.path.dirname(os.path.abspath(__file__))


TITLE_MAX = 200


def long_titles(payloads, defs, limit=TITLE_MAX):
    """Names whose title the platform would refuse ('must be at most 200 characters'). Checked
    before anything is sent: 2026-10-10 a bundle published and its statement was then refused."""
    out = [p['theorem_name'] for p in payloads if len(p.get('theorem_title') or '') > limit]
    out += ['Def_' + d['definition_name'] for d in defs if len(d.get('definition_title') or '') > limit]
    return sorted(out)


def pronoun_hits(payloads, defs, ids):
    """`name field: 'his', ...` for each new item (not in published_ids.json) whose title or natural-language
    statement has a gendered pronoun, by the check submit_solution.py runs on explanations
    (p2mlib.explanation.pronouns). q286 and q338 (2026-11-11/12) published "proves his (1.9)" and "his
    Theorem 2.8" here, and the explanation check refused the same phrase minutes later."""
    from p2mlib.explanation import pronouns
    out = []
    items = [(p['theorem_name'], p['theorem_title'], p['natural_language_statement']) for p in payloads]
    items += [('Def_' + d['definition_name'], d['definition_title'], d['natural_language_statement']) for d in defs]
    for name, title, nls in items:
        if name in ids:
            continue
        for field, text in (('title', title), ('statement', nls)):
            ws = pronouns(text)
            if ws:
                out.append('%s %s: %s' % (name, field, ', '.join(repr(w) for w in ws)))
    return out


def whole_mathlib_new(payloads, ids, keep):
    """Full names of the statements not yet published whose preamble imports all of Mathlib, unless
    mission.py WHOLE_MATHLIB {short or full name: reason} keeps them. Every proof that imports such a
    statement starts at ~6.4 GB of the verifier's 7150 MiB (x25519-dalek helper statements,
    2026-11-23); narrow_imports.py DIR --write narrows them."""
    from p2mlib.narrow import whole_mathlib
    return [p['theorem_name'] for p in payloads
            if p['theorem_name'] not in ids and whole_mathlib(p.get('preamble'))
            and p['theorem_name'] not in keep and p['theorem_name'].rsplit('.', 1)[-1] not in keep]


def unknown_bundles(payloads, defs, call, ws=None):
    """`item imports Definitions.Def_X` for each bundle a statement (or bundle) imports that is neither a
    DEFINITIONS entry of the folder nor published: the workspace's Definitions/Def_X.lean that is not a draft
    stub (fetch_theorems writes published bundles there), else the platform's exact-name lookup. q324
    (2026-11-12): DEFINITIONS 'Claim13Aux' publishes as Def_Claim13Aux, the statements imported
    Def_RepellingPairs_Claim13Aux, and the statement publish failed "unknown import" after the bundle was live."""
    import re
    from p2mlib.workspace import workspace, drafts
    from p2mlib.importcheck import bundle_published
    ours = {d['definition_name'] for d in defs}
    items = [(p['theorem_name'], p['preamble']) for p in payloads]
    items += [('Def_' + d['definition_name'], d['definition']) for d in defs]
    imports = [(name, x) for name, text in items
               for x in re.findall(r'^import Definitions\.Def_(\S+)', text or '', re.M) if x not in ours]
    if not imports:
        return []
    try:
        ws = ws or workspace()
    except SystemExit:
        ws = None
    dr = drafts(ws) if ws else {}
    out, known = [], {}
    for name, x in imports:
        if x not in known:
            local = ws and os.path.exists(os.path.join(ws, 'Definitions', 'Def_%s.lean' % x)) \
                and 'Definitions.Def_' + x not in dr
            known[x] = bool(local) or bundle_published('Definitions.Def_' + x, call)
        if not known[x]:
            out.append('%s imports Definitions.Def_%s' % (name, x))
    return out


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if len(args) != 1:
        sys.exit(__doc__)
    here = os.path.abspath(args[0])
    sys.path[:0] = [here, SK]
    from p2m import call
    from p2mlib.mission import load, lib_payload
    M = load(here)
    payloads, in_python = [], set()
    for T in M.THEOREMS:
        pre, body = lib_payload(os.path.join(here, 'lib', 'Thm_%s.lean' % T['name']))
        if T.get('_prose_file'):
            P = {'title': T['title'], 'nls': T['nls']}
        else:
            P = M.PROSE[T['name']]
            in_python.add('%s.%s' % (T.get('namespace', M.NAMESPACE), T['name']))
        payloads.append({'theorem_name': '%s.%s' % (T.get('namespace', M.NAMESPACE), T.get('theorem', T['name'])),
                         'theorem_title': P['title'], 'formal_statement': body, 'preamble': pre,
                         'natural_language_statement': P['nls'],
                         'source': M.src(T['page'], T['result'], T.get('extra'), T.get('ref')),
                         'tags': T.get('tags', M.TAGS)})
    defs = []
    for D in getattr(M, 'DEFINITIONS', []):
        if not D.get('_prose_file'):
            in_python.add('Def_' + D['name'])
        defs.append({'definition_name': D['name'], 'definition_title': D['title'],
                     'definition': open(os.path.join(here, 'lib', 'Def_%s.lean' % D['name']), encoding='utf-8').read(),
                     'natural_language_statement': D['nls'],
                     'source': M.src(D['page'], D['result'], D.get('extra'), D.get('ref')),
                     'tags': D.get('tags', M.TAGS)})
    # --only=NAME[,NAME]: publish (and verify) just these statements, by short or full name; a later
    # run without it publishes the rest (Erschler-Zheng 2026-10-06: one of 28 was imported by the
    # mission's proofs, and the whole package would have held the mission's publish queue ~6 hours)
    only = [n for a in sys.argv[1:] if a.startswith('--only=') for n in a[len('--only='):].split(',') if n]
    if only:
        known = {p['theorem_name'] for p in payloads} | {p['theorem_name'].rsplit('.', 1)[-1] for p in payloads}
        if [n for n in only if n not in known]:
            sys.exit('--only: no statement named ' + ', '.join(n for n in only if n not in known))
        payloads = [p for p in payloads if p['theorem_name'] in only or p['theorem_name'].rsplit('.', 1)[-1] in only]
    for d in defs:
        print('Def_' + d['definition_name']); print('   ', d['source'])
    for p in payloads:
        print(p['theorem_name']); print('   ', p['source'])
    # a raw string keeps `\"`, which Markdown shows as a backslash (Lusin-Novikov, 2026-10-03: five
    # natural-language statements published with `\"Borel\"` and patched one by one)
    bad = [x.get('theorem_name') or 'Def_' + x.get('definition_name', '?')
           for x in payloads + defs for k in ('theorem_title', 'natural_language_statement', 'source')
           if '\\"' in (x.get(k) or '')]
    if bad:
        sys.exit('escaped quote (\\") in the prose of: ' + ', '.join(sorted(set(bad))))
    long = long_titles(payloads, defs)
    if long:
        sys.exit('title over %d characters: %s' % (TITLE_MAX, ', '.join(long)))
    unk = unknown_bundles(payloads, defs, call)
    if unk:
        sys.exit('import of a bundle that is neither published nor in DEFINITIONS (a DEFINITIONS entry `name` '
                 'publishes as Def_<name>, so `name` is the whole suffix after Def_):\n  ' + '\n  '.join(unk)
                 + '\n  DEFINITIONS: ' + (', '.join(repr(d['definition_name']) for d in defs) or '(none)')
                 + '\n  (a published bundle missing from the workspace: fetch_theorems.py --names Def_<name>)')
    ids_path = os.path.join(here, 'published_ids.json')
    ids = json.load(open(ids_path)) if os.path.exists(ids_path) else {}
    wm = whole_mathlib_new(payloads, ids, getattr(M, 'WHOLE_MATHLIB', {}) or {})
    if wm:
        sys.exit('preamble imports all of Mathlib, which costs every proof importing the statement ~6.4 GB of the '
                 "verifier's 7150 MiB:\n  " + '\n  '.join(wm) + '\n  narrow it: narrow_imports.py %s --write '
                 '(or keep it, with the reason, in mission.py WHOLE_MATHLIB)' % args[0])
    from p2mlib.repolinks import repo_leaks
    leaks = repo_leaks([(x.get('theorem_name') or 'Def_' + x.get('definition_name', '?'), x.get(k))
                        for x in payloads + defs for k in ('theorem_title', 'natural_language_statement', 'source')
                        if (x.get('theorem_name') or 'Def_' + x.get('definition_name', '?')) not in ids])
    if leaks:
        # 2026-12-21: published notes pointed at "the mission repository" / "mission repo `checks/…`"
        sys.exit('prose of a new item refers to a repository readers cannot open:\n  '
                 + '\n  '.join('%s: %s' % w for w in leaks))
    hits = pronoun_hits(payloads, defs, ids)
    if hits:
        sys.exit('gendered pronoun in the prose of a new item (use the surname, "the paper" or "they"):\n  '
                 + '\n  '.join(hits))
    new = ['Def_' + d['definition_name'] for d in defs if 'Def_' + d['definition_name'] not in ids] \
        + [p['theorem_name'] for p in payloads if p['theorem_name'] not in ids]
    if new and '--go' not in sys.argv:
        print('dry run: would publish %d item(s) not in published_ids.json (some may be live already and '
              'only be recorded):\n  %s\npass --go to publish' % (len(new), '\n  '.join(new)))
        return

    def wait(job_id):
        while True:
            j = call('GET', '/publish-jobs/' + job_id)
            if j.get('status') in ('PUBLISHED', 'FAILED', 'ERROR'):
                return j
            time.sleep(8)

    def existing(name):
        """(theorem id, None) if the platform has `name` published, (None, job id) if a job of ours for it
        is still queued or compiling, else (None, None). A rerun after an interrupted one (killed while
        the platform's queue sat for an hour, Lodha-Moore 2026-10-02) must neither publish twice nor
        lose a published id that published_ids.json never recorded."""
        hit = [t for t in (call('GET', '/theorems?theorem_name=' + name).get('theorems') or [])
               if t.get('theorem_name') == name]
        if hit:
            return hit[0].get('theorem_id') or hit[0].get('id'), None
        for st in ('PENDING', 'COMPILING'):
            for j in call('GET', '/publish-jobs?status=%s&limit=100' % st).get('publish_jobs') or []:
                if j.get('theorem_name') == name:
                    return None, j['id']
        return None, None
    # definitions bundles first (POST /submit-definition, one per call): the statements import them
    # (Lodha–Moore positive-commutation bundle, 2026-10-02); recorded as Def_<name>
    for d in defs:
        key = 'Def_' + d['definition_name']
        if key in ids:
            continue
        tid, job = existing(d['definition_name'])
        if tid:
            ids[key] = tid
            json.dump(ids, open(ids_path, 'w'), indent=1)
            continue
        if not job:
            if key in in_python:
                sys.exit('%s: write its prose in prose/%s.md, not in mission.py' % (key, d['definition_name']))
            r = call('POST', '/submit-definition', d)
            assert isinstance(r, dict) and '__error' not in r and r.get('job_id'), r
            job = r['job_id']
            print('   job %s for %s' % (job, key), flush=True)
        else:
            print('   waiting on the queued job %s for %s' % (job, key))
        j = wait(job)
        assert j.get('status') == 'PUBLISHED', (key, j.get('status'), j.get('error_message'))
        ids[key] = j.get('theorem_id') or j.get('definition_id')
        json.dump(ids, open(ids_path, 'w'), indent=1)
    for d in defs:
        key = 'Def_' + d['definition_name']
        t = call('GET', '/theorems/' + ids[key]); t = t.get('theorem', t)
        nm = lambda x: ' '.join((x or '').split())
        bad = [k for k, tk in (('natural_language_statement', 'natural_language_statement'), ('source', 'source'),
                               ('definition_title', 'theorem_title')) if nm(t.get(tk)) != nm(d[k])]
        print('PUBLISHED %s %s %s  %s' % (key, ids[key], t.get('status'),
                                          'title/prose/source match' if not bad else 'MISMATCH: %s' % bad))
    jobs, todo = {}, []
    for p in payloads:
        if p['theorem_name'] in ids:
            continue
        tid, job = existing(p['theorem_name'])
        if tid:
            ids[p['theorem_name']] = tid
            json.dump(ids, open(ids_path, 'w'), indent=1)
        elif job:
            jobs[p['theorem_name']] = job
        else:
            todo.append(p)
    py = [p['theorem_name'] for p in todo if p['theorem_name'] in in_python]
    if py:
        sys.exit('write the prose of %s in prose/<name>.md, not in mission.py' % ', '.join(py))
    if todo:
        r = call('POST', '/submit-problem', {'problems': todo})
        assert isinstance(r, dict) and '__error' not in r and r.get('jobs'), r
        jobs.update({p['theorem_name']: job['job_id'] for p, job in zip(todo, r['jobs'])})
        # the job ids reach the log before the wait: a run killed while waiting can be resumed (q477, q751)
        for p, job in zip(todo, r['jobs']):
            print('   job %s for %s' % (job['job_id'], p['theorem_name']), flush=True)
    # every job is waited for and every PUBLISHED id recorded before a failure stops the run: q494
    # (2026-11-28) stopped at a transient FAILED job and lost the id of a later one that had published
    failed = []
    for name, job in jobs.items():
        j = wait(job)
        if j.get('status') != 'PUBLISHED':
            failed.append('%s: %s %s' % (name, j.get('status'), j.get('error_message')))
            continue
        ids[name] = j['theorem_id']
        json.dump(ids, open(ids_path, 'w'), indent=1)
    norm = lambda x: ' '.join((x or '').split())
    for p in payloads:
        if p['theorem_name'] not in ids:
            continue
        t = call('GET', '/theorems/' + ids[p['theorem_name']]); t = t.get('theorem', t)
        bad = [k for k in ('formal_statement', 'preamble', 'natural_language_statement', 'theorem_title', 'source')
               if norm(t.get(k)) != norm(p[k])]
        print('PUBLISHED %s %s %s  %s' % (p['theorem_name'], ids[p['theorem_name']], t.get('status'),
                                          'all fields match' if not bad else 'MISMATCH: %s' % bad))
    if failed:
        sys.exit('FAILED to publish (the others are recorded in published_ids.json; rerun to retry these, '
                 'a transient "Import parser timed out" passes unchanged):\n  ' + '\n  '.join(failed))


if __name__ == '__main__':
    sys.stdout.reconfigure(line_buffering=True)     # a log redirected to a file shows each line at once
    main()
