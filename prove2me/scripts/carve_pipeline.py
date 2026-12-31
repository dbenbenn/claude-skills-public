#!/usr/bin/env python3
"""The one driver for the module-route carve of a ported openai/math result; runs from a skill snapshot.

usage: carve_pipeline.py DIR [parameters] [--stop-after STEP] [--from STEP] [--redo STEP ...]
                         [--publish] [--upgrade | --snapshot REV] [--allow-dirty] [--list] [--detach]
                         [--overlap | --no-overlap] [--no-stream-bundles] [--keep-port] [--claim-folder]
                         [--forget-publishing]
       carve_pipeline.py DIR --native --folder F --root-module Solutions.F.X.Main --target LOCAL
                         [--proves LOCAL=PUBLISHED[@ID]] --bundle-prefix P [--forced NAME|FILE.json ...]
       carve_pipeline.py DIR --wait [MINUTES]

DIR is the carve directory. The first run needs the parameters, which are stored in DIR/pipeline.json
(a later run takes none; a different value is refused):
  --folder F            workspace folder Solutions/F for the ported modules
  --root-module M       OpenAI module of the goal's closure root (e.g. OAI.Analysis.Foo.Main)
  --target T            the published theorem to prove (repeat; the first is the config's target)
  --bundle-prefix P     bundle name prefix        [--budget 55]  seconds per piece
  --def Definitions.Def_X   (repeat) published bundles the ports import (a bare Def_X means
                        Definitions.Def_X); default: the import lines of the targets' statements. Either way
                        the Def_ bundles they import come too (def_closure, q227). A list without a bundle
                        the targets' statements import stops at `inputs` (q238); an edit of `defs` in
                        pipeline.json re-runs inputs, wsbuild and config alone, then extdefs onward
  --forced NAME         (repeat) theorems published as statements of their own
  --patches FILE        single-file patches, filtered for the module route (carve_prep filter-patches)
  --compat-imports narrow|M1,M2   --stdsimplex auto|structure|subtype|off   (oai_port_modules options)
  --unif-integrable on|off   (oai_port_modules option; pipeline.json `unif_integrable`)
  --module-privacy on|off   (oai_port_modules option, p2mlib.portprivacy; on for a new port, and an older carve's
                             pipeline.json without `module_privacy` keeps the port it has)
  --aux-proofs on|off       (the same, p2mlib.portauxproofs: the port's own `X._proof_N` proved where they are used)
  --fetch [--commit SHA]  run oai_fetch first: it copies the root's import closure into DIR/src/lean
                        from the local openai/math clone (~/claude/openai-math), the network only for
                        what the clone lacks. Else DIR/src/lean (or --lean-src) must exist and hold the
                        closure only: port and filter_patches refuse a tree with more than 50 OpenAI
                        modules outside it (a whole openai/math checkout ports every module)
  --foreign DIR         (repeat; pipeline.json `foreign`) a local checkout of a foreign package the closure
                        imports, at the commit openai/math pins: the fetch step passes it to oai_fetch.py
                        --foreign, which copies that package's part of the closure beside OAI/ (q244)
  --meta FILE           oai_meta.json for the prose templates (default DIR/oai_meta.json)
  --config-set JSON     keys merged into config.json after `carve_prep config` (pinned, frozen, ...)
  --measure-flag=FLAG   (repeat) passed to carve_measure.py, e.g. --measure-flag=--drop-false-edges
  --tags T              publish-prep tags (default openai-math)
  --no-overlap          the classic order (every item measured before anything publishes); a new carve
                        is in overlap mode (below) unless this is given, an existing pipeline.json without
                        the key `overlap` stays classic
  pipeline.json `hide_instances` (no flag; edit the file): instance names hidden by an `attribute [-instance]`
                        line after the imports of every ported module (the port's --header), e.g. global compat
                        instances that slow a development with its own instances (oaiq-122)

Native mode (--native; pipeline.json "native": true; p2mlib.nativecarve): the development is our own, not an
openai/math port, and already built in WORKSPACE/Solutions/F (`lake build` of the root). Nothing is fetched,
ported or built: the steps start at `config` (fetch ... wsbuild do not exist for it), and from `graph` on they
are the port's, with resume, --detach/--wait, calibrate, overlap publishing and the monitoring section as for
any carve. Its parameters:
  --folder F            the tree's folder under Solutions/ (config `prefix` Solutions.F, a dotted module prefix)
  --root-module M       full module name(s) of the root, comma-separated (config `roots`)
  --target T            (repeat) the development's theorems to prove; one that is not in --proves becomes a new
                        published statement
  --proves LOCAL=PUBLISHED[@ID]   (repeat) target LOCAL proves the statement already published as PUBLISHED
                        (prove2.me id ID, or a prefix of it, checked in `names`): no stub is published for it,
                        its piece is Sol_<PUBLISHED slug>.lean, submitted against the existing theorem, and the
                        piece never imports the statement it proves (carve.inline_target_statement); what rests
                        on PUBLISHED stays inside that piece (config `no_promote`, set by `extdefs`)
  --forced NAME|FILE.json   as for a port; a FILE.json is a JSON list of names
  --times TIMES.jsonl   a per-module measurement ({"module", "build_s"} a line, CPU seconds of `lean` on the
                        module alone): the cost model's times, less the 3 s import; a module it lacks takes
                        the time LeanInfo recorded in `graph`. A changed file re-runs from `extdefs`
  --meta FILE           the native meta file (default DIR/native_meta.json): title, credit, repo, commit, paths,
                        optional paper, tags, license (p2mlib/nativecarve.py has the format); write it first
`config` refuses a tree whose .olean files are missing or older than their sources, and writes config.json from
the roots' import closure: `external_theorems` = the `Theorems.Thm_*` it imports, `extra_olean_modules` = every
Definitions/Theorems module it reaches, `carry_stub_definitions` (carve.Graph.ext_imports), `external` = the
--proves targets. `extdefs` runs `carve_prep.py native-prep`: the cost model's build log (DIR/build_adj.log)
from the per-module elaboration times `graph` recorded (LeanInfo, `jobs` 1), and `no_promote`. An edit of a
closure module makes `config` stale: rebuild, and the resume re-reads the graph. --fetch, --patches, --def,
--compat-imports and the other port parameters are refused; post-carve patches go in --config-set `patches`.

Steps (STEPS in p2mlib.carvepipeline): fetch, inputs (the targets' published statements and their Def_
bundles are fetched into the workspace when missing; inputs and config stop when they, the Def_ bundles or the
external theorems import, through any chain, a file over 1,048,576 bytes: the platform's import parser refuses
every item importing it, q361), filter_patches, port, build, wsbuild, config, graph,
extdefs, plan, gen, names (planned names already live with other text fail here, before measuring),
order, measure, calibrate, publish_prep, prose, check_text, dryrun (split_run.py without
--go: lookups only), and with --publish the real `split_run.py --go`. Each step is idempotent and
resumable: its result is recorded in DIR/pipeline_state.json, its output in DIR/logs/STEP.log, and the
first failure stops the run with the log's tail (re-run the same command to resume). --redo STEP
re-runs one step; --from STEP forgets it and everything after; --stop-after STEP stops there.

Stale steps: each step records content hashes of what it reads from another step (patches file and
sources -> filter_patches; port_patches.json and sources -> port; the ported modules -> build, config;
config.json's external_defs, which extdefs writes -> plan). A patches file counts by its entries without their
`why` text (p2mlib.carvepipeline.patches_text_hash): editing a `why`, or re-serialising the file, re-runs nothing
(q361: a `why` edit re-ported past --keep-port and rebuilt 1025 modules).
A resume that finds one changed prints `== stale: STEP ...` and re-runs that step and all later ones, so
editing the patches and running `--redo filter_patches` (or just resuming) re-ports; a --redo whose output
is unchanged leaves the later steps alone. Steps also record the skill rules they ran with (the port
rules: oai_port_modules.py, oaiport.py and the compat sources, and the port options, for port; for
filter_patches the same with carve_prep.py's filter-patches code only, not the whole file; LeanInfo.lean
and DeclGraph.lean for graph): after --upgrade across a change to them, that step alone
runs again, like --redo, and its consumers follow only if its output changed (the port's two steps only until
`build` is done: a built port is kept, and `--redo port` takes the new rules; graph only while a step
that loads the graph is still to run: it re-warms the LeanInfo cache, which is keyed by LeanInfo.lean, with
a warning naming the module count). A re-run `config` that changes config.json re-runs from extdefs
(from graph if a key graph reads changed). Step `config` fails at once if DIR/oai_meta.json is missing or
its `prefixes` do not match the sources and the root module, and `config` and `plan` stop when a Def_ bundle
of the targets declares names that a hand-set `frozen` bundle, a Def_ bundle one imports, or one an
external theorem imports also declares (no file can import both: q228, q236, q240, q245).

`calibrate` reads what `measure` found: an item (not frozen) measured over 1.6 x the budget (an unpublished
bundle over 80 s, BUNDLE_OWN_LIMIT: q172's data bundles of 83-88.6 s timed out on the server's own 300 s) raises
config `time_scale` to scale x (its measured seconds / its planned cost), forgets plan..measure and
runs them again (cached files are not re-measured), at most twice; then it stops and lists the
offenders. A piece (a proof: resubmittable) measured under the learned time limit (default PIECE_CAP, 100 s) never
counts: submit it as is and split only after two real verifier timeouts; one a little over it goes as a time probe. Another item is excused the same way by listing it
(`bundle:NAME`) in pipeline.json `accept_over` (warned when many items import it). It also sums the measured
times over each unpublished bundle's import chain and warns, never stops, over 150 s (a cold verifier worker builds
the chain within the item's 300 s; q154). Nothing is published before it. See p2mlib.carvepipeline.calibration.
A file publish_early froze but never sent stays locked; pipeline.json `thaw` (out/lib file names) lets gen
regenerate it, e.g. the importers of a bundle split by hand (`carve.py split --only` lists them there itself when
its parts do not form a chain; when they do, the top part keeps the old name and no importer changes; then
`--redo gen`).

Overlap mode (pipeline.json "overlap": true; dbenbenn 2026-10-29, "a slow proof really shouldn't need to block
submitting definition bundles"): measure, calibrate, publish_prep, prose, check_text and dryrun cover the
bundles and statements only; publish_early (with --publish) freezes them (DIR/published/, config `frozen`,
`forced`, `template_forced`, kept in pipeline_state.json `auto_config`) and publishes them from a background
publisher, the systemd user unit carve-pub-<hash> running `split_run.py publish/run_early.json --go` (log
logs/publish_early.log), while measure_pieces, calibrate_pieces and pieces_prep (publish-prep --sync,
prose-template, check-text of the explanations, the full dry run) deal with the pieces; publish releases them
(publish/release.json, for this plan), waits for the background publisher and runs the final split_run. A
failure after publish_early stops the driver at once and leaves the publisher running (--wait says so); a
resumed driver waits for it before its final publish. Slow items: a statement stops, as ever; bundles over the
limit re-plan globally only when many are (a systematic cost-model error) and nothing is published, else each is
split alone (`carve.py split --only`, the rest of the plan kept); a slow piece (measured over the limit, after one
re-measure) and a piece the verifier timed out on (publisher state `split`) are split alone (`carve.py
split-piece`: lemmas the piece keeps become new statements; only its files and theirs are generated, every other
item and measurement kept; the new statements are forced, with template prose, in auto_config; then the run goes
on from `names`), once per piece for a local measurement and up to MAX_PIECE_SPLITS times for verifier timeouts,
and a piece still slow stops for a person, first releasing the pieces within budget (q129). A piece whose measured peak
memory (carve_measure rss_mib) is over PIECE_RSS_LIMIT is held back and split alone the same way, at once (q153
2026-11-08: the verifier's workers kill files over about 7 GiB), as is one the verifier killed for memory twice.
Before pieces are measured, whenever the plan changed, every piece not live and not measured within the limits is
re-derived against the current statements (carve.py rekeep: it imports the statements it still proved copies of;
q259, pipeline.json `rekeep`: false turns it off). Pieces are measured --jobs measure_jobs (pipeline.json, default 8; lean-cap decides how many run) at a time. --split-piece
NODE[=PARTS] (repeatable or comma-separated; PARTS default 2) splits pieces by hand the same way before the run
resumes (dbenbenn 2026-11-06: q153's four slow pieces got a frozen global re-plan that changed ~2,000 other
pieces and cost a day of measuring). With --publish, measure_pieces streams: batches of STREAM_BATCH pieces, each
batch's fit pieces released at once (publish/release.json `open`; the background publisher waits for more while
it is), the pieces bundles or held statements wait for first. Without --publish the pieces are measured all the
same and nothing is posted. With --publish, measure streams too (dbenbenn 2026-11-07, "we could catch problems
earlier"): the bundles and statements are measured in batches in publish order; once STREAM_SAMPLE bundles are
measured, publish_prep, prose and check_text run (they read only the generated files), and after each batch every
bundle and statement measured within the limits (calibration's; the import limit only with accept_heavy_imports: false)
whose own bundles and statements went before it is frozen as it goes (published/plan.json holds only those;
config `frozen`) and released (publish/release.json `items`) to a streaming publisher, split_run.py
publish/run_stream.json --go, which holds every bundle and statement not listed. A systematic overrun while
nothing is published releases nothing, so calibrate can still re-plan; a slow item stays back with its importers
for calibrate to split alone; publish_early then releases everything (`items`: "all"). Statements a later split
adds wait for their pieces as before. --no-stream-bundles (pipeline.json "stream_bundles": false) turns it off.
After any re-plan of a published carve: `plan` (and publish_prep, pieces_prep, for a re-plan by hand) compares
the plan with publish/plan.json and stops when a live piece is re-shaped into new statements only live pieces
would import (Open orphans: a live piece is never sent again without publish/comparisons/<slug>.md), and notes a
re-shaped live piece otherwise; and publish_early holds the statements new since published/plan.json until
measure_pieces has measured their pieces (the CoeT check), then starts the publisher itself (q160: 3 of a
re-plan's 14 new statements failed that check after they were live).

pipeline.json `bundle_rss_limit` (MiB; not set by default): an unpublished bundle whose measured peak is over it, or has
no memory figure, is never published: the streaming measure holds it and what imports it, and calibrate, publish_early
and publish stop. `accept_bundle_rss` ["bundle:NAME"] excuses one. Without the setting a bundle over 9,200 MiB only gets a
warning. Set it from the start: a bundle already frozen is not judged. A `split_run.py --go` started by hand passes no gate.

Rows added to config `patches` after `gen` go straight into the generated files (p2mlib.patchout), without loading the
graph or generating again; a row changed or removed generates every file. `--redo gen` with new rows does the same
(it is asked for once publishing has begun); delete DIR/work/gen_base.json first for a full generation.

Extending a carve that is still publishing (q900 on q895): `config_set` gets the parent's `frozen` bundles and `stated`
leaves, and `parents`: [{"plan": the parent's plan.json, "state": the parent's publish/run_state.json}]. The publisher
then never sends an item of the parent's plan; it counts as live once the parent's state says so, and what imports it
waits until then (p2mlib.splitrun).

Long runs: --detach starts the same run as its own systemd user unit (carve-<hash>, output appended to
DIR/logs/driver.log) and returns at once; --wait [MINUTES] (default 100) then blocks until that run
ends, printing its log's tail and exiting with its status, or exits 4 after MINUTES with the step it is
on. Each detached run carries an id (`== detached TIME run ID`) and only its own `== driver exit N run ID`
ends the wait, never while the unit is still active; --wait says which run it reports, and when that run
had already ended before it started. A timed-out --wait on a run older than 1.5 waits also prints a
ready-to-run tools/handoff command for this carve: re-arming costs a full context re-read per wake (q172,
q249), so hand a wait off unless you will act on the run within the next wait. --detach refuses (exit 3) at once, naming the holder's pid and
command line, when a driver (a foreground one too) already holds the carve or the unit is still active. Arm --wait, not the driver, in a Bash background command: the harness kills a background command
at 2 h, which killed many drivers mid-build or mid-graph (oaiq-033..049); a killed wait costs nothing,
so re-arm it.

Monitoring page: the driver publishes the section `carve-<hash>` (the unit's hash) of the machine's monitoring
page (monitor skill) and keeps it current from a daemon thread (p2mlib.carvemonitor): the current step, the
steps done, modules built, items measured of planned, items live of the plan, the driver's, publisher's and
Lean processes; done or failed with the stopping reason when it ends. Without the monitor skill it does nothing.

The driver re-executes itself from a read-only snapshot of the skill (p2mlib.snapshot) and calls
every sub-tool from that snapshot, so editing or pushing the live skill never affects a running
carve. The snapshot sha is recorded in the state file; a resume reuses it. --upgrade moves a resumed
carve to the current HEAD; --snapshot REV picks a revision; --allow-dirty snapshots an uncommitted
skills tree. Exit 3: another driver already runs this carve. Never write a job-dir driver script:
to change a tool, change the skill (tests first), push, and new runs pick it up.

--keep-port keeps the port as it is across changes to the skill's port rules also before `build` is done (a
built port is kept anyway), on this and every later run, until an explicit
`--redo port`, `--redo filter_patches` or a --from at or before port (pipeline_state.json `keep_port`).

Publishing began (pipeline_state.json `publishing_started`, set the first time publish or publish_early runs
or publish/run_state.json or config `frozen` is seen, and kept: a frozen re-plan drops publish_early's
record): from then on a port-rule change keeps the port, publish_prep syncs publish/ instead of rebuilding
it, calibrate never re-plans globally, and a changed input from outside (an edited patches file, a port
folder rewritten under the carve) stops the run until an explicit --redo of that step.
--forget-publishing clears it, refused while any of that evidence remains.

The port folder WORKSPACE/Solutions/FOLDER lies outside the carve dir, so it has an owner: its file
.carve_owner.json names the carve directory (and its pipeline_state.json `carve_id`). A run whose folder
belongs to another carve directory, or whose config.json `out`/`work` lie in another carve or `src` is not
the run's workspace, is refused
before any step (2026-10-29: a `cp -a` rehearsal copy of oaiq-081 on the shared workspace re-ported the live
carve's folder): a copy needs its own workspace (P2M_WORKSPACE) or another folder. A folder without an owner
file is adopted by the carve whose recorded port hash it holds (and whose port log names no other carve),
claimed by a carve that never ported, and else waits for --claim-folder, which also takes a folder over
from another carve deliberately. A carve moved to another directory keeps its folder."""
import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from p2mlib import carvepipeline as C, runlock, snapshot


def parse(argv):
    ap = argparse.ArgumentParser(prog='carve_pipeline.py', usage=__doc__.split('\n\n')[0].replace('usage: ', ''))
    ap.add_argument('dir')
    ap.add_argument('--folder')
    ap.add_argument('--root-module')
    ap.add_argument('--target', action='append', dest='targets')
    ap.add_argument('--bundle-prefix')
    ap.add_argument('--def', action='append', dest='defs')
    ap.add_argument('--forced', action='append')
    ap.add_argument('--patches')
    ap.add_argument('--compat-imports')
    ap.add_argument('--stdsimplex')
    ap.add_argument('--unif-integrable', choices=('off', 'on'))
    ap.add_argument('--module-privacy', choices=('off', 'on'))
    ap.add_argument('--aux-proofs', choices=('off', 'on'))
    ap.add_argument('--budget', type=float)
    ap.add_argument('--lean-src')
    ap.add_argument('--fetch', action='store_true', default=None)
    ap.add_argument('--commit')
    ap.add_argument('--foreign', action='append')
    ap.add_argument('--meta')
    ap.add_argument('--tags')
    ap.add_argument('--config-set', type=json.loads)
    ap.add_argument('--measure-flag', action='append', dest='measure_flags')
    ap.add_argument('--overlap', action='store_true', default=None)
    ap.add_argument('--no-overlap', action='store_false', dest='overlap')
    ap.add_argument('--no-stream-bundles', action='store_false', dest='stream_bundles', default=None)
    ap.add_argument('--stop-after', choices=C.STEPS)
    ap.add_argument('--from', dest='frm', choices=C.STEPS)
    ap.add_argument('--redo', action='append', choices=C.STEPS, default=[])
    ap.add_argument('--publish', action='store_true')
    ap.add_argument('--upgrade', action='store_true')
    ap.add_argument('--keep-port', action='store_true')
    ap.add_argument('--claim-folder', action='store_true')
    ap.add_argument('--forget-publishing', action='store_true')
    ap.add_argument('--snapshot')
    ap.add_argument('--allow-dirty', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--detach', action='store_true')
    ap.add_argument('--wait', type=float, nargs='?', const=100.0, default=None)
    ap.add_argument('--split-piece', action='append', dest='split_pieces', default=[],
                    metavar='NODE[=PARTS]')
    ap.add_argument('--native', action='store_true', default=None)
    ap.add_argument('--proves', action='append', metavar='LOCAL=PUBLISHED[@ID]')
    ap.add_argument('--times', metavar='TIMES.jsonl')
    a = ap.parse_args(argv)
    a.forced = expand_forced(a.forced)
    # a bare bundle name is its Definitions module (oaiq-042: `lake build Def_X` is no target)
    a.defs = [('Definitions.' + d if d.startswith('Def_') else d) for d in a.defs] if a.defs else a.defs
    # a relative --times names a file from the caller's cwd; the detached driver runs in the carve dir (q807)
    if a.times:
        a.times = os.path.abspath(os.path.expanduser(a.times))
    return a


def absolute_args(argv, a):
    """argv with the --times value replaced by parse()'s absolute path, for the detached run (q807)."""
    out, i = [], 0
    while i < len(argv):
        x = argv[i]
        if x == '--times' and i + 1 < len(argv):
            out += [x, a.times]
            i += 2
            continue
        out.append('--times=' + a.times if x.startswith('--times=') else x)
        i += 1
    return out


def expand_forced(forced):
    """--forced values, a value naming a .json file replaced by the list of names in it (a plan's forced
    entry theorems come as a file: Artin KP's plan A1 forces 19)."""
    out = []
    for f in forced or []:
        if f.endswith('.json'):
            try:
                names = json.load(open(os.path.expanduser(f), encoding='utf-8'))
            except (OSError, ValueError) as e:
                sys.exit('--forced %s: %s' % (f, e))
            if not (isinstance(names, list) and all(isinstance(x, str) for x in names)):
                sys.exit('--forced %s: not a JSON list of theorem names' % f)
            out += names
        else:
            out.append(f)
    return out or forced


ENV_KEEP, ENV_PREFIXES = C.ENV_KEEP, C.ENV_PREFIXES


def unit_name(d):
    return 'carve-' + hashlib.sha1(os.path.realpath(d).encode()).hexdigest()[:10]


def unit_active(unit):
    """Is the systemd user unit running (False without systemd)?"""
    if not shutil.which('systemctl'):
        return False
    return subprocess.run(['systemctl', '--user', 'is-active', '--quiet', unit]).returncode == 0


def detach_command(d, argv, script, env, run_id=None):
    """(unit name, systemd-run command) that runs `script d argv` (minus --detach) as a user unit,
    its output and a final `== driver exit N run RUN_ID` line appended to d/logs/driver.log."""
    unit = unit_name(d)
    log = os.path.join(d, 'logs', 'driver.log')
    inner = ' '.join(shlex.quote(x) for x in [sys.executable, script, d] + [x for x in argv if x != '--detach'])
    tag = ' run %s' % run_id if run_id else ''
    sh = '%s >> %s 2>&1; echo "== driver exit $?%s" >> %s' % (inner, shlex.quote(log), tag, shlex.quote(log))
    sets = ['--setenv=%s=%s' % (k, v) for k, v in sorted(env.items())
            if k in ENV_KEEP or k.startswith(ENV_PREFIXES)]
    return unit, ['systemd-run', '--user', '--unit=' + unit, '--collect', '--quiet', '-p', 'WorkingDirectory=' + d,
                  *sets, '/bin/sh', '-c', sh]


DETACHED = re.compile(r'^== detached (.*?)(?: run (\S+))?$', re.M)


def last_detached(log_text):
    """(match of the last `== detached TIME run ID` line, its run id or None), or (None, None)."""
    m = list(DETACHED.finditer(log_text))
    return (m[-1], m[-1].group(2)) if m else (None, None)


def wait_result(log_text):
    """The exit status of the last detached run in a driver.log, or None while it runs. Only that
    run's own `== driver exit N run ID` line counts (oaiq-084: --wait returned another run's exit 0
    while the unit was in `publish`); a log from before run ids takes any exit line after it."""
    m, rid = last_detached(log_text)
    if not m:
        return None
    pat = r'^== driver exit (\d+) run %s$' % re.escape(rid) if rid else r'^== driver exit (\d+)$'
    found = re.findall(pat, log_text[m.end():], re.M)
    return int(found[-1]) if found else None


def write_detached(d, run_id, argv):
    """logs/detached.json: this --detach run's id and arguments, which carve_resume.py repeats (less the one-shot
    options) when a reboot or power cut stopped the run (q153, 2026-11-09: three power cuts in an afternoon)."""
    path = os.path.join(d, 'logs', 'detached.json')
    with open(path + '.tmp', 'w') as f:
        json.dump({'run_id': run_id, 'argv': list(argv), 'at': time.strftime('%Y-%m-%d %H:%M:%S')}, f, indent=1)
    os.replace(path + '.tmp', path)


def detach(a, argv):
    log = os.path.join(a.dir, 'logs', 'driver.log')
    os.makedirs(os.path.dirname(log), exist_ok=True)
    # refuse here, naming the holder, rather than start a unit that exits 3 into the log (oaiq-084: a
    # foreground driver the harness had backgrounded held the carve for 10 more minutes)
    h = runlock.held_by(runlock.dir_key('pipeline', a.dir))
    if h:
        print('a driver already runs this carve: %s. Wait for it (`--wait`, or for a foreground run its '
              'own end) or stop it (`kill PID`: it stops its children first); nothing was started.'
              % runlock.describe(h), file=sys.stderr)
        return 3
    rest = absolute_args(list(argv), a)
    rest.remove(a.dir_arg)
    run_id = '%s-%d' % (time.strftime('%Y%m%d%H%M%S'), os.getpid())
    unit, cmd = detach_command(a.dir, rest, os.path.abspath(__file__), os.environ, run_id)
    if shutil.which('systemd-run') and unit_active(unit):
        print('unit %s still runs this carve (an earlier --detach); wait with --wait; nothing was started.'
              % unit, file=sys.stderr)
        return 3
    with open(log, 'a') as f:
        f.write('== detached %s run %s\n' % (time.strftime('%Y-%m-%d %H:%M:%S'), run_id))
    write_detached(a.dir, run_id, [x for x in rest if x != '--detach'])
    if shutil.which('systemd-run'):
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode:
            msg = 'systemd-run failed: %s' % (r.stderr or r.stdout).strip()
            with open(log, 'a') as f:                      # close this run, so --wait does not hang
                f.write('%s\n== driver exit 125 run %s\n' % (msg, run_id))
            sys.exit(msg)
        where = 'unit %s' % unit
    else:
        subprocess.Popen(['/bin/sh', '-c', cmd[-1]], cwd=a.dir, start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        where = 'a detached process'
    # with the interpreter: the snapshot copy of this script is not executable (exit 126, q540)
    print('started %s; log %s\nwait with: python3 %s %s --wait [MINUTES]   (exit 4: still running; re-arm)'
          % (where, log, shlex.quote(os.path.abspath(__file__)), shlex.quote(a.dir)))
    return 0


def wait(a):
    log = os.path.join(a.dir, 'logs', 'driver.log')
    end = time.time() + a.wait * 60
    unit, first = unit_name(a.dir), True
    while True:
        text = open(log, encoding='utf-8', errors='replace').read() if os.path.exists(log) else ''
        if '== detached' not in text:
            sys.exit('no detached run recorded in %s (start one with --detach)' % log)
        r = wait_result(text)
        # an active unit has not ended, whatever the log says
        if r is not None and not unit_active(unit):
            m, rid = last_detached(text)
            print('\n'.join(text[m.start():].rstrip().split('\n')[-25:]))
            print('== the run detached %s%s ended with exit %d%s' % (
                m.group(1), ' (run %s)' % rid if rid else '', r,
                '; it had already ended when --wait started' if first else ''))
            publisher_note(a.dir)
            return r
        first = False
        if time.time() >= end:
            sp = os.path.join(a.dir, 'pipeline_state.json')
            st = json.load(open(sp)).get('steps', {}) if os.path.exists(sp) else {}
            steps = mode_steps(a.dir)
            done = [k for k in steps if st.get(k, {}).get('status') in ('done', 'skipped')]
            nxt = next((k for k in steps if k not in done), '?')
            print('still running after %g min: %d steps done, now on %s (log %s). Re-arm --wait.'
                  % (a.wait, len(done), nxt, log))
            nudge = handoff_nudge(a.dir, text, nxt, a.wait)
            if nudge:   # stderr too, and last: agents pipe --wait through `| tail -c N` (q249)
                sys.stdout.flush()
                print(nudge, file=sys.stderr)
            return 4
        time.sleep(15)


HANDOFF = os.path.expanduser('~/claude/claude-private/tools/handoff/handoff.py')


def handoff_nudge(d, log_text, step, wait_min, now=None):
    """On a --wait timeout, a hand-off command once the run has outlived 1.5 waits (so this caller has
    most likely re-armed on it before), else None. Every re-armed wait wakes the agent to re-read its
    whole context: q172 ~$2.80 a wake (2026-11-07), q249 ~$1.10 a wake on a 1,900-module rebuild
    (2026-11-11), each re-arming despite the brief's "Long waits" rule. Said here, where the agent
    reads it on every wake, rather than only in the brief or on the monitor page."""
    m, _ = last_detached(log_text)
    try:
        age = ((now or time.time()) - time.mktime(time.strptime(m.group(1), '%Y-%m-%d %H:%M:%S'))) / 60
    except (AttributeError, ValueError):
        return None
    if age < max(1.5 * wait_min, 60):
        return None
    unit = unit_name(d)
    units = ['--until-inactive %s' % unit]
    progress = ''
    if C.OVERLAP_ONLY[0] in mode_steps(d):
        units.append('--until-inactive %s' % C.publisher_unit(d))
        progress = ' --progress %s' % os.path.join(d, 'publish', 'PROGRESS.log')
    cmd = "python3 %s add %s --brief RECORDS/WRAPUP.md %s --until-log %s '^== driver exit'%s --hold RECORDS --section %s --auto" % (
        HANDOFF if os.path.exists(HANDOFF) else 'handoff.py', os.environ.get('HEADLESS_AGENT_NAME') or 'NAME',
        ' '.join(units), os.path.join(d, 'logs', 'driver.log'), progress, unit)
    return ('== HAND OFF THIS WAIT: run %s, %d h %02d min old, on %s. Each re-armed --wait re-reads your whole '
            'context (~$1-3 a wake). Unless you will act on this run within the next wait: commit your records, '
            'update RESUME.md, write RECORDS/WRAPUP.md for the agent that finishes (your brief\'s "Long waits"), '
            'run this (RECORDS = your records directory) and exit:\n    %s' % (m.group(1), age // 60, age % 60, step, cmd))


def mode_steps(d):
    """The steps of the carve in d: overlap mode's when its pipeline.json says so."""
    try:
        p = json.load(open(os.path.join(d, 'pipeline.json')))
    except (OSError, ValueError):
        p = {}
    return C.steps_for(p)


def publisher_note(d):
    """Say so when the carve's background publisher (overlap mode) outlives the driver."""
    if C.OVERLAP_ONLY[0] not in mode_steps(d):
        return False
    unit = C.publisher_unit(d)
    if unit_active(unit):
        print('== the background publisher (unit %s) still publishes bundles and statements (pieces once '
              'released); progress in %s, output in %s. A resumed driver waits for it before its final publish; '
              'stop it only with `systemctl --user stop %s`.' % (
                  unit, os.path.join(d, 'publish', 'PROGRESS.log'), os.path.join(d, 'logs', 'publish_early.log'), unit))
        return True
    return False


def choose_snapshot(a, state):
    """The snapshot this run uses: the one it is inside, else the recorded one (a resume), else HEAD."""
    here = snapshot.snapshot_root_of(os.path.abspath(__file__))
    rec = (state or {}).get('snapshot')
    if a.snapshot:
        # an explicit revision wins, from anywhere and with or without --upgrade: a large built carve takes
        # a tool fix on a private commit rather than a HEAD whose compat change rebuilds every module (q145)
        return snapshot.snapshot(rev=a.snapshot, allow_dirty=a.allow_dirty)
    if here and a.upgrade:
        # from any snapshot, the old one included (oaiq-034: run through the carve's recorded old
        # snapshot, --upgrade kept it), upgrade means HEAD's; main re-executes into it if it differs
        return snapshot.snapshot(allow_dirty=a.allow_dirty)
    if here:
        if rec and rec['sha'] != os.path.basename(here) and not a.upgrade:
            sys.exit('this carve ran from snapshot %s; running from %s. Use --upgrade to move it.' % (rec['sha'], os.path.basename(here)))
        return here
    if a.snapshot:
        return snapshot.snapshot(rev=a.snapshot, allow_dirty=a.allow_dirty)
    if rec and not a.upgrade:
        if os.path.isdir(rec['path']):
            return rec['path']
        return snapshot.snapshot(rev=rec['sha'].split('-dirty-')[0])
    return snapshot.snapshot(allow_dirty=a.allow_dirty)


def load_params(a):
    path = os.path.join(a.dir, 'pipeline.json')
    old = json.load(open(path)) if os.path.exists(path) else None
    given = {k: getattr(a, k) for k in C.PARAM_KEYS if getattr(a, k, None) not in (None, [])}
    if old is None:
        for need in ('folder', 'root_module', 'targets', 'bundle_prefix'):
            if not given.get(need):
                sys.exit('first run of %s needs --folder, --root-module, --target and --bundle-prefix (see usage)' % a.dir)
        check_native(given)
        # overlap mode is on for every carve created since 2026-10-29 (dbenbenn); a pipeline.json without
        # the key (an older carve) keeps the classic order, so a resumed or upgraded carve never changes mode
        given.setdefault('overlap', True)
        if not given.get('native'):
            given.setdefault('module_privacy', 'on')
            given.setdefault('aux_proofs', 'on')       # all 28 q844 files it touches compile (2026-12-24)
        os.makedirs(a.dir, exist_ok=True)
        json.dump(given, open(path, 'w'), indent=1)
        return given
    # a pipeline.json from before parse() normalized --def keeps the bare name (oaiq-125: oaiq-022's
    # resume reached `lake build Def_AffineBernstein`); normalize it the same way, in the file too
    defs = [('Definitions.' + d if d.startswith('Def_') else d) for d in old.get('defs') or []]
    if defs != (old.get('defs') or []):
        old['defs'] = defs
        json.dump(old, open(path, 'w'), indent=1)
    bad = [k for k, v in given.items() if old.get(k) != v]
    if bad:
        sys.exit('parameters differ from the stored %s: %s (edit that file to change them)' % (path, ', '.join(bad)))
    return old


def check_native(given):
    """Refuse, before anything is stored, parameters that do not fit the mode: a native carve takes none of
    the port's, --proves belongs to a native carve, and its values must parse."""
    from p2mlib import nativecarve
    if not given.get('native'):
        if given.get('proves'):
            sys.exit('--proves needs --native: an openai/math port proves the published statement of its own name')
        if given.get('times'):
            sys.exit('--times needs --native: a port\'s build step times its modules itself')
        return
    bad = ['--' + k.replace('_', '-') for k in C.NATIVE_REFUSED if given.get(k)]
    if bad:
        sys.exit('--native carves a tree already built in the workspace: %s belong%s to the port of an openai/math '
                 'result and cannot be given with it' % (', '.join(bad), 's' if len(bad) == 1 else ''))
    try:
        nativecarve.parse_proves(given.get('proves'))
    except nativecarve.NativeError as e:
        sys.exit(str(e))


def start_monitor(a, p):
    """The carve's monitoring-page section (p2mlib.carvemonitor), kept current from a daemon thread; None
    when the monitor skill is absent or anything about it fails: the section never stops a carve."""
    try:
        from p2mlib import carvemonitor
        return carvemonitor.Reporter(a.dir, go=a.publish, pipeline=p).start()
    except Exception:
        return None


def finish_monitor(mon, state, why):
    if mon is None:
        return
    try:
        if not isinstance(why, str):
            from p2mlib import carvemonitor
            why = carvemonitor.stop_reason(why)
        mon.finish(state, why)
    except Exception:
        pass


def done_reason(a, p):
    if a.stop_after:
        return 'stopped after %s (--stop-after)' % a.stop_after
    if not a.publish:
        return 'all steps done; nothing published (run again with --publish)'
    return 'pipeline ok: published (skill %s)' % p.state.get('snapshot', {}).get('sha', '?')[:12]


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    a = parse(argv)
    a.dir_arg = a.dir
    a.dir = os.path.abspath(os.path.expanduser(a.dir))
    if a.wait is not None:
        return wait(a)
    sp = os.path.join(a.dir, 'pipeline_state.json')
    state = json.load(open(sp)) if os.path.exists(sp) else None
    params = load_params(a)
    if a.detach:
        return detach(a, argv)
    try:
        snap = choose_snapshot(a, state)
    except snapshot.DirtyTree as e:
        sys.exit(str(e))
    here = snapshot.snapshot_root_of(os.path.abspath(__file__))
    if here != snap:
        script = os.path.join(snap, 'prove2me', 'scripts', 'carve_pipeline.py')
        os.execv(sys.executable, [sys.executable, script, *argv])
    if a.list:
        for s in mode_steps(a.dir):
            print(s, (state or {}).get('steps', {}).get(s, {}).get('status', '-'))
        return 0
    C.lock(a.dir)
    p = C.Pipeline(a.dir, dict(params, go=a.publish), snap)
    p.state['snapshot'] = {'sha': os.path.basename(snap), 'path': snap}
    redo_port = [s for s in a.redo if s in C.Pipeline.PORT_STEPS]
    if a.frm and C.STEPS.index(a.frm) <= C.STEPS.index('port'):
        redo_port.append('--from ' + a.frm)
    if a.keep_port and redo_port:
        sys.exit('--keep-port with %s: keep the port or redo it, not both' % ', '.join(redo_port))
    mon = start_monitor(a, p)
    try:
        p.check_ownership(a.claim_folder)          # before any state changes: a refused copy keeps its state
        if a.forget_publishing:
            p.forget_publishing()
        if a.keep_port:
            p.keep_port()
        if redo_port:
            p.clear_keep_port(', '.join(('--redo ' + x if not x.startswith('--') else x) for x in redo_port))
        if a.frm:
            p.invalidate(a.frm)
        p.save()
        if a.split_pieces:
            want = {}
            for x in ','.join(a.split_pieces).split(','):
                n, _, k = x.partition('=')
                want[n] = float(k) if k else 2
            p.split_pieces_locally(want, 'split_piece', '--split-piece %s by hand')
        p.run(stop_after=a.stop_after, only_redo=set(a.redo), claim_folder=a.claim_folder)
    except C.StepFailed as e:
        print(e, file=sys.stderr)
        finish_monitor(mon, 'failed', e)
        if p.overlap():
            publisher_note(a.dir)
        return 1
    except BaseException as e:
        finish_monitor(mon, 'failed', 'driver stopped: %s%s' % (type(e).__name__, ': %s' % e if str(e) else ''))
        raise
    finish_monitor(mon, 'done', done_reason(a, p))
    print('pipeline ok (skill %s)' % os.path.basename(snap))
    return 0


if __name__ == '__main__':
    sys.exit(main())
