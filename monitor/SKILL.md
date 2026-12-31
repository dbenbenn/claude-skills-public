---
name: monitor
description: The machine's monitoring page at http://<hostname>:8765/ (on dbenbenn's agent box bosgame https://bosgame.taila1b358.ts.net/ through tailscale serve; 8765 itself is firewalled there) — system resources (memory, CPU, load, stall pressure, Lean processes) on top, then one section per piece of work in progress. Use whenever you start background or long-running work on the machine (a publisher, a batch of builds or provers, a watcher, anything expected to run more than about 15 minutes or past the end of your turn) so it publishes its progress in its own section; also when asked about the monitoring page, the machine's load or memory, or why the machine feels slow.
---

# The monitoring page

https://bosgame.taila1b358.ts.net/ (on nixos until 2026-11-28) (`tailscale serve` of port 8765 with a Let's Encrypt certificate Tailscale renews; since 2026-10-29 the firewall closes 8765 to other machines, so http://bosgame:8765/ no longer works, while http://localhost:8765/ on the box itself does) is dbenbenn's one place to see what the machine is doing. On top: the whole
machine's memory and CPU (split into four categories, below), load, kernel
stall pressure, every Lean/lake process with its working directory, and a red banner for machine trouble.
Below: **one section per piece of work**, written by whoever runs that work.

It is one process, `monitor.py`, run as a service that starts at boot: since 2026-11-28 on bosgame the
skill's own `monitor.service` as a systemd user unit of `claude` (linked into `~/.config/systemd/user`;
linger starts it without a login), published by `tailscale serve --bg 8765` (claude is Tailscale's
operator there). On nixos until then it was a system unit running as dbenbenn, declared in
`~/nixos-config` (`systemd.services.monitor`). It samples every 30 s, keeps 48 h, and serves the page
itself. No Claude involvement.

**One page per machine, same code** (2026-12-22). A second machine can run it too: https://beelink.taila1b358.ts.net/ shows
beelink's resources and jobs. The page hides the parts a machine has no data for (`monitor.features`: energy needs a Home
Assistant token, quota needs Claude credentials, agents, missions, hand-offs and publishing need their files; HTML elements say
`data-needs="..."`). Work running on beelink gets its card there: `ssh beelink 'python3 ~/.claude/skills/monitor/section.py run ...'`.
After changing this skill, rerun `~/claude/claude-private/tools/beelink/deploy.sh`, which copies it over and restarts it.

## Publishing your work's section

**When:** any background work that dbenbenn might want to watch: it runs unattended, or for more than
about 15 minutes, or past the end of your turn. Set the section up when the work starts, not at
the end.

A section is one JSON file, `~/claude/monitor/sections/<id>.json`. You only report current counts:
the monitor keeps each phase's history and works out the rate, the ETA and a chart.

From a shell, which suits a Claude session updating as it goes. `set` merges into the existing file
and matches phases by name:

```
S=~/.claude/skills/monitor/section.py
python3 $S set artin-l63 --title 'Artin: Lemma 6.3 provers' --owner 'Claude session 9a003216' \
    --phase 'Provers finished=2/6' --process 'prover=python3 .*artin.*prove' --heartbeat 900
python3 $S set artin-l63 --phase 'Provers finished=3/6:running:L3Z_Lower closed'
python3 $S set artin-l63 --alert 'NEEDS A PERSON: Prop 8.2 statement looks false'
python3 $S set artin-l63 --state done --clear-alerts
python3 $S remove artin-l63          # or let it expire: done/failed sections leave after 24 h
python3 $S list
```

From Python, which suits a long-running producer. It writes the whole section each time:

```python
sys.path.insert(0, os.path.expanduser('~/.claude/skills/monitor'))
import section
section.publish('erdos3-v2', title='Erdős 3 v2: publishing to prove2.me', state='running',
                phases=[{'name': 'Bundles', 'done': 241, 'total': 311, 'note': '9 in flight'}],
                alerts=[], processes=[{'label': 'publisher', 'match': r'python3\s+\S*split_run\.py'}],
                owner='Claude session 777b33f5', heartbeat_secs=60)
```

**Fields** (`section.validate` checks them; a bad file is listed under the sections instead of shown):

| field | meaning |
|---|---|
| `title` | the section's heading, also its name in the machine charts |
| `state` | `running`, `waiting`, `paused`, `done` or `failed` |
| `phases` | `[{name, done, total, state?, note?}]`, one progress bar each; pick one to chart by clicking it |
| `alerts` | strings that need a person, shown in red in the section. Only real stops belong here, never routine retries. The top banner is reserved for machine trouble, so it never shows these |
| `processes` | `[{label, match}]`: a Python regex searched in each process's command line. Matching processes are listed under the section (the charts use the categories below, not sections) |
| `owner`, `note`, `links` | who runs it (e.g. the Claude session id, the systemd unit); one line of context; `[{label, url}]` |
| `heartbeat_secs` | how often you update (default 300). A running or waiting section with no update for 3 heartbeats gets a STALE badge, so set it honestly: a Claude session that updates once per turn wants 900 or more |
| `expires_secs` | how long a done or failed section stays (default 86400) |

**A plain long-running process gets a job card** (2026-12-22, `jobs.py`): use this instead of `nohup … &`, a wrapper
script with a heartbeat loop, or a section with a `0/1` phase.

```
python3 $S run disk13-0p45 --title '13 points: closest pair in [0.45,0.47]' --log ../logs/r.err --out ../logs/r.log \
    --counter 'LP calls=lp (\d+) pruned' --total 'LP calls=~950000' --env OMP_NUM_THREADS=8 --env DELTA1=0.47 \
    --env KLP=5 --env DMAX=0.12 --env GDEC=500 --env AUDIT=0.01 -- ./lpt3_v1 13 0.45
python3 $S stop disk13-0p45
```

- It runs as the systemd user unit `job-<id>`, so it **outlives the headless agent or session that started it** (an
  agent's unit kills all its children when it ends: two 13-point runs died that way on 2026-12-22 and their cards
  went on saying "running"). Only PATH and `--env` reach it; it runs in `--cwd` (default: here) at `--nice` 10.
- **Its state is systemd's**, checked every 30 s; no heartbeat, no STALE. The unit's ExecStopPost records the end: done
  (exit 0), STOPPED (`section.py stop`), or failed with the exit code or signal plus an alert. A unit gone without
  that record (power cut) shows as failed, "left no exit record". UNCONFIRMED = systemd could not be asked.
  A unit restarted with `systemctl restart` goes back to running (2026-12-23); prefer `stop` then `run`.
- **Whose failure it is** (dbenbenn 2026-12-23): a failed job started by a headless agent shows as WAITING, without an alert, while
  that agent runs (it reads its own jobs); once the agent ends `done` the alert is kept as superseded; it goes to Needs you only if the agent
  failed, or had already ended when the job failed. So a job alert there always means nobody is on it. systemd does not tell the
  agent that a job failed: an agent has to check its jobs itself.
- The card shows start and running time, cores, memory, the command, who launched it, and the end of the log, so
  **no secrets in the command line or the log**. `--counter` charts a number from the log (last match of group 1, so anchor it:
  a bare `lp (\d+)` also matches `avg lp 823`); a
  percentage and ETA appear only with `--total`, and `~N` marks the total as an estimate. No counter, no chart.
- `--count NAME=REGEX` charts how many log lines match instead. For `oai_build_modules.py`:
  `--count 'Modules=\] (Built|Replayed|OPTION) '`; its `[n/N]` is the module's position, not a count.
- Logs are appended; an earlier run's output is not counted. `set` still changes the title, note, links and alerts.
- Job cards started by an agent are in that agent's group while it is shown, and on the main page while they run.
  Open while the job runs; a job that ended, also one that failed and is left to its running agent, goes into the
  group's collapsed "other sections" line, which counts the failed and stopped ones (2026-12-25).

A running section whose declared `processes` have all been absent for 20 min (at once if it is also STALE) gets a NO PROCESS badge.

**Keeping it current when you are not there.** A Claude session's updates stop when its turn ends.
For work that outlives the turn, write a small producer that reads the work's own state files and
calls `section.publish` every 30–60 s. Run it as a systemd user unit next to the work. The Erdős 3
producer is the model: `~/claude/p2m-standalone/openai-erdos3-split-v2/progress/gen.py` with
`e3v2-gen.service`. Do not start another web server or port: there is one page.

**When the work ends:** set `--state done` (or `failed`, with an alert saying why), stop its
producer unit, and let the section expire.

## Reading it from a shell

`~/claude/monitor/state/status.json` is exactly what the page shows: `alerts`; `system.machine` rows
`{t, total, mem: {group: GiB}, cpu: {group: cores}, load1, swap, swap_total, disk, gpu}` (swap in GiB, recorded since 2026-10-30 and charted as "Swap in use"; `disk` = GiB used on /, since 2026-11-02); `system.psi` rows `[t, cpu some, memory
some, memory full, io some, io full]` (avg10, %); `system.free_gib`, `swap_free_gib`, `swap_total_gib`; `system.lean`; and `sections` with history, rates
and ETAs; `system.disk` = `{now: {used, total, free}, rows, labels, every_secs}` (the Disk card, below). The top banner is for machine trouble only (dbenbenn 2026-10-18): memory full > 5%, I/O full >
20%, CPU some > 50%, less than 4 GiB of memory and swap available together (low free RAM alone is
normal on a box where Lean may fill RAM and spill to swap), less than 20 GiB of disk free (`DISK_LOW_GIB`, since
2026-11-02), and Lean health flags from `lean-health.timer`
and lean-cap's race reports. **The banner and the red favicon show only trouble going on now**
(dbenbenn 2026-10-26): a pressure alert in the current sample; a Lean health flag that the latest check
still reports (checks run every 10 min, so it counts as current for 15); a race while both jobs still run
(`/proc/<pid>/cmdline` still names the module); an OOM kill for its first hour. Everything else from the
last 24 h is `cleared` in status.json (`{what, text, first, last, n}`, newest first), listed in grey under
"Cleared alerts" below the Lean processes. Repeats of one flag (the same text apart from its numbers;
pids kept) less than 25 min apart (10 min for pressure alerts) count as one episode, shown with its worst
reading. Pressure episodes persist across samples in `state/resources.json` (`trouble`). Project alerts
and STALE badges stay in their sections; unreadable section files are listed under the sections
(`problems` in status.json).

## Disk (2026-11-02)

Added after the disk filled on 2026-11-01 and nothing on the page said so (four agents died, the OAI queue
crash-looped for 23 h). The **Disk** card below System resources: a stacked chart of disk in use by category
with its own range (2 / 7 / 30 days; the system charts' range stops at 48 h), and a table of each category's
size and its change over 24 h and 7 days (also the chart's text view). Categories (`monitor.DISK_CATS`,
`disk_scan`): **Lean build output** (every outermost `.lake` under ~/claude except its `packages`), **Lean
libraries and toolchains** (`.lake/packages`, ~/.elan, ~/.cache/mathlib), **agent job scratch** (~/.claude/jobs),
**repos and sources** (~/claude outside `.lake`), **caches, /tmp, transcripts** (the rest of ~/.cache, /tmp,
~/.claude outside jobs); grey **Nix store, swap file and the rest** is what statvfs counts beyond them (the
32 GiB /var/lib/swapfile, /nix, other home dirs). The scan runs hourly in its own thread (`disk_loop`) with
`du -x -B1` and `find` under `ionice -c3 nice -n19` (ionice by its full NixOS path: the system unit's PATH
lacks util-linux); about 15 s and under 2% I/O pressure on this box. Rows `{t, used, total, secs, cats}` in
`state/disk.json`, 30 days. The total and free space come from statvfs every 30 s. The disk-only fifth hue
`--disk-5` is the reference palette's dark yellow step `#c98500` (validated light and dark); `--series-5`'s dark
step is above the dark lightness band and stays as it is for the swap chart.

## Headless agents, quota and logs (no tokens)

The main page has two more cards (their order is in "Page layout" below):

- **Subscription quota**: the 7-day window (last 7 days) as a step chart (the 5-hour window, not reported
  by the agents' records since 2026-10-31, was dropped from the page on 2026-11-05; status.json keeps its
  column), with reset markers (solid = past, dashed = next). **Since 2026-11-27 the source is the subscription
  usage endpoint** (dbenbenn: the page sat at 11% overnight while the app climbed to 26%, since only queue agents
  fed it): `monitor.usage_loop`, a thread, GETs `https://api.anthropic.com/api/oauth/usage` every 5 min
  (`agents.fetch_usage`: Bearer = `claudeAiOauth.accessToken` from `~/.claude/.credentials.json`, header
  `anthropic-beta: oauth-2025-04-20`; unofficial, may change without notice; not inference, so no quota cost) into
  `state/quota_api.json` `{t, windows, error, error_t}`. Its `utilization` is already a percent and `resets_at` ISO
  (rounded to the minute). It never refreshes the token (that rotates the refresh token under Claude Code); an expired
  token, a network failure or a changed reply is recorded as `error` and shown in the card's subtitle. While the last
  good reading is under 15 min old (`API_FRESH`) it is the sample (`status.quota.source = 'api'`); otherwise the
  old fallback below applies (`'transcripts'`). Fallback: the sampler (`agents.update_quota`) reads only the new
  bytes of each `~/claude/headless-agents/*/transcript.jsonl` and takes the `rate_limit_event`
  (`rate_limit_info.unifiedWindows.{five_hour,seven_day}.{utilization,resetsAt}`) from the most recently
  written file. Utilization is a 0..1 fraction there; it is stored and shown as %. The series
  (`state/quota.json`, 7 days) moves with the endpoint, or on the fallback only while some agent is running.
- **Headless agents**: one card per `headless-agents/<name>/`: running first, then agents finished in the
  last 24 h. Name (links to its log), state, model, auth (subscription / API key), start-end, cost so far
  (list price, estimate until the run ends), a cost sparkline (`state/agent_costs.json`, 48 h), the last assistant text
  (`last_text.txt`) and links to its goals on prove2.me (`https://prove2.me/theorems/<id>`) taken from
  `headless-agents/queue/registry.json` (batch `name` -> `modules` -> `groups[module].goals/ids`; no lookup file
  needed). **Phases**: a bar of ten stages (fetch, port, build, graph, plan, gen, measure, prose, check,
  publish; each covers the `carve_pipeline.py` steps listed in `agents.STAGES`), current one outlined, failed
  red, plus items live/total from `run_state.json`. Carve dirs are found at `~/.claude/jobs/<agent>/**/` (depth 3)
  and `~/claude/p2m-standalone/openai-ports/<agent>/`; a queue retry also shows the carves of the earlier batches on
  its modules (registry `batches`), labelled `<earlier>/<dir>` in italics, since it resumes them (`agents.earlier_batches`;
  q141-boltzmann-retry showed "setting up" for hours while resuming `oaiq-080/bz`); no state yet shows "setting up"
  (queue agents only).
- **Queue overview** at the top of the agents card: tiles for new groups waiting, retries waiting (with retry slots
  busy), batches running, groups that need a person (attempted-open with the retry spent, no notes, or on `no_retry`;
  amber when any) and groups proved, plus expandable lists. Read from `headless-agents/queue/overview.json`, which the
  queue supervisor (`claude-private/tools/oai-queue/queue.py`, `write_overview`) rewrites every tick; `/agents.json`
  passes it through as `queue`.
- **Carve sections** `carve-<hash>` (the hash of the driver's unit `carve-<hash>`): written by the carve driver itself
  (`prove2me/p2mlib/carvemonitor.py`, a daemon thread of `carve_pipeline.py`, every 60 s and at each step boundary;
  `split_run.py --go` keeps the counts current while a background publisher outlives its driver). Phases: Steps,
  Build (modules), a running step's LeanInfo modules, Measure (items of the plan), Publish (live of the plan);
  done or failed with the stopping reason at the end. Carves on a skill snapshot from before 2026-10-30 have none
  until resumed with `--upgrade`.
- **Log viewer** `/page/agent.html?name=<agent>`: transcript.jsonl as readable events (assistant text, tool calls
  with command/description, results cut to 4 lines with expand, clock times in CEST), newest at the bottom,
  polls every 3 s from the byte offset it has, filters All / Text / Tools / Errors plus a search box, "Load
  earlier events" for the head of long transcripts.

**Superseded queue batches (2026-11-11).** A section of a queue batch that the queue's `overview.json` lists under
`superseded` (relaunched as a newer batch, goals proved since, retry waiting, or handed off) loses its alerts: they
move to `warnings`, shown amber under "Superseded: <why>" with links to the newer batch's section and log, and the
section leaves Needs you (`monitor.queue_batch`, `load_sections(..., superseded)`). The batch is found from the
section id (`<batch>`, `headless-<batch>`), an owner `queue worker <batch>`, or a worker-log link.

**agents.json speed** (2026-12-20): `agents_json` summarizes every agent dir cheaply (`summarize(..., full=False)`) and computes goals and phases (the carve-dir globbing) only for the running and recent ones it shows; with ~1,100 hidden finished agents the full pass took 5-16 s and held up the one-agent page.

**Compression** (2026-12-20): responses of 1 KiB or more go out gzipped (level 5) when the browser accepts it (`gzipped`; status.json's compressed copy is kept between samples). dbenbenn saw the glance charts take ~10 s to appear: status.json (~2 MB) shared the Tailscale link with energy.json (~16 MB); now ~0.25 and ~0.45 MB.

**Routes** (all in `monitor.py`; page files under `www/` are read per request, so page changes need no restart):
`/` and `/page/<name>.html` (= `www/<name>.html`), any other `www/` path with extension .js .css .html .svg .png
.ico (plain path segments only, nothing resolving outside `www/`), `/status.json` (now with `quota.series` rows
`[t, 5h %, 5h resetsAt, 7d %, 7d resetsAt]`), `/agents.json` (running / recent / hidden; cached 5 s) and
`/missions.json`, `/handoffs.json`, `/publish-jobs.json`, `POST /request` (below), `/agent/<name>/<file>[?from=N&max=M]` where file is one of transcript.jsonl, state.json, usage.json, meta.json,
brief.md. The agent route is read-only: the name must be a plain directory name that is not a symlink, the file
must resolve inside that directory, responses are capped at 512 KiB. For transcripts `from` is a byte offset
(negative = from the end) and the reply holds whole lines only, with `X-Start`, `X-End`, `X-Size` headers: poll
again from `X-End`. Code: `agents.py` (summary, phases, safe paths, quota); tests `test_agents.py`,
`test_server.py`.

## Page layout (2026-11-05)

dbenbenn watches the load and quota but scrolled past the charts to reach the agents and "need a
person", so the page reads top-down by what wants attention (`www/glance.js`, `www/glance.css`):

1. **Glance charts** (redesigned 2026-11-11; dbenbenn: the sparklines were "too small and simplified to
   be useful"): memory and CPU as half-width stacked charts in the System charts' colours (blue Lean,
   orange queue workers, purple Claude sessions, grey rest), then load, swap and stalls as quarter-width
   line charts, all the last 3 h with labelled time and value axes, plus disk free and the 7-day quota
   as compact tiles. Each chart's title line has the current value; the key under it gives each series'
   value, at the cursor while hovering (cursor synced across the glance charts, key `glance`) or the
   latest sample. Amber or red at the banner's thresholds (disk amber below 40 GiB free, where the OAI
   queue stops); each title links to its detailed chart. Grid 4 columns, 2 below 820 px, 1 below 480 px.
   The charts are built once and fed new data; a new width, theme or set of tiles rebuilds them (`gKey`).
   About 390 px tall on a 1366 px laptop. Headless Chrome cannot lay out narrower than 500 px, so a
   390 px screenshot shows charts overflowing: check phones at 500.
   **Since 2026-12-08 (dbenbenn, for space):** two rows of three (`.glance.g3`, one column below 820 px): Memory
   (stacked, with swap as a dashed line over it; `gStacked(..., line)`), CPU (load in its subtitle) and the 7-day
   quota; then the electricity row from energy.js: price, home power, battery stored. The load, swap and disk mini
   tiles and the stalls chart are gone from the main page (all on the System page); a disk under 40 GiB free is now
   a Needs-you row instead of an amber tile.
2. **Needs you**: one list of everything waiting for a person: missions waiting on him or ready to
   start, section alerts (with the section's state when not running), STALE sections, unreadable
   section files, the OAI queue's need-a-person groups, the inboxes, and (since 2026-12-12) **Home Assistant not answering** for over 10 min (`energy.ha_health`, status.json `ha` {ok_t, error, down_since}; HA's own failure alerts cannot fire while it is down), and **10 or more lights unavailable** for 5 min while HA answers (`note_lights`, `ha.lights_down_since` + `ha.lights`; catches a dead Zigbee coordinator: 2026-12-12 20:18 the box's USB controller died and 49 of 54 lights sat unavailable for 2 h unnoticed). Both HA rows also **push to David's phone via ntfy.sh** when they start and clear (`energy.ha_push`, from a thread after each status save; topic name in `~/.config/monitor/ntfy-topic`, 0600, random since ntfy.sh topics are public to whoever knows them; no file = no pushes; `state/ha_push.json` stops repeats across restarts). **Any section can push its alerts too** (2026-12-21): `section.py set <id> --push` (or `publish(..., push=True)`; `--no-push` ends it) sends one push per new alert (`energy.alert_push`, `state/alert_push.json`), naming only the section id because ntfy.sh is a third party. Opt-in: use it when dbenbenn asks to be told, not by default (which had their own box
   above the nav before). "Nothing needs you right now" when empty.
3. **Missions in flight** (below).
4. **Hand-offs** (below): long waits a headless agent handed over before exiting.
5. **Headless agents**: queue tiles (the need-a-person tile links to Needs you), the running agents;
   the finished ones fold into a `<details>` whose open state the browser remembers.
6. The work-in-progress sections not under an agent (System resources and Disk are on `/page/system.html`, the
   Quota card is gone, since 2026-12-02).

**Missions in flight.** `GET /missions.json` serves `MONITOR_HOME/missions.json`, written by the mission
tracker (`~/claude/claude-private/tools/mission-tracker`, user unit `mission-tracker.service`; its README
has the steps). The card also counts the mission's statements by status and shows an alert, and a Needs you
row, for any that is Disproved. Each mission is a row of five steps (Submit, publish, After Submit, review, After
approval) with who each waits on, and up to three buttons: **Check now** (the tracker asks prove2.me),
**Submit / Retry submit** on a Draft with items left to publish and every item confirmed (2026-11-28, dbenbenn: a button for
when the site's Submit is flaky; the tracker starts `tools/p2m_submit.py` with the API key as the unit
`p2m-submit-<key>-N`, whose progress is the section `submit-<proposal[:8]>`), and **Start/Retry** a
Claude step (a headless agent). The page asks for confirmation before the last two. Buttons `POST /request`
`{action: check|start|submit, key}` (`submit` only for missions); the monitor only writes the request to `MONITOR_HOME/requests/` and never
runs anything itself. It accepts a request only with the header `X-Monitor-Request: 1` and a JSON
content type (a cross-site form can send neither without a preflight this server never answers), a
body of at most 1 KiB, and an `Origin`, when present, naming this host (`post_request`, tested in
`test_server.py`). The page then polls `/missions.json` until the mission's `pending.rid` matches the
id the POST returned (a phone's clock may differ from the box's).

**Hand-offs** (2026-11-07). `GET /handoffs.json` serves `MONITOR_HOME/handoffs.json`, written by the hand-off
service (`~/claude/claude-private/tools/handoff`, user unit `handoff.service`; its README has the states). An
agent whose remaining work is only waiting (a carve's publisher with days to go) registers the units it waits on
and exits, so no Claude is woken to read a status line (q172 paid ~$2.80 a wake re-caching 336k tokens, ~$67 in
two days). One card per hand-off: state badge, the units and the log line it watches, links to the agents and to
the live `carve-<hash>` section, and **Check now** / **Start wrap-up** (or Retry, or "Send a Claude to look" when
stalled). Its buttons `POST /request` with `kind: "handoff"`, which the monitor writes to
`MONITOR_HOME/handoff-requests/` instead of `requests/` (the mission tracker drops keys it does not know; same
checks as above). Stalled, failed, blocked and ready-but-not-`--auto` hand-offs are listed under Needs you;
done ones move to the Finished page.

**Finished page** `/page/done.html` (2026-11-05, dbenbenn: "move completed tasks into a linked subpage"): the
headless agents that ended in the last 24 h, the done and failed sections (they expire after a day), and the
complete missions. The main page keeps only running agents, sections that are running, waiting or paused, and
missions in progress; the nav's "Finished (N)" and a line under the sections link there. Both pages are the same
script, `www/main.js` (it was inline in index.html) with `www/main.css`, switched by `<body data-view>`; each card
draws only when its element exists. Links between them go through `hrefFor`, and every fetch and asset path is
absolute, since done.html lives under /page/.

**Publishing page** `/page/publishing.html` (2026-11-08, dbenbenn: "a similar page [to prove2.me's
my-submissions] that shows bundles and theorem statements"): every prove2.me publish job, bundles and
statements, pending, failed and published. Tiles (in progress, names still failing, published and failed
in the last 24 h, all time), two per-day bar charts for 30 days (published, stacked statements/bundles;
failed or errored) with a table view, and a list with tabs In progress / Failed / Published, a kind
filter, a search box, and for failures Still failing (one row per name) / Retrying / Fixed / All. Data:
`GET /publish-jobs.json` = `MONITOR_HOME/publish-jobs.json`, written every 2 min by the user unit
`publish-jobs.service` (`~/claude/claude-private/tools/publish-jobs`, whose README has the polling rules
and the fixed/retrying/still-failing definitions). Page code `www/publishing.{html,js,css}`, standalone
(it does not load main.js). Statements link to `https://prove2.me/theorems/<id>`; bundles have no page
on prove2.me.

**Publish slots** (2026-12-16, dbenbenn: no visibility into how much of the publishers' slots we use, after
12 slots turned out to hold back ~228 ready statements; the cap is 48 since): a card at the top of the
Publishing page (`www/publishing-slots.js`, an IIFE beside publishing.js; uPlot). Per carve, two step charts
(bundles+statements, proofs) of in flight (area) against the cap (dashed) and items waiting for a slot
(line), plus one chart of our publish jobs PENDING vs COMPILING on prove2.me; 3 h / 24 h / 48 h. Data:
`GET /publish-slots.json` = `MONITOR_HOME/publish-slots.json`, one row a minute for 48 h, written by the
same publish-jobs poller (`sample_slots`: it finds every `split_run.py --go` in /proc and reads its
`<state>_slots.json`, which split_run writes each pass since prove2me 2026-12-16; a publisher on an older
snapshot has no report, so its in-flight counts come from its state file and "waiting" is unknown).

**Scroll position.** Every redraw (status every 30 s, agents every 15 s, missions every 30 s, a phase click, a
width change) runs inside `keepScroll`: it finds the element at the top of the viewport, the nearest ancestor with
an id (agent cards are `ag-<name>`, missions `m-<key>`, sections `sec-<id>`) and the child-index path down to it,
redraws, and scrolls by however far that element moved. Native scroll anchoring is off (`overflow-anchor: none`)
so the two never correct twice. Before this (2026-11-05), a card above the reader that changed height made the
page jump, and phones, which fire `resize` when the address bar hides, redrew every chart while scrolling;
resize now redraws only on a real width change.

**A carve's goals** (2026-11-17; dbenbenn could not tell which carve was for which goal): `monitor.step` adds
`goals: [{name, id, url}]` to every `carve-*` section (`agents.carve_goals`): the carve dir from the driver's title,
the targets from its `pipeline.json` (else `config.json`), the ids from the queue registry's `groups[*].ids`, else
from the carve's `publish/run_state.json` (`piece:<name>`.id, for a carve outside the queue that published its goal
itself). The card's meta line starts "goal <name>" linking to `https://prove2.me/theorems/<id>`; targets without an
id (a local check) are not shown.

**A carve's agent, its failed step's log, alert ages** (2026-12-02; dbenbenn followed a Needs-you link to a
failed carve and could not tell its age, reach it, or find the "41 problems"). `agents.carve_dirs` also looks in
`~/claude/p2m-standalone/missions/<agent>/` (mission agents carve there; q610's card had listed none). Every
`carve-*` section gets `agent` `{name, state, ended}` (`agents.carve_agent`: `<jobs|ports|missions>/<agent>/...`
with a `headless-agents/<agent>/state.json`), shown as "run by <agent> (done 04:15 CET)" linking its log; a failed
one gets `step_log` from its "stopped at <step>" note, served read-only by `/carvelog/<section id>/<step>` (the tail
of `logs/<step>.log` in the carve dir the section's title names, under ~/claude or ~/.claude/jobs). A failed carve
whose agent then ended `done` is superseded like a queue batch (`superseded.agent`): its alert moves to warnings
and leaves Needs you; an agent that ended failed keeps the alert. Each alert's first sighting is kept in
`state/alerts_seen.json`; `alert_since` = that or the section's last update, whichever is earlier, shown as
"· 21 min ago" in Needs you. Agent-card carve labels link to their section. Both pages jump to `#anchor` once
the target is drawn (`jumpToHash` in main.js; the browser's own jump came before the cards existed).

**Agent groups, System page, glance row 2** (2026-12-02; dbenbenn: an agent's card, its useless bookkeeping
sections and its carve, the useful one, were far apart). On the main and Finished pages each shown headless agent
(running / finished) is a group in the agents card (`agents.js` `agentGroup`, kept across refreshes): the agent
card, then `.agsecs` with its live carve sections and any of its sections with an alert or STALE, then `.agfold`, a
`<details>` (open state remembered per agent) with its other sections, summarized on one line. Ownership
(`main.js` `sectionOwner`): a carve listed on its card or whose `agent` it is; the sections `<agent>`,
`headless-<agent>`, or owned by `queue worker <agent>`. `drawSections` places every card (the rest stay under
"Work in progress"); `secOnMain` decides the page (live, or belonging to a running agent) and every cross-page link
uses it. A section chart defaults to the last running phase (Build (modules), not Steps). The System resources
card is on its own page, `/page/system.html` (`data-view="system"`, main.js only); the glance chart titles link
there. Glance row 2 (8-column grid): load, swap and disk as stacked mini tiles with 3 h sparklines, the stalls
chart, and the 7-day quota as a wide chart (`quotaChart(..., small)`) with its reset markers. Since 2026-12-04 (dbenbenn) the quota chart shares the glance cursor (sync key `glance`, matched by time, so
hovering a 3 h chart marks that moment on the quota chart and the reverse) and has a key line with the time and the value in force
then (`agents.js` `quotaKey`; "—" right of now, where the chart runs on to the next reset).
Since 2026-12-27 (dbenbenn) it also draws a **pace line**: dashed, `--series-2`, even use over each window (0% as it opens, 100% at
its reset), with its value at the cursor (or now) in the key, so the 7-day line above the dashes means use is ahead of pace.

Later on 2026-12-02 (dbenbenn): the Quota card is gone (the glance chart replaced it; its source and any endpoint
error are the glance tile's tooltip), the Disk card moved to the System page (now "System and disk"; the glance
Disk tile links `/page/system.html#t-disk`), and "on its own ↗" sits on each agent card, opening
`/page/section.html?agent=<name>` (main.js `GROUP`: that agent's group alone, quiet like the one-section page);
cards inside a group lose their own link, loose sections keep it. `jumpToHash` waits for the status (and, where
there is an agents card, agents.json) and treats scrolling as the reader's only after the load event, so the
browser's own early jump to a static anchor does not cancel it.

The one-agent page also embeds the agent's log as the group's last card (2026-12-02, dbenbenn: one page to keep
an eye on a group): `/page/agent.html?name=<agent>&embed=1` in an iframe (embed mode hides the page's own header;
the filter bar and the follow-the-bottom scroll stay inside the frame), height draggable and remembered
(`monitor.logHeight`), with a "full page ↗" link. Not on the main page (every agent's log polling every 3 s).

**Card types** (2026-12-22, dbenbenn: easier skimming): the icon in a card's upper-right corner, by who writes the
state, so how far to trust "running"; a legend is at the foot of the main and Finished pages. `section.kind_of`
decides: **agent** (`headless-*` and the agents' own cards), **carve** (`carve-*`), **job** (`section.py run`),
**script** (`section.publish`, or `set --kind script` from a shell script), **report** (`section.py set` by hand). A
new type needs an entry in `KINDS` in both section.py and main.js.

**Cards stay with their creator** (2026-12-22, dbenbenn): `section.py` records the headless agent that created a card
(`by`; also through a job it started) and the last writer (`last_by`), and the card is drawn in that agent's group
while the agent is shown. No flag needed.

**Reports left behind** (2026-12-22): a stale report card whose agent and last writer have ended (without an agent: no
update for a day) moves to the Finished page as LEFT BEHIND, linking the hand-off, carve or agent that took over
(`monitor.retire`); a card with an alert or a live process stays. The file is untouched, so a new write brings it
back. **Do not leave a report card to record a wait**: set it done and put the wait in a hand-off or the queue, which
check it.

**Old notes, silent agents** (2026-12-22, `monitor.judge_agents`): a report card past its heartbeat whose agent is
running and whose log moves is not STALE and not in Needs you; its meta line gives the note's age and the agent's last
activity. A running agent with nothing in its transcript for 2.5 h is SILENT and in Needs you (healthy waits end at
2.0 h, the limit on a background command).

**Carves by goal** (2026-12-22, `agents.goal_agent`): a carve dir not named after its queue agent is matched by its
pipeline.json targets, if its state changed while that agent ran. A failed carve whose agent is still running shows as
waiting on that agent, without its alert.

**Proof queue** (2026-12-22, dbenbenn): the `oai-queue` section has no card on the main page, only the line under the
Headless agents tiles (`agents.js queueLine`: running, why nothing more starts, goals proved); the line and any Needs
you row link to its card at `/page/section.html?id=oai-queue`.

**What started an agent** (2026-12-22, dbenbenn): a tag on its card, BY QUEUE, HAND-OFF, MISSION (the tracker), AGENT,
SESSION, SCRIPT (another unit) or SHELL, from `by` in its meta.json, which `headless-agent/run.sh` writes. No tag: an
agent older than that whose starter the records do not show.

**Section ids** (2026-12-22, dbenbenn: ^F for an id named in a hand-off found nothing): every section card's meta line
starts with its id, on every page.

**One section on its own** (2026-11-17; dbenbenn keeps one carve's card open on a second monitor, and any change
elsewhere drew the eye): `/page/section.html?id=<section id>`, linked as "on its own ↗" in every section heading.
Same `main.js` (`data-view="section"`): only that card, no ticking "Updated" line and no "updated N ago" (a
stopped producer still shows STALE), the Running now table folded into a `<details>` (open state remembered),
the charted phase remembered per section. On every page a section card is built once and updated in place
(`drawSections`, `setSlot`): each slot's HTML is replaced only when it differs, and the progress chart gets
`setData` instead of being rebuilt (rebuilt only for a new phase, total, width or theme). So on that page a
refresh changes only the counts, bars, rate/ETA and the chart as the work moves (checked by diffing screenshots
35 s apart). `keepScroll` also corrects a second time in `requestAnimationFrame`: uPlot sizes a new chart in a
microtask, after the synchronous measurement, which is why the main page still jumped after 2026-11-05.

**Retries and their carves** (2026-11-05, after q172 MUB confused dbenbenn: "two seemingly unrelated names"). A
retry batch resumes an earlier batch's carve, whose section the driver titles after the job dir's batch. So the
page: titles every `carve-*` section "Carve of <module>" and says which running agent works on it (the agent card
that lists that section id) and which batch started it, relabelling "worker log" as that batch's log (`carveView`
in main.js); on an agent card shows only the carve rows whose section is live, folding the rest (backups such as
`before_regen`, older carves of the module) into one grey "idle" line; counts items live from the section's
Publish phase (the whole plan; run_state.json lists only what was ever queued, so q172 read "154 / 157" at 623 of
6,338); greys a stage still recorded as running after the current one (a stop cut it off); and the items-live
sparkline's tooltip says "unchanged since …" when the count has stood still for half an hour. In the carve monitor
(prove2me `p2mlib/carvemonitor.py`; a running driver keeps its snapshot's version until it restarts): a running
`gen` gets a "Gen (files written)" phase (the .lean files under out/ written since the step started, of the plan's
items), Publish is `waiting` ("paused while <step> runs") when no publisher runs and the driver is not on a publish
step, and a measure step recorded as running but later than the current step is `waiting` ("interrupted").

**Stacked-chart legends** read `u._raw`, which `upsert` (and the disk chart) refresh along with the data:
a reused chart's legend otherwise kept the values of the page's first load (2026-11-05: a tab open
since the morning showed queue workers at 1.2 GiB beside an 18 GiB band).

## GPU (2026-12-20)

dbenbenn asked for a GPU usage graph on the System page. bosgame's GPU is the AMD APU (amdgpu, the first
`/sys/class/drm/card*/device` with `gpu_busy_percent`; `monitor.gpu_dev`). `gpu_busy_percent` is an instantaneous
reading, so the `gpu_loop` thread reads it every second and each 30 s sample takes the mean and the peak since the
last one (`gpu_take`). Machine rows gain `gpu: {busy, busy_max, mem, mem_total}` (%, %, GiB; memory = VRAM carve-out +
GTT, the system RAM mapped for the GPU, so it overlaps the Memory chart). The System page has two charts, "GPU busy"
(mean and 1 s peak, 0-100%) and "GPU memory in use". No GPU = no field, no thread.

## Network (2026-12-31)

dbenbenn asked for a network-health graph after bosgame's Wi-Fi dropped to 8.6 Mbit/s and nothing on record said since
when. `net.py`: a thread pings the default gateway and 1.1.1.1 every 5 s; each 30 s sample (`net.take`) adds `net` to the
machine row: `{dev, router, inet: {ms (median), max, loss %}, rx, tx (Mbit/s used), signal (dBm), freq, rx_link, tx_link
(Mbit/s)}`; the Wi-Fi fields only when the default interface is Wi-Fi (`iw dev X link`). Router slow = our Wi-Fi or LAN;
router fine but internet slow = the provider. No speed test, which would load the link. Main page: a fourth glance tile,
"Network ping" (four columns, `.glance.g4`; two below 1100 px; three on a machine without the quota tile), amber when the
last 5 min to the router averaged 80 ms or 5% loss, red at 50% loss. System page: ping, traffic, Wi-Fi signal, link speed
(the last two hidden when wired). It never fires the top banner.

## Electricity (2026-12-08)

dbenbenn: "the quarter-hour electricity price" and "our electricity usage" (Enphase solar and batteries, new).
`energy.py`, a thread of the monitor (`price_loop`, every 10 min), keeps the Dutch day-ahead prices (EPEX NL, 15-min
since 2025-10-01) in `state/prices.json` by local day, 40 days: from Frank Energie's public GraphQL
(`marketPrices(date, resolution: PT15M)`, no key; `marketPrice` matched EnergyZero's API to the cent), each quarter
`[t, market, vat, markup, tax]` in EUR/kWh. A day is fetched until it is there and never again (tomorrow from 12:45
local), history 4 days a loop. `/energy.json` serves `{prices: {rows, t, error, source}, usage}`. Page code
`www/energy.js` (an IIFE, safe beside main.js): a third glance row on the main page (price chart today+tomorrow with
a dashed now line, stepped; "with tax" = market + 21% VAT + energy tax incl. VAT, no supplier markup) and
`/page/energy.html` (2 d / 7 d / 30 d, a per-day table). Tests `tests/test_energy.py`.

**Usage** comes from the household's Home Assistant, which already polls the Enphase gateway every minute: the
`usage_loop` thread GETs `/api/states` once a minute (only ever GET: a non-admin HA token can still call services) at
`HA_URL`, the HA box's LAN address on port 80 by its local name `homeassistant.home.arpa` (house AdGuard DNS), as a non-admin "local access only" user (so HA refuses the token over
Tailscale with 401) whose long-lived token is in `~/.config/home-assistant/token` (0600; never in a repo). After a
401 or 403 it stops until the token file changes: HA counts each refusal as a failed login. It keeps `sensor.solar_*`
and `sensor.house_*` in W, kW (as W), % or kWh, minus the per-panel inverters and the Envoy's broken daily/weekly
counters, in `state/usage.json` `{t, error, entities: {id: {name, unit}}, rows: [[t, {id: value}]]}`, 7 days. The page
(energy.js `usage`) finds its series by id pattern: solar (`_current_power_production`, clamped at 0), home use
(`_current_power_consumption`), battery (the sum of `_encharge_<n>_power`, + = discharging) in kW on one chart, and
the energy stored (`_available_battery_energy`, Wh stored as kWh; older rows charge % x `_battery_capacity`) on its
own chart, scaled to the capacity, with the reserve (`_reserve_battery_energy`) in its subtitle; today's kWh from HA's `sensor.house_consumption_today`.
No grid line: the gateway's net figures miss the batteries' grid charging; true import/export needs a P1 reader.

**The HA box's health, off-box** (2026-12-12, carey-claude's ask after HA's box froze at 01:50; leading guess its
DRAM-less NVMe dropping out under APST, and HA's history lives on that disk): `fetch_states` also keeps ten
`sensor.system_monitor_*` entities (`HA_SYS`: I/O and memory pressure some/full 10 s, I/O some 60 s, swap and memory
use %, load 1 min, CPU temperature, uptime stored as the boot epoch with unit 'epoch'), two decimals, in usage.json
like the rest. Rising I/O pressure before a gap points to the disk, memory pressure to memory. Charted on the
System page's **Home Assistant box** card (`www/habox.js`, an IIFE beside main.js; dbenbenn 2026-12-12): answering or
not and up since, outages over 10 min in the last 7 days, and stall pressure, memory/swap, load and CPU temperature
(24 h / 7 d) with the outages shaded red.
Off-box evidence from 12-12: HA's recorder stopped at 01:50:22 but /api/states still served fresh Envoy readings
until 01:53:55 (disk writes stalled first).

**Gaps fill themselves** (2026-12-12, dbenbenn): when a poll succeeds after more than 5 min without readings, `backfill`
asks HA's recorder (`/api/history/period`, GET, the same token) for that stretch and rebuilds minute rows, one gap
per poll; tried gaps go in `gaps_done`, a failed request waits 10 min (a 40x is final). Only minutes HA really
recorded something in the 5 min before are filled: when HA itself was down its history only repeats the value
from before the outage (01:54-09:44 on 12-12 read 340 W and 5% flat while the battery charged to 40%). So
monitor restarts fill from HA; HA outages stay empty here, and the battery planner fills today's quarters from
Enphase's cloud instead (enphase.json in its state, served in /battery.json, drawn on the battery chart).

## Battery plan page (2026-12-11)

dbenbenn: a subpage for Carey (not technical) showing what the home-battery planner is doing and why. The planner
is `~/claude/battery-planner` (private repo dbenbenn/battery-planner; README there), run every 15 min by claude's
user timer `battery-planner.timer`, **dry run** until dbenbenn adds `--live`. It reads the monitor's own
state (prices.json, usage.json) and writes plan.json, tick.json, log.txt to `~/.local/state/battery-planner`
(`MONITOR_BATTERY_DIR` overrides). `energy.battery_json` serves them read-only as `/battery.json` (log tail parsed
into entries); the monitor never talks to Enphase. The planner also keeps the section `battery-planner` current.
`/page/battery.html` + `www/battery.js` (linked from the main and Energy navs): a test-mode/live banner (from
`tick.live`), Right now tiles (battery % from HA, price now with cheap/average/expensive against today's thirds, the
plan's current step), the plan as a full timeline with a plain-words reason per step (derived on the page from the
prices: the block's mean vs the dearest hour in the next 18 h; 87% round trip), the price chart with the plan's
blocks shaded (charge a solid tint, hold diagonal stripes: the faint blue and purple tints were indistinguishable
in dark mode on a phone), the battery level (HA) with the real reserve setting, the plan's target levels dashed and the
plan's expected level dotted (`plan.steps`), the last check in words (tick.json `outcome`, `current`, `target`,
`why`) and the raw log folded.

**The cat** (dbenbenn, same day): an inline-SVG tabby peeks over the Right now card (head and tail behind it at
z-index -1, the card making no stacking context; paws in front). `catMood` sets its mood from the plan's step now:
asleep with floating z's (normal), playing with a ball of yarn (charging), on guard looking around (saving),
head tilted with a "?" (no usable plan); the caption beside "Right now" says what the mood means, a click says
"mrrp". Animations only under `prefers-reduced-motion: no-preference`. The tab icon follows the mood too (`catIcon`: a
bold SVG face as a data URL, one cue per mood: a blue z, a yarn ball, slit eyes, a tilted head with "?"; checked at 16
and 32 px on light and dark tab strips).

## Changing the monitor

The code is `monitor.py` (sampling, sections, history, the HTTP server), `section.py` (producer
library and CLI) and `www/index.html` (the page, read fresh on every request, so page edits need no
restart). Charts use uPlot 1.6.30 (MIT), vendored in `www/vendor/` and served by the monitor itself so
the page needs no internet; range buttons, drag-to-zoom and a synced cursor are wired in the page.
To look at the page headless on NixOS use `google-chrome --headless=new --no-sandbox --disable-gpu --virtual-time-budget=6000 --screenshot=…` against a throwaway instance (`MONITOR_PORT=8799 MONITOR_HOME=/tmp/monhome python3 monitor.py`; kill it afterwards, never the system unit; a page that scrolls itself may screenshot blank, use `--dump-dom` or screenshot the dumped DOM). Python Playwright is installed on bosgame
(nixos-config: `playwright` in python3 plus `playwright-driver.browsers`) and is better for hovers and clicks; a shell that
lacks `PLAYWRIGHT_BROWSERS_PATH` (a session started by a systemd unit) gets it with `. /etc/set-environment`. Node has no
playwright module here. Tests: `cd ~/.claude/skills/monitor && hermetic python3 -m pytest -q tests` (no network, empty home: they can't reach the real ntfy topic).
After changing `monitor.py` the service must restart: `systemctl --user restart monitor` (a user unit of claude on bosgame since 2026-11-28; no sudo needed; until then a system unit on nixos that only dbenbenn
could restart). Commit and push this skill (claude-skills-public) in the same turn.

## Chart categories and inboxes (2026-10-27)

The memory and CPU charts have four fixed categories (`monitor.CATS`; one per section gave about 100
"Headless agent" entries): **Lean** (lean, lake, anything in `lean.slice`), **queue workers** (in the
`oai-queue`, `headless-*` or `carve-*` user units), **Claude sessions** (processes under an interactive
`claude`, or its versioned binary `~/.local/share/claude/versions/X`), and grey **rest of the machine**
(the remainder of what is in use). Memory is per process (Pss_Anon). CPU of Lean and the queue comes from
their cgroups' `cpu.stat` (`cgroup_usage`), which counts processes that already exited: per-process
ticks see only processes alive at two samples, so short Lean compiles were missed (3.66 cores in
`lean.slice` charted as 1.01, the rest as "rest"). History rows from before are folded into the
categories (`fold_row`).

**Inboxes.** `MONITOR_HOME/inboxes.json` lists directories whose files wait for someone:
`[{"label", "dir", "ignore": ["README.md"]}]`. The page shows each one's count, oldest age and file names
under the title (amber when anything waits), each name a link to `/inbox/<n>/<file>` (read-only, plain
names inside that directory, no symlinks). The prove2me lessons inbox is the first.
