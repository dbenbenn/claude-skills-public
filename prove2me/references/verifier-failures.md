# When the verifier says no

Failures of `/verify` and of publish jobs that a local build does not reproduce, each with the
case that taught it. SKILL.md's *Verifier failures* table is the index; this file has the detail.

## A solution must not redeclare the target's name with a different signature

A `/verify` submission is compiled **without** the target in scope; the platform then checks
`solution` against the published statement. So the solution file may not mention the target's
name at all: `theorem solution : type_of% @Target := @Target_dev` gets `CE` "Unknown constant
`Target`" (Erdős 3, 2026-10-16), while `theorem solution : type_of% @Target_dev := @Target_dev`
is accepted. And if your solution file declares that **same full name** with a signature that is
not identical, the verdict is `WA` with

    expected token
    Unknown identifier `<your target's full name>`
    Unknown constant `_check`

— a parse-style error, **with no location**, that looks nothing like a name collision and
survives every local check: the merged file builds clean and the server-shape recheck (re-elaborate
the published `formal_statement`, discharge it with `solution`) passes, because locally nothing
else declares that name.

This bites when a development proves the target under its own name and the solution is assembled
by concatenating modules. An *identical* signature is harmless — one mission had a solution
redeclaring its target's exact name and signature and it was ACCEPTED — so the trap only springs
when the signatures differ, e.g. the module says `{G : Type u}` (a file with `universe u`) while
the published statement says `{G : Type*}`.

**Fix:** give the development's theorem a different name and let `solution` be the only
declaration matching the target. Do not "fix" it by editing the signature to match — the name is
the hazard, and a later edit can reintroduce the mismatch.

**Diagnosing a locationless `WA` generally.** Do not guess at syntax. Bisect with submissions
against targets where a `WA` costs nothing — an already-`Proved` theorem, or one that already has
an accepted sketch — changing exactly one thing at a time:

- same file, *different tail* proving some other theorem → isolates content from target;
- a known-good small solution *plus the suspect import* → isolates the import.

Two such submissions localised the above in minutes after two blind fixes had failed. Rule out
size first from the record: a 102KB solution had been accepted, so a 70KB one is not too big.


## Timeouts, heartbeats and size

**Two publish timeouts, two remedies.** "FAILED: Compilation timed out after 300s" means the item itself is too slow: split it, with pieces of about 60–70 s or less single-threaded locally (a 102 s Erdős 3 bundle failed three times, and its 69 s and 33 s halves passed). "ERROR: Internal error while publishing: Module compilation timed out" means the server is building imported bundles on a cold worker. Until mid-November it grew more frequent the deeper the item sat in a bundle chain; in the GRHLean (⋆) carve (2026-11-28, 380 bundles, chains to 373 bundles and 1.82 GB) 42 bundles hit it once or twice with no correlation to depth. Every one so far has eventually passed on an unchanged retry (Erdős 3, 2026-10-08; GRHLean), so retry it and never split it. One exception (q348, 2026-11-17): a *solution* that gets "Failed to compile solution module: Module compilation timed out after 300s" on every try is too slow itself, in the step that writes its .olean. Two carve pieces took 30 s and 62 s as a plain local compile, 140 s and 135 s with `-o` (`-Dprofiler=true` printed "`.olean serialization took 140s`"), and an accepted control piece 51 s and 88 s. Bisecting the file put the whole cost on the *statements* of lemmas the carve had folded into the pieces (one lemma's type alone, its proof `sorry`, took 92 s to serialize; the target's own statement 8 s), the same huge types that made the verifier's CoeT check fail on them as published statements. Skipping the kernel (`-Ddebug.skipKernelTC=true`) left it unchanged. The remedy was to put each such lemma, with its proof, in a definitions bundle of its own (a bundle has no CoeT check and its own compile budget) and keep only the target's theorem in the piece: 17 s and 24 s with the .olean (p2m-standalone/q348-kk-split-bundles). Bundling the three lemmas together took 123 s to serialize, so one per bundle. `carve_measure.py` compiles pieces as modules and so measured these right (176 s, 191 s); `prune_solution.py --check` did not until 2026-11-17 (`localcheck.as_module`). **Cause, found 2026-12-05 (q685):** not the serializer. Writing an .olean runs the export function of Lean's library-suggestions `symbolFrequency` extension (`Lean/LibrarySuggestions/SymbolFrequency.lean`, toolchain 4.33), which walks the type of every non-internal declaration that was originally a *theorem* (`foldRelevantConstants`) and calls `getFunInfo` on each partial application; `FunInfo.collectDeps` has no memo, so on a large shared type it walks the whole tree (`perf record -e cpu-clock:u`: 57% `collectDeps.visit`, the rest `expr_eq`/`idxOf` inside it). It is not profiled and only runs with `-o`. A q685 type-equality theorem whose statement held two big types took 1,050 s with `-o` and its proof `sorry`, 14 s without that theorem; stated as a Prop-valued `def` (`def h : A = B := by …`) the module took 454 s, of which 409 s was the proof (definitions are not walked). So: a lemma with a huge statement becomes a `def` (or `private`, also skipped as an internal name) instead of moving to its own bundle.

**A heartbeat timeout the local build never shows: replace the `rfl`, do not raise the limit.** Erdős 3 v2 bundle B122 (2026-10-17) failed on the verifier with "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000)" and again at `set_option maxHeartbeats 400000`, on a one-line `rfl` proof that locally passes under 5,000 heartbeats, with every imported bundle on the platform byte-identical to the local files. Reproving it without the deep unfolding (extensionality on the structure, then the definitions' own `@[simp]` coordinate lemmas, then a small `rfl`) published at once. So for a verifier-only heartbeat timeout, rewrite the proof to avoid the reduction; raising `maxHeartbeats` is not a reliable remedy there.

**Reproduce it first, with synchronous elaboration.** The verifier elaborates synchronously. q128 (2026-10-30, Finitistic bundle F039, a `LinearEquiv` literal with `rfl` fields): "(deterministic) timeout at `«abstract nested proofs»`" on the server at 200000 and again at 1000000, while plain local `lean` passed; `lean -j1 -DautoImplicit=false -DElab.async=false` failed exactly as the server did. There `set_option maxHeartbeats 0 in` before the declaration (before its docstring) compiled in about 50 s under the same flag and published, and the flag caught a second such bundle (F028) before sending. So: reproduce under `-DElab.async=false`; a raise that passes there is reliable, one that only passes plain `lean` is a guess. Since 5357ca7 `carve_measure.py` (and `oai_port`'s, `rewire`'s and `prune_solution --check`'s checks) compile with it (`localcheck.VERIFIER_FLAGS`), so such failures show in `measure`; a measure ok recorded before that is measured once more when its carve resumes.

**A structure that times out at `whnf`, in a bundle that is already at `maxHeartbeats 1000000`: profile it before raising or splitting.** oai-tatedivisors `Adic` (2026-12-21) failed at 1000000; uncapped it took 401 s CPU, past the 300 s limit, and one structure cannot be split. `-Dtrace.profiler=true` showed almost all of it as `[Kernel]` time on the declarations Lean generates for a structure (`mk.injEq` worst, then `noConfusion`, `casesOn`, `rec`), each re-checking the same inferred instance (`AddCommGroup` on an `Ext` group). Two changes, neither touching the mathematics, took it to 46 s: name the instance once right after the type (`instance H.addCommGroup … : AddCommGroup (H F i) := inferInstance`), and put `set_option genInjectivity false in` and `set_option genSizeOf false in` before the structure (first `rg` that no proof to be ported names `mk.inj`, `mk.injEq` or `sizeOf_spec`). Compile the *whole chain* under `localcheck.VERIFIER_FLAGS`: two later bundles extending or using the structure failed the same way at 200000, and plain `lake env lean` had passed all three.

**A WA "does not match the target type" that no local check reproduces: look for a raw `Classical.choose (Classical.choose_spec …)` in a hypothesis.** Erdős 3 v2 (2026-10-18): two statements got WA ("failed to synthesize CoeT … timeout at `typeclass` (20000)") for every proof, although locally the solution's type and the target's were `Expr`-equal, every published file was byte-identical and every emulation of the check passed. Private probes (`"private": true` statements, the flag at the **top level** of the `POST /submit-problem` body, `{"problems": [...], "private": true}`: inside a problem it is silently ignored and the statement publishes public, and visibility cannot be PATCHed afterwards, q685 2026-12-14; statements keeping the hypotheses, conclusion `True`, proof `trivial`) bisected it in four rounds of about 15 minutes each: the trigger was two hypotheses whose binder types repeated `Classical.choose (Classical.choose_spec (exists_… m dim))`. Restating them after the colon, with the term named once by `let A := …` (the form the accepted statements used), passed at once. The proofs needed only an `intro` and positional arguments. So: never put a raw choose-of-an-existence-theorem into a binder type; name it with a `let` after the colon. To bisect a verifier-only WA, use private trivial probes rather than guesses. The verifier elaborates the check separately from the solution file, so options set in the solution never reach its message, and the soundness guard refuses metaprogramming.

**Proof submissions time out the same way** ("Verification timed out after 300s"). Measure CPU seconds
under synchronous elaboration, as `prune_solution.py --check` does; parallel wall time hides the cost
(q196: 52 s wall, 126 s CPU). Since late October 77–103 s passed first time and 108–142 s timed out at
least twice (oaiq-078, q159, q196, q209); the 66 s and 81 s timeouts of 2026-10-09/10 predate them. So 100 s became
the limit (dbenbenn 2026-11-08, carvepipeline `PIECE_CAP`). Since 2026-11-29 it is the default of a limit learned from
the verifier outcome log (`verifier_limits.py show --bands`), and the October data is old and unlogged: under the
learned limit, submit as is; a little over it (two 10 s bands, today up to 130 s) submit once as a probe and log the
verdict (`verifier_limits.py record`, printed by `--check`; the carver probes by itself); further over, split into
published cuts before the first submission (dbenbenn 2026-11-29). Briefs set
provers and packagers no time target, and each partly optimized version is submitted as it appears
(dbenbenn, 2026-10-18). Memory is a
separate limit (about 7 GiB peak, `PIECE_RSS_LIMIT`), and `--check` reports both. A file near both lines
is the marginal case (q349: 99 s and 7.3 GiB timed out twice; q321: 95 s and 8 GiB passed on the retry).
After its first timeout, trim before splitting, since a split costs a bundle and statements: profile with
`set_option trace.profiler true` and `trace.profiler.threshold 2000` (plain `profiler` does not name the
declarations; add `-DElab.async=false`, or per-declaration times are wrong, q468), clear `set`/`min`/`max`
equations before `omega` (each one in context multiplies its case splits: q699 12.5 to 6.9 GB), then turn `nlinarith` into `linarith`/`omega` with the product facts given, side goals in
division-heavy contexts into `linarith only [h₁, h₂]` (q290: 25 s off each Part), ascribe the type of a
large anonymous constructor (q349: one `refine` took 30 s), and lift heavy `field_simp; ring` identities
to top-level lemmas (q266: 70 s and 8.3 GiB became 17 s and 6.6 GiB). Peak memory follows how much is
elaborated, not tactic time.

**Retry or split according to how easy the split is** (dbenbenn, 2026-10-08). When the carver can cut an item cleanly into parts that are each much faster, split early, after an own-compile timeout or a slow local check, because a split costs little. Dependency timeouts ("Module compilation timed out") do not depend on the item's own size, so they never justify a split: a 14 s Erdős 3 bundle got four in a row while its 42 s sibling passed first try. When one heavy declaration dominates, or the best cut barely changes the time, keep retrying much longer instead. Never loop re-splitting for a marginal gain: a 76 s bundle that the scheduler kept "splitting" to stay under a 75 s cutoff went through unsplit on a retry.

**Carried-over `local notation` lines cost about 1 s each to elaborate.** A carved bundle that keeps every module section's notations can be dominated by them. Erdős 3 B132 had 166 notations for 36 declarations: 161 s at -j1 and 25 own-compile timeouts, though no declaration took more than 5 s. Dropping the unused notations brought it to 73 s, and it published. Prune unused notations when carving.

**A third failure kind is deterministic:** "FAILED: definition does not compile: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000)" can appear on the server for a declaration that compiles locally (Erdős 3 B025, 2026-10-08). Retrying cannot fix it. Put `set_option maxHeartbeats 1000000 in` before that declaration and resubmit.

**The hard size limit is 1 MiB.** The soundness guard refuses a solution over 1,048,576 bytes before compiling it: "Source too large for token scanner" (FAILED, 2026-10-07, a 1.65 MB port of OpenAI's Kaplansky counterexample). Stripping comments saved only 6%. A larger proof has to be split into published intermediate statements, each proved by its own submission. Until platform 0.14.5 (2026-12-08) a disproof could not import theorems and so could not be split; now it may import Proved ones, so split it like a proof. The Kaplansky disproof went from 1.65 MB to 995 KB by pruning, stripping comments, renaming identifiers to short names, adding `notation` aliases for long Mathlib names, and one global `open scoped Classical`. Tactic `macro`/`syntax` shortcuts are refused by the soundness guard, but `notation` lines pass. 299 KB and 332 KB solutions were accepted.

**The same cap applies to every imported source:** "Source too large for import parser: 1425670 bytes
(max 1048576)" (q361, 2026-11-13) refuses any definition, statement or proof that imports a published
bundle over 1 MiB (`Def_EditApproximation`). Nothing on our side cures it: no retry, no carve, since
everything must import the bundle. Carve `inputs`/`config` refuse such a goal and split_run logs the
verdict as `PLATFORM BLOCK`; take it to the admins.

## A synthetic time probe (q685, 2026-12-14)

To test the per-piece time limit without a real piece: a statement `True`, a solution with
`decide +kernel` lemmas on a structurally recursive `Nat` loop (seven lemmas of 490,000 steps each:
191-213 s CPU locally under `-DElab.async=false`, 5.4 GB peak; a single loop of 4.6M steps instead
took 23 GB and hit the kernel's deterministic timeout), and the target as a **top-level**
`theorem solution : True := trivial` (inside a `namespace` it is `Ns.solution`, a WA "Unknown
identifier `solution`" after the full compile). Verdict: ACCEPTED in 6 min, so pieces near 200 s CPU pass
(the learned `piece_secs` was 160 s); logged with `verifier_limits.py record`. Source:
`~/claude/p2m-standalone/missions/q685-oai-borderprofile-rewrite/tools/tprobe/`.
