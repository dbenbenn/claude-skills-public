# Porting and carving openai/math results

How a ported openai/math proof reaches prove2.me: the single-file route, and when that is too
big or too slow, the carver that splits it into published bundles, statements and pieces. Loaded
from SKILL.md's *Porting an openai/math result* pointer. The sections follow a port's course:
search, the single-file route, the module port and Mathlib drift, the carver, the
`carve_pipeline.py` driver, measuring, slow failures, publishing, after publishing, retrying.

**Timing rule for this whole file:** verifier-failures.md, "Proof submissions time out". The limits are
learned from the verifier outcome log (`verifier_limits.py show --bands`); `PIECE_CAP` (100 s of local CPU
under synchronous elaboration) is only the default. Under the learned limit, submit as is; a little over it
(two 10 s bands) submit once as a *probe* and log the verdict (`prune_solution.py --check` prints the
`verifier_limits.py record` line; the carver does it itself); further over, split before the first submission.
Memory is a separate limit, learned the same way (default `PIECE_RSS_LIMIT`).

OpenAI's Mathlib is d13f23b; ours is 0df444a. The published OAI goals were generated from
openai/math at `adc7f12`.

## Search first

- **Search prove2.me before publishing anything**, for the goal and for each named result
  (`/theorems?theorem_name=`, `/definitions?q=`, by title, and by meaning with the local `fp "…"`:
  SKILL.md, Expansion 2, *Local search*). Someone else's existing statement is
  imported or proved, never published a second time. If the goal overlaps published work or is
  already proved, see "After publishing" (**Overlap with someone else's published work**, **A goal
  someone else has already proved**). Also ask whether a *stronger* Proved result of the same family
  implies the goal in a few lines (read the family's `docs/NNN.md` and its other challenges): q230
  proved two goals from the family's Proved 7/8 zero-free half-plane, with no port.

## The single-file route

- **Use the skill's scripts for every port; never copy them into a job directory**: private copies drift
  from the shared fixes. The text transformations are in `p2mlib.oaiport`.
- **The single-file route comes first.** Fetch the import closure with `oai_fetch.py`. `oai_port.py`
  merges it, drops every declaration of the statement's published bundles by full name, renames
  OpenAI's copy of the target `<name>_oai`, and checks the verifier's form locally with `-j1`.
  `oai_batch.py --dir JOB` does this for many goals; `oai_submit.py --dir JOB` is the submit queue
  (restart-safe: each goal's state is rebuilt from its log). Every route renames the target `_oai`
  because the verifier compiles a solution without its target in scope (verifier-failures.md, "A
  solution must not redeclare the target's name"); without it submissions came back WA.
- **Submit it as it is; don't optimize first.** Under the learned time limit, or within its probe reach,
  submit unchanged (log a probe's verdict). Further over it the timing rule says carve first, but
  `oai_submit.py` still sends such a file once: a file at or over `RETRY_UNDER` (90 s) gets one attempt, a
  faster one an unchanged retry. A port that times out twice is carved.

## The module port

`carve_pipeline.py` runs the module route (see "Running a carve"). This section is what it does
and how to repair it.

- **The steps.** `oai_port_modules.py` writes the modules into `Solutions/FOLDER`, the compatibility
  lemmas in namespace `OAI`; `oai_build_modules.py --elab-log` builds them, rebuilding a module when
  anything it imports changed; `carve_prep.py config` takes `--def` for each published bundle the goal
  imports and `--forced` for each theorem the paper names (each becomes its own published statement); then
  the carver. The port inlines tactic macros across modules; a call it cannot flatten is left with a
  warning (expand those uses by hand), and a recursive one becomes `repeat' (first | …)` without
  backtracking (q222 needed a reorder by patch).
- **One live run per carve.** A second `oai_build_modules.py`, `carve.py` or `carve_measure.py` on a carve
  exits 3 naming the running pid: wait for that run or stop it with a plain `kill PID`, never `kill -9`,
  which leaves its `lake` and `lean` racing the next run over the same `.olean` files.

### Port patches

- **Patches count against the ported text**, not OpenAI's source: the port's rewrites can add a match or
  remove one. Quote the ported text (an `inferInstance` at a `Measure.map` site is a long `first |
  infer_instance | …` line there) and count with `rg -c` in `Solutions/FOLDER`. A patch whose count differs
  fails the step, listing its occurrences per module (`"allow_drop": true` lets one go); so does an `old`
  that starts or ends inside a longer identifier: end it at a delimiter.
- **A patch dropped for too few occurrences prints `why:`**, the rule that now rewrites its site and what
  the port writes there. Drop the patch rather than marking it `allow_drop` blindly; if it carried another
  repair in the same hunk, re-add that as its own entry.
- **Make patches from a diff against a pristine port.** Keep the whole port run with patches `[]`, on the
  current snapshot, as PRISTINE, repair by hand, then `scripts/mkpatches.py PRISTINE REPAIRED OUT.json`
  (`--port-dir` when it cannot find the port): it writes unique, checked patches and merges into an existing
  OUT.json. A line patch whose `old` is also the tail of a more-indented line double-counts: anchor it with
  a leading `\n`. q141's `tools/rebase_edits.py` (save repairs, re-port pristine on a new snapshot, 3-way
  merge, mkpatches, verify) makes mid-repair rule changes cheap.
- **`core_rewrites` is not idempotent** (the argument-dropping rules drop again): never re-run it on
  ported text.
- **When a port rule matches a tactic spelling**, `rg` the port for unspaced and variant spellings
  (q133: `; first|…` escaped the `; first | …` rule).
- **Iterating on drift fixes.** Edit the ported file in `prove2me_workspace/Solutions/FOLDER` and
  compile it alone (`lake env lean FILE`, seconds), with the pipeline's flags (`lean -j1
  -DautoImplicit=false`; a `-j1` build can hit heartbeats an in-place `lake build` does not).
  - After the first failure of a kind, `rg` the whole port for the pattern and patch every site before
    rebuilding (oaiq-089). Within a module read the first error: a failed `def` header drops its `variable`
    binders, so dozens of `Unknown identifier ι` after it are a cascade (q261).
  - Ported and carved `.lean` files under `openai-ports/` are git-ignored: `rg` finds nothing there without
    `--no-ignore` (q895, q900).
  - Batch compat changes before the first full build: a compat change rebuilds everything (oaiq-091).
  - Let the pipeline's `build` build the modules. An in-place build writes neither module times nor the
    LeanInfo cache, so `graph` elaborates every module itself (oaiq-092: about 6 h) and the plan is blind.
    `config` stops when under half the port is timed: then delete `.lake/build/{lib/lean,ir}/Solutions/FOLDER`
    and `--redo build`. An in-place `lake build` of the root can invalidate the pipeline's oleans (q128: a
    70-minute rebuild): build single modules in place instead.
- **After a build failure, skipped importers hide the next errors.** The build reports every failure
  of a round, but after each fix stop the driver (`systemctl --user stop carve-<hash>`) and resume
  rather than waiting for the build to end (oaiq-107).
- **A heartbeat failure in the pipeline's build is not evidence** until plain `lean -DautoImplicit=false`
  reproduces it: LeanInfo elaborates synchronously and spends more. Bundles and pieces are the opposite case:
  the verifier elaborates synchronously too (verifier-failures.md, "Reproduce it first, with synchronous
  elaboration").
- **Heartbeat failures clustered in one module family**, each compiling in seconds with a raise: add
  `set_option maxHeartbeats 1000000 in` per declaration across the whole family at once. Not
  module-wide (carved pieces would not carry it), not one module per round (q145: 450 `Cartan*`
  modules).
- **A `whnf` or kernel deterministic timeout that a raise does not cure in seconds is not a budget
  problem**: raising the limit only traded it for 10–22 GiB (q246, q261). Profile (`trace.profiler`) and
  read the deepest `isDefEq`: usually two instance paths d13f23b unified cheaply (q246:
  `NonUnitalCStarAlgebra` of `M.toStarSubalgebra`; q261: `Algebra ℚ (FractionRing (MvPolynomial ι ℚ))`
  by `DivisionRing.toRatAlgebra` against Ore localization, cured by a high-priority instance pinning
  OpenAI's path), or a `change`/`show` across them (rewrite that step). `#synth` the instance in a
  scratch file to see which path fires. Remedies, best first: when a compat instance opens the second
  path, pipeline.json `hide_instances` for the whole port (q360: `OAI.vonNeumannToStarSubalgebraIsClosed`;
  `attribute [-instance]` per module makes a new diamond at every boundary, and a pin that is a new
  constant still left `rfl` between applied maps timing out); a priority pin, in every module of the chain
  or none (in one module alone it made it slower); per site, `erw` for the `rw`, `rw … at h; exact h`
  for `simpa`, a `show` restating the goal, or a local instance stated at the use (q258, q359). A compat
  instance that a published `Def_*` bundle also declares anonymously meets it in carved pieces the same
  way (q258: `MeasurableSpace (Matrix …)`).

### The compatibility block and shims

- **The compatibility block lives in namespace `OAI`.** Two published bundles still export root names:
  UniversalFInfinity's `OAIQWUFI004` (`ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`) and
  ESB's `OAIQWESB000` (`alias Finset.prod_le_prod₀`). A port that imports either must not declare those
  names again.
- **`--compat-imports narrow`.** `import Mathlib` in Compat leaks instances: Mathlib's `CStarMatrix` (a
  type copy of `Matrix`) breaks `simp only [Matrix.mul_apply]`. `oai_port_modules.py --compat-imports
  narrow` gives Compat only the Mathlib files its lemmas need (`oaiport.COMPAT_NARROW_IMPORTS`); set
  the carve's `collapse_mathlib` to false so carved files keep OpenAI's narrow imports too. A module
  that then misses a name gets its import by a patch.
- **`Convexity.StdSimplex` is handled by a shim, never by hand.** Both port routes apply
  `lean/StdSimplexCompat.lean` (and `StdSimplexTopCompat`, for `toTopHomeo` and `toSSetObjEquiv`) when a
  source mentions `StdSimplex`; `Definitions.Def_OAIStdSimplexCompat` and `Def_OAIStdSimplexTopCompat` are
  the published copies, imported instead once built in the workspace. What stays manual:
  - Code that uses `SimplexCategory.toTop.obj` as a `StdSimplex` (Problem340) needs `--stdsimplex subtype`
    (needs finite index types, has no `ConvexSpace`), passed to both `oai_port_modules.py` and `carve_prep.py
    filter-patches`. Code mixing both uses, or using the structure's fields, needs hand work.
  - A d13f23b `rfl` proof that unfolded through the simplex (oaiq-066's `simplex_face := rfl`) needs `rw
    [TopCat.toSSetObjEquivD_δ_apply]` or the like, since the homeomorphism is not definitional. The `…D`
    lemmas do not fire on `TopCat.of X` with a `.symm` inside.
- **Drift that a second port hits gets one reusable layer** (dbenbenn, 2026-10-24): a shim, an
  automatic port rewrite with tests, and its own standalone bundle where items need it; never
  per-port patches. Diagnose it against our Mathlib first (StdSimplex: 0df444a has the structure).
- **A Mathlib definition that changed shape wants a shadowing shim**, not per-site patches (q141:
  `UnifIntegrable`, `UniformIntegrable`, `UnifTight` at about 260 sites). Write a module under `OAI`
  with d13f23b's shape and its API proved from ours: inside `namespace OAI`, `OAI.X` wins over `open
  MeasureTheory`'s `X`, so bare names need no rewriting. Models: `StdSimplexCompat`, and
  `UnifIntegrableCompat` (opt-in per carve, pipeline.json `"unif_integrable": "on"`;
  each construction site needs one measurability line, and a lemma concluding `UniformIntegrable` from
  `eLpNorm` estimates alone gains a measurability hypothesis).
- **Read d13f23b itself before writing a shim.** A shallow fetch (about a minute, 150 MB) is kept at
  `~/.cache/p2m/mathlib-d13f23b` for every worker (`git init; git fetch --depth 1 origin
  d13f23b723b8a846827a245b89c10fc7d3f11612; git checkout FETCH_HEAD`); it settled every "Unknown
  constant" root of q145.
- **Where a shim or a missing name goes.** In this carve, place it in the lowest module under most of
  its users, not in `compat_4_34.lean` (which rebuilds the whole port), and add an `import` to the few
  users not under it; lemmas with one to three users go into each user (`private theorem` when
  several). A single missing Mathlib name is declared by a port patch in a common ancestor of its users
  (oaiq-107). q145's `anc.py` (records folder) computes the common ancestors and the users not under the
  best host. For later carves, add it to `compat_4_34.lean` with its test.
- **Shims declare their attributes on the declaration** (`@[aesop 50% apply …] theorem …`), never as a
  standalone `attribute […] X` command: the carver repeats a section's standalone command in every file
  keeping a declaration of that section, and aesop refuses a rule registered twice (q141). Shim text
  passes the soundness guard (no `unsafe` token; a test checks every shim).
- **Compat instances are global** (oaiq-122: one made `whnf` time out in three modules). A new one that
  carries data is a `@[reducible] def` made local by a port rule keyed on what the module names. A module
  that built before and times out at `whnf` after an upgrade: bisect the compat instances (`attribute
  [-instance]` in a copy, about 20 s each) and hide the culprit with pipeline.json `hide_instances`.
- **`import all`.** OpenAI reaches Mathlib's *private* declarations with `import all`
  (`…IsGaussianProcess` for `Finset.orderEmbOfFinWithBot`), which a non-`module` file cannot use. Copy
  the private declarations into the module (root names; the private ones are mangled, so nothing
  clashes). An `import all` of OpenAI's own module needs nothing in a carve started since 2026-12-23
  (pipeline.json `module_privacy: on`: the port makes the names public, and prints `PATCH NEEDED` for one
  it cannot). An older carve keeps its port: drop `private` by port patch there.
- **`X._proof_N` of the port's own X** may not exist in a carved or merged bundle, or may be another proof there (Lean
  reuses earlier identical ones and numbers by what was elaborated; the platform's compile can even number a
  tactic proof's differently from ours, so a local ok comes back CE: q903). `aux_proofs: on` (pipeline.json; the default for a carve started since 2026-12-24) writes
  `inferInstance` where one is a bare argument and lists the proofs applied to arguments: patch those
  before the first build, as a theorem of its own (`openai-ports/q855-schanuel/tools-q857wrap/alias_aux.py`).
  Never `by infer_instance` in a huge term: 85 open tactic holes timed out a q844 module.

### Foreign packages

OpenAI's lakefile requires about twenty packages (PrimeNumberTheoremAnd, StrongPNT,
RellichKondrachov, TauCeti, ClassFieldTheory, …) that the repo does not contain (oaiq-083).
`oai_fetch.py` exits 1 naming any root the closure imports that is neither OpenAI's nor in our
toolchain.

- **Getting the sources.** Put them beside `OAI/` in `src/lean` (the commit pinned in
  `lean/lake-manifest.json`) and resume; the port takes them as OpenAI's. With a local checkout at the
  pinned commit, pipeline.json `foreign` (or `--foreign DIR`, repeatable; q244) has the fetch step run
  `oai_fetch.py --foreign <checkout>`, which copies the package's import
  closure, strips LeanArchitect annotations, and names any module the checkout lacks
  (oaiq-093: a stray import to patch away). Turn `/--` doc comments inside tactic blocks into `/-` by
  hand. The `Erdos970` forks are in
  `prove2me_workspace/Solutions/OAIChowla`.
- **Size.** Very large closures with foreign packages (oaiq-093: 2,679 modules) are a day's work, not
  a batch. Look for statements already published from them (the Chowla split) to use as
  `external_theorems`. A root module that bundles several comparator theorems, only some Open, is
  scoped first: edit the fetched `src` root to import only the Open goals' branches (a port patch
  cannot drop imports) and record the edit (q235: 504 modules with a foreign package became 178).
- **Before the first build, check each package:**
  1. *Its Mathlib* (`lean-toolchain`). The port rewrites every module as if it targeted d13f23b; for a
     package on an older Mathlib (Gromov), where its Mathlib and ours agree the rewrite breaks working
     code (q145: `(hf := …)` inserted into `grw [eLpNorm_sub_le]`). Revert those rewrites by patch;
     its `Finset.prod_le_prod'`-style names are its Mathlib's, our unprimed ones.
  2. *Its `autoImplicit`*. A package that sets only `relaxedAutoImplicit = false` (Schoenflies) relies
     on auto-bound implicits, and the port builds with them off: patch `set_option autoImplicit true`
     after the imports of each of its modules (q146).
  3. *Its commands*: `rg` it for `#print`, `#eval`, `elab`, `macro`, `syntax`, `run_cmd`. The carver
     keeps every non-declaration command of a module it draws from, except the info kinds it lists. An
     `elab` must go even when no kept proof uses it, with its whole meta section: helper defs typed in
     `TermElabM`, `TacticM`, `MetaM` are refused by the platform (q151).
  4. *Its `sorry`s*: list every `sorry` in the closure with the import that brings it in, which often
     is unused (q142: `PerronFormula` imported `Wiener` for nothing).
- **Vendored sources copied from an earlier port** are already on our Mathlib, and the port's
  d13f23b rules rewrite them again (q142: `Finset.prod_le_prod` became `prod_le_prod'` in the Chowla
  copy of `PrimeNumberTheoremAnd.Erdos970`). Prefer the fork's original text; otherwise expect undo
  patches.
- **A package on an older Mathlib repairs in layers** (q244, q359: ClassFieldTheory on 5ed2965, 12
  build rounds of ~1.5 h each): a failed module skips its importers, so fix each recurring pattern across
  the whole package before rebuilding, never one module per round. Its instance diamonds (`Algebra ℚ` on
  `SeparableClosure ℚ`: `DivisionRing.toRatAlgebra` against the package's own instance) take the local
  repairs of "two instance paths" above. `--compat-imports narrow` fails once Compat holds lemmas needing
  broader imports.
- **`Finset.one_le_prod` / `one_le_prod'` swap meaning** between d13f23b and ours (ordered monoid vs
  GroupWithZero, `one_le_prod₀` there): the rule maps the monoid lemma, so a source that meant the
  GroupWithZero one (q145's Gromov `PosDef`) needs a per-port patch.

## Mathlib drift (d13f23b against ours)

Fix each drift at its cause; none needs a macro. For a port of printed `@`-terms (de-meta'd), compare the type of
every library name under both Mathlibs before the first build (`openai-ports/ZilberPink/tools/sigdump.lean`,
`sigcmp.py`): missing names and permuted binders show at once, not one build round each (q895, q900).

### Rewritten by the port

`oaiport.core_rewrites` and the compat lemmas in `lean/compat_4_34.lean` handle these; `tests/test_oaiport.py`
has each rule's cases. A hand patch at such a site counts 0 and is dropped with a `why:` naming the rule:
delete it from the patches file.

- `Measure.map` instance and `ProbabilityMeasure.map` sites; added, removed and renamed arguments of the
  `eLpNorm`, `Lp` and `MemLp` lemmas (new measurability arguments are proved by `AESM_TAC` / `AEM_TAC`).
- Renamed lemmas; `TensorProduct.inductionOn` (now `OAI.tensorInductionOn`, with d13f23b's cases: no `zero`
  case); `List.TFAE.out` indices; `simp [ite_true]`; `norm_num` on `Fin` literals; `convert h using 1` on
  `HasDerivAt`.
- `; ring` after a simp step that now closes the goal becomes `<;> ring`. Where the closer was meant for the
  next goal of an unbulleted block, that is a build error, not a silent change.
- Refused tokens (`prelude`, `variables`, `c[j]` indices, `additive_combination`).

### Repaired by hand

Before repairing a drift error, `rg -g '*patches*.json' NAME ~/claude/p2m-standalone/openai-ports
~/.claude/jobs` (a carve's `pipeline.json` names its patches file): the repairs of every earlier carve are
there (q260's 57 for operator theory, q244's and q359's for ClassFieldTheory), with the private re-proofs of
lemmas missing here. Copy a sibling's repaired *file* only when its pristine is byte-identical to yours, else
carry over the edits (q876: a copy from an older release changed internal statements, compiled, and broke a
later importer). Only patterns that recur go in the list below.

- **Hidden definitions become transparent.** OpenAI's module system keeps a `def` without `@[expose]` opaque to
  importers; the port does not. On `whnf`/`isDefEq`/`mkNoConfusion` timeouts or "invalid projection" in a port, try
  `set_option backward.isDefEq.respectTransparency false`, then `attribute [local irreducible]` on the non-exposed
  defs in the profiler trace (`openai-ports/ZilberPink/tools/hide.py`; q897: ~300 modules).
- **Pi-form vs lambda-form (`to_fun`).** Our `HasDerivAt.mul/neg/sum/pow`, `DifferentiableAt.sum`
  conclude `c * d`, `-f`, `∑ i, f i` as functions, OpenAI's the lambda, so a `convert … using 1` leaves
  extra goals (a function equality, an instance diamond). Use the `fun_` variant (`fun_mul`, `fun_neg`,
  `fun_sum`, `fun_pow`) and close what is left with `all_goals first | rfl | …`. `ContDiffAt.mul` has
  no `fun_` form: `convert … using 1 <;> first | rfl | (funext z; simp …)`.
- **`Measure.map` sites the port leaves.** `μ.map T` of an untyped `ProbabilityMeasure`; an instance
  used implicitly by a lemma statement (add `haveI … := Measure.isProbabilityMeasure_map …`); a map
  whose measurability is a named lemma (`measurable_liftPair d`): name it directly, since the tactic
  chain can time out at `isDefEq` (oaiq-041). A `measurability` fallback can hit maxRecDepth when no
  named fact exists. The port's `first | infer_instance | exact Measure.isProbabilityMeasure_map …`
  line times out at `whnf` when the measure is a `let`: name `Measure.isProbabilityMeasure_map
  hφ.aemeasurable` (oaiq-074). `ProbabilityMeasure.map` with a bare function, after a `)` or across a
  line break is left too: `rg` them all before the first build (q242: ~20 modules found one build
  round at a time).
- **`eLpNorm` sites the port leaves.** An `apply` followed by one bullet per goal (delete the dropped
  goal's bullet); a `rw [foo a b]` that left the removed argument as a side goal; an `AESM_TAC` site
  where nothing fixes the function yet (`simpa … using eLpNorm_sum_le (…)` with no `(f := …)`).
- **Total `eLpNorm`, `Measure.map` and `MemLp`: measurability cascades.** In d13f23b, `eLpNorm f p μ =
  ⊤` off a.e.-strongly-measurable `f`, `Measure.map` of a non-measurable map is a Dirac mass (so
  `IsProbabilityMeasure (μ.map f)` always holds and `ProbabilityMeasure.map ν f` takes no proof), and
  `MemLp f p μ` is just `eLpNorm f p μ < ∞`. Ours: `eLpNorm` is a lower integral; `μ.map f` is 0 for a
  non-AEMeasurable `f` (a measurable *equivalence* has an instance in the compat block);
  `ProbabilityMeasure.map` wants `AEMeasurable f ν`; `MemLp g p μ` is a pair (a bare `lt_top` proof
  needs `⟨hg.aestronglyMeasurable, _⟩`); `MemLp.mul` swapped its factors.
  - *Lemmas false as ported* (oaiq-080): `eLpNorm_add_le`, `tendstoInMeasure_of_tendsto_eLpNorm`,
    `eLpNorm_mono` and lemmas built on them fail here without measurability. No shim fixes this: each
    site needs a measurability fact, and a lemma over arbitrary functions gains a hypothesis that every
    caller passes, up to where the function is concrete (about one cascade per 15 modules, up to three
    levels). Budget build rounds, not single fixes; budget an analysis development at about 12% of
    modules needing a hand repair, a third of them measurability.
  - *An inserted `(hf := by AESM_TAC)` fails:* check whether the declaration has any measurability fact
    for that function. If not, repair the statement, in one of three shapes (q145): add the hypothesis
    its sibling lemma already has and pass it at the call site; apply the lemma to `‖f‖ₑ`, which is
    ENNReal-valued, so `AEMeasurable` suffices (`enorm_enorm`, `eLpNorm_enorm`); or make a widely used
    `def` built by `ProbabilityMeasure.map` of an arbitrary function total as d13f23b is (`if hp :
    AEMeasurable … then … else ⟨Measure.dirac …, _⟩`) with a `…_coe (hp)` lemma.
  - *`MemLp` symptoms* (q146): `And.ne_top` not found (`hf.ne_top` was `LT.lt.ne_top`); `eLpNorm_add_le`,
    `tendstoInMeasure_of_tendsto_eLpNorm`, `eLpNorm_eq_zero_iff`, `summable_norm_of_tsum_eLpNorm_ne_top`
    asking for measurability the generic tactic cannot find ("no goals" or timeouts, worst inside
    `def`s): where its first alternative is a named fact (`exact hf.aemeasurable`), pass that fact
    directly. A lemma *concluding* `MemLp D` for an arbitrary `D` gets a hypothesis its callers supply;
    a `def` built on `μ.map f` for an `f` measurable only in some cases becomes a definition by cases.
  - *The real-valued `Lp` norm* (q136). `lpNorm f p μ` is `if AEStronglyMeasurable f μ then (eLpNorm f
    p μ).toReal else 0`: `toReal_eLpNorm` takes `hf` (a bare `rw [← toReal_eLpNorm]` leaves a side goal
    or makes no progress), `lpNorm_congr_ae` cases on measurability, `eLpNorm_indicator_const` takes
    `MeasurableSet` (the null-measurable form is `…_const₀`), a `MemLp` built from the norm bound alone
    needs `⟨hg, …⟩`. Some lemmas *dropped* the argument instead (`eLpNorm_eq_lintegral_rpow_enorm_toReal`,
    `Lp.eLpNorm_le_of_ae_tendsto`, `Lp.eLpNorm_lim_le_liminf_eLpNorm`). When a port fails on one of these
    names, `rg` the whole port and repair every site at once.
  - *Traps* (q141): an explicit measurability argument placed before the hypothesis that fixes an
    implicit function fixes it first, un-beta-reduced (write it `(by exact …)`). A rule that drops
    d13f23b's leading measurability argument also drops what pinned the implicit `f`: prefer a shadowing
    lemma in `namespace OAI` with d13f23b's signature (`hf` taken and ignored). `whnf` timeouts unifying
    `F - G` with `(fun z => (f-g) z.1) ∘ e` want the equation stated by `funext; rfl`, or the function
    given by name (`(f := fun n x => …)`).
- **Uniform integrability.** `unifIntegrable_iff.mp`/`.1`: ours has no iff (our `UnifIntegrable` is the
  ε-δ, measurable-set, indicator form); a safe special case is `unifIntegrable_iff.mp hf.1` →
  `hf.unifIntegrable`. `UniformIntegrable` has three components here, two in d13f23b (`.1`/`.2` shift).
  The opt-in `UnifIntegrableCompat` shim restores d13f23b's shape.
- **Other drift that needs types or a compat lemma.** `HasGaussianLaw` has one field, `isGaussian_map`
  (drop a constructor's `aemeasurable` component; `HasGaussianLaw.aemeasurable` is a lemma).
  `LinearPMap.ker` and its lemmas are gone (`inverse_graph` and friends take `f.toFun.ker = ⊥`).
  `dite_true` takes only the standard instance. `norm_num` no longer closes a constructor disequality
  of a local `inductive` (`IV.box a b ≠ IV.unk`, not even with `reduceCtorEq`): `nofun` / `⟨nofun, …⟩`
  does (q133).
- **Smaller drift, patched per site:**
  - `A ≤ᵐ[μ] B ∪ ⋃ …` with sets of sets fails to synthesize `Union (Set E → Prop)`: ascribe `(B ∪ … :
    Set (Set E))`.
  - After `filter_upwards` on `=ᵐ` of sets the goal is applied sets (`E x = F x`), not `x ∈ E`: `change
    (x ∈ E ∩ U) = (x ∈ G ∩ U)` / `show x ∈ …` first, `refine hx.trans ?_` for `rw [hx]`, `exact
    iff_of_true … (mem_univ x)` (oaiq-078).
  - A root name Mathlib added collides with OpenAI's under an `open` (`harmonic` with `open Harmonic`,
    `rotation` with `open TraceHessian`): qualify it.
  - A `local instance` whose explicit arguments synthesis cannot infer is now an error: make it a
    `theorem` (it never fired; oaiq-091).
  - `simpa [..] using X` reporting `(f ∘ g) / (f * g)` against a lambda: `exact X` (defeq).
  - Left by the `Fin` rule: a bare `(by norm_num)` on a Fin literal fact (`(190 : Fin 768) ∉ list`):
    `first | decide | norm_num` (oaiq-081); a non-terminal `norm_num` after `fin_cases`.
  - `decide (G.Reachable …)` under `omit [Fintype V] in` needs `@decide _ (Classical.propDecidable _)`
    (oaiq-089).
  - `liminf_le_liminf (hu := …) (hv := …)` has the two names swapped; `toReal_eLpNorm` and
    `summable_norm_of_tsum_eLpNorm_ne_top` gained a measurability argument.
  - `List.Pairwise.rel_getElem_of_lt h …` is `List.pairwise_iff_getElem.1 h _ _ hi hj hij`;
    `Nodup.eq_of_getElem_eq` is `(Nodup.getElem_inj_iff …).1`.
  - `mem_closedBall_zero_iff` on a submodule subtype needs `(E := ↥S)` (oaiq-092).
  - Missing here, declared by patch in the lowest user module: `ModelWithCorners.MfldCat` (oaiq-091,
    a local structure for its one model), `Group.IsVirtuallyCyclic` (q236).
  - `norm_num [table defs]` leaves `vecCons` lookups or `Int.toNat 205` unevaluated where `simp [same]`
    evaluates them.
  - OpenAI's `AddMonoidAlgebra.coeff p d` on an `MvPolynomial` is our `MvPolynomial.coeff d p`, and its
    `coeff_{zero,add,neg,sub}` the `MvPolynomial` lemmas: convert the whole module at once
    (`openai-ports/q843-vojtatr/tools/coeffswap.py`), since mixed forms fail to match (q843).
  - `tauto` no longer unfolds an applied set-builder membership.
  - `simpa only [ite_true]` does not fire on an `if True` with a non-standard `Decidable` instance: use
    `↓reduceIte` (oaiq-056).
  - `convert … using 1` then per-goal steps: a multi-line `; first | rfl | ring` closes only the first
    goal (use `<;>`, oaiq-045), and bullets can meet an instance goal or a new order (q233, 12 sites;
    q244, q260, q351 in every older-Mathlib source since): `all_goals try with_reducible_and_instances
    rfl` first, `refine Eq.trans_le ?_ (h.trans_eq ?_)`, or state the function and value equalities and
    `rw … at h`.
  - `omit [BorelSpace E]` on a lemma that uses stdGaussian (oaiq-048). `omit [CompleteSpace H] in`
    where our order on `H →L[ℂ] H` needs it: remove only the `omit`s Lean rejects, never all
    (`~/claude/p2m-standalone/openai-ports/oaiq-039/fix_omits_from_errors.py` writes those patches from a
    module's errors).
  - An instance body `by unfold; infer_instance` on a type synonym breaks `simp`/`rw` instance
    matching: `inferInstanceAs` (oaiq-075).
- **"not type-correct under the `implicit` transparency level"** in `rw`/`simp`/`dsimp` (category
  theory, homological algebra; oaiq-032, oaiq-116). Errors full of `simp made no progress` / `rewrite
  failed` on `comp_f`, `ShiftedHom`, `Cocycle`, `single…` lemmas are this check, not API drift. Fix per
  failing module, never as a port default (a header default of `backward.isDefEq.respectTransparency
  false` broke modules that had built).
  - The pipeline's build tries the option itself: a module failing with the transparency note
    is recompiled with it at module scope, and if that builds, its `.olean` stands in so its importers
    build in the same round. The module is still reported failed ("builds only with the transparency
    option … needs a patch", listed in the last line), and the build step stops until each has its port
    patch (`openai-ports/q128-finitistic-retry/add_option_patch.py` writes them).
  - `scripts/try_module.py FILE [--show LINE,...]` compiles a module as is and with the option at module
    scope (pipeline flags, through the lean-cap wrapper) and names the version with fewer errors.
  - Repairs in order: the option as a port patch anchored inside the module before `namespace OAI` (a
    `set_option` inside a namespace ends with it); where it breaks later steps, `set_option … false in`
    per declaration; else `erw` at the failing step; when the option makes `simp` close a goal,
    `all_goals` or `simp only` for the next tactic.
  - `set_option synthInstance.maxHeartbeats 200000` fixed "failed to synthesize … deterministic
    timeout" in 12 modules with one patch. A `Spec` structure-sheaf `Algebra B Γ(Spec B, U)` that fails
    to synthesize wants `backward.isDefEq.respectTransparency.types false` on the theorem (q223).
- **CStarMatrix takes over `*` on Matrix products** (oaiq-092). For a product whose dimensions are still
  metavariables, CStarMatrix's `@[default_instance 100]` HMul wins over Matrix's: `rw [Matrix.sum_mul]`
  fails with `CStarMatrix.inst…` in the error, while `#synth` shows Matrix's instance. `--compat-imports
  narrow` and `attribute [-instance]` do not cure it. Patch the failing module with `attribute
  [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid` after its imports (global; `local`
  is refused). `oaiport.module_texts` can add it to every module naming `Matrix`
  (`matrix_default_instance=True`), off by default: one failure in about 11,000 such modules, and the
  attribute rides along in every bundle carved from them.
- **An `elab` that builds tactic syntax** (oaiq-119, 54 sites): expand it at its call sites by running a
  logging variant in place (build the replacement text, parse and run it, log it), then `mkpatches.py`.
  Traps: restore the message log before logging a failure, count error messages around `evalTactic`,
  `try a; b` is `try (a; b)`, no `pp.oneline`, keep explicit atoms. Budget an hour or two: not a
  blocker.
- **An elaborator that generates declarations** (assigns a value at a computed type: `run_tac`, `mkAppN`
  plus a kernel check) is a different job: its printed term can be a DAG of 10^5 nodes. Count these, not
  all elabs, before planning, and first time one plain `def X : ComputedType := value` at
  `maxHeartbeats 100000`; if it times out, the route needs the definitions restructured, so say so before
  the plan is approved (q685).
- **"maximum recursion depth" at a line that looks fine**: the position can belong to a later
  declaration; bisect with `#exit` cuts (oaiq-080).

## Splitting a large ported proof

A port over the 1 MiB cap, or with pieces the 300 s verifier cannot finish, is split by
`scripts/carve.py` (`graph`, `plan`, `gen`, `order`; its docstring has the config). It publishes every
reachable definition in Definitions bundles and promotes theorems to published statements until each
piece fits its budget. It carves by Lean's own command ranges, and each piece renames OpenAI's copy of
its target `<name>_oai`.

### Rules for every carve

- **Never write a per-mission carver, and fix a carver bug in `p2mlib/carve.py` with a CarveDev test**, not
  per carve. A post-carve patch is only for a proof fix; one naming a collision suffix (`_r<hex>_<n>`) breaks
  silently across snapshots.
- **Budget**: the timing rule at the top. Bundles and statements freeze at publish and keep a stricter
  limit (see "Measuring and calibrating").
- **Splitting only helps when it removes shared recomputation.** A definition every piece re-elaborates
  costs every piece. Splitting pays when expensive shared material moves into a bundle or a published
  statement that later pieces import; cutting a proof whose pieces all redo the same heavy work only
  multiplies it. When two pieces redo the same generic modules, move those modules whole into
  definitions bundles.
- **Never edit the port's source after the graph is built.** The carver cuts each module by the command
  positions recorded at compile time, so a source edit corrupts every later carve of that module. Apply
  such fixes as post-carve text replacements (config `patches`) to the generated files. By hand, rebuild
  before `carve.py graph`: a proof repaired but not rebuilt reads as `sorry` with no dependencies.
- **The soundness guard's rules are in `p2mlib.leantext.guard_problems`**, and every tool refuses a file the
  guard would refuse: `macro`, `syntax`, `elab`, `TermElabM`, `run_tac`, `run_cmd`, `modifyEnv` and the like
  (`notation` is fine). Add a newly found rule there. q227 replaced a `run_tac` by `beta_reduce` and the same
  `exact`.
- **`carve.py plan` refuses** a bundle missing a definition its members need, anything resting on `sorry`,
  and a forced `instance` command (patch it to `@[instance] theorem` in the port).
- **A locally verified bundle, statement or piece is frozen too** (dbenbenn, 2026-10-17): a carver fix
  aimed at later items regenerates into scratch and copies over only unverified files, unless the plan
  changes that item (Erdős 3 v2: a fix for two statements rewrote three verified bundles).
- **Verdicts**: transient failures are retried, own timeouts split after 2, CE and WA stop for a person. The
  local check (`p2mlib.localcheck`) compiles what the verifier compiles, so it reproduces the locationless WA.

### Bundle shape

- **Definitions with proof fields pull the development into bundles** (q257: a structure-valued `def`
  whose fields are proofs made 184 bundles, no statements; 123 published before the shape froze). `plan`
  prints bundled theorem cost against definition cost and warns at 4× and 300 s, listing the entry
  theorems with their chain costs: force the heavy ones before the first publish. On a re-carve, config
  `measured` (an earlier plan plus its times.json) calibrates costs per declaration.
- **Heavy computations do not belong in bundles; publish them as statements.** Eilenberg–Ganea: about
  850 `decide +kernel` lemmas under a *definition* went into 17 bundles of about 58 s; each published
  alone, but every bundle importing several failed with `dependency_oom` ("Failed to compile modules …:
  Lean exited with code 137"), since a cold worker builds the imported bundles in parallel, and
  unchanged retries failed the same way. The fix: `forced` the facts the definition needs (statements
  whose names are ASCII; `pinned` the definitions their statements mention, or the plan has a cycle), so
  bundles import cheap `sorry` stubs and the computation moves into pieces. When such a fact is proved
  from hundreds of per-index lemmas, the planner promotes each to its own statement; add block lemmas
  first, by a port patch that proves the aggregate from blocks (`interval_cases` over a range, then the
  per-index lemmas; `omega` picks the block), and it promotes blocks. Size blocks by the measured cost
  per lemma (30 lemmas at 2.8 s made an 84 s block). Generator:
  `p2m-standalone/openai-ports/eilenberg-ganea-carve/gen_block_patches.py`; fold it into `carve_prep.py`
  the next time a carve needs it.
- **Bundles hold only what definitions need**: a theorem stays out unless a definition uses it, and a forced
  theorem that definitions need becomes a statement its bundles import. **Do not use
  `kernel_lemmas_in_bundles`**, which makes computational leaves bundle material.
- **Mixed bundles: `"chunker": "closure"`.** The default `schedule` keeps bundle chains shallow but puts
  declarations with unrelated dependencies side by side, so an importer pays for chains it never uses.
  `closure` groups declarations by what they depend on (q149: the longest chain fell from 3,433 s to 601 s
  for 58% more bundles). `plan` prints the heaviest chains and says when the gap is mixing; it does not help
  when the chains are real need (q153).
- **`gen` stops "OVER 1 MiB"**: emitted bundles ran to 1.7× the planned `bundle_size` (q146), and to
  4.6× in a 6,300-module carve (q857). Lower `config_set.bundle_size` (450,000 worked for q146, q857 went
  down to 180,000), and `piece_size` when pieces are over.
- **Universes only under `max`** (oaiq-124): `plan` never makes such a theorem a statement on its own;
  a target or forced statement with one gets a WARNING: fold it, or restate it with every universe bare.

### How the carver reads the port

- **The carver reads what Lean elaborated, not the source text**: `carve.py graph` runs
  `lean/LeanInfo.lean --idents` on each module, cached under `~/.cache/p2m/leaninfo`. After a pipeline build it
  reads the cache in seconds; a module built some other way (by hand with `lean -o`) is elaborated again, at
  about its own compile time (11 times it on a de-meta'd 10.7 MB module, which also inflates the planner's
  costs: correct those in `build_adj.log` before `plan`, q842).
- **What a carved file brings back.** The carver restores the context its declarations used, on purpose
  over-approximating: local instances, `attribute [-instance]` / `[-simp]` for what the module never saw,
  coercion and `variable`-only instances, attributes, short-name pins, `export` and `open` blocks. Do not
  hand-patch these. What it cannot hide (an instance declared later in the same module, reached through a
  bundle) `plan`/`gen` warn about. Not handled: a re-emitted anonymous instance's name (`instFactEq…_5`) can
  collide with one in an imported bundle ("has already been declared"): rename it by post-carve patch.
- **Diagnosing a carved file the carver got wrong.** For "unsolved goals" after `simp` in a bundle, run
  `simp?` at that line in the original module and look for each lemma it names in the bundles. For
  "Invalid pattern" or a type mismatch on a short name, `#check` it at that point of a truncated copy of
  the bundle.

### Failures only in the carved bundle or piece

These never show in the module build of the port (oaiq-085, -086, -087).

- **`attribute [irreducible] f` after lemmas that unfold `f` by defeq** (q259): the attribute goes into the
  bundle with `f`, so a piece that inlines such a lemma sees `f` irreducible and fails "Application type
  mismatch". It fails in every piece that inlines the lemma, and failures are not cached, so publishing nearly
  stops: watch for the same `FAIL ... file:line` in many pieces of `measure.log`. Patch the generated pieces
  (config `patches`, e.g. `unfold f at h` before the defeq step); `unfold` works on an irreducible def.

- **A `have` that states a hand-written `match`** (`have h : … (match vs with …) …; simp_rw [h]`) breaks
  when the function with the same `match` comes from a bundle: Lean shares a matcher only within one
  module (oaiq-018). Patch the generated piece (config `patches`) with a defeq congruence instead of the
  rewrite. Same for `simp only [hb]` with `hb` mentioning a `match` lambda (oaiq-087): close with
  `change`/`exact`/`refine Eq.trans (congrArg …) ?_`.
- **Two global instances on one carrier** that no OpenAI module saw together ("synthesized type class
  instance is not definitionally equal"): give the one the original module order preferred `priority :=
  high` by patch (oaiq-086; making the other local broke its users).
- **Instance mismatches between contexts.** `Finset.filter` goals differing in `DecidablePred`:
  `congr!`. A `Subsingleton.elim` rewrite of a `Fintype` instance whose direction flips: `first | exact hh
  | (convert hh; all_goals first | rfl | exact Subsingleton.elim _ _)`. `Function.update` with
  `FunLike.toDecidableEq` vs `Classical.propDecidable`: `convert` where `exact` fails.
- **Dot notation on a `def`-typed value** (`ψ.map_zero`, `ψ : Nakayama …`) resolves to a
  `Nakayama.map_zero` the carved file now declares first: write `LinearMap.map_zero ψ` (oaiq-116).
- **A `local notation` written with another local notation** is dropped when the statement is carved,
  while the piece copying the whole module keeps it: scope an insertion patch by its preceding context
  (oaiq-081).
- **A `local instance : Coe …` or `@[local gcongr]` leaves no constant in the term**: a post-carve patch
  inserting `private local instance …` (private, or every bundle holding it declares it again) and
  `exact` in place of the `gcongr` (oaiq-096).
- **A tactic defined by `syntax` + `elab_rules`** (oaiq-076): the port builds, but the carver and guard
  refuse the commands ("unknown tactic"). Replace it at its uses with `iterate N (all_goals first |
  with_reducible exact l₁ _ | with_reducible apply l₂ | … | with_reducible fun_prop | fun_prop)` and
  delete the block by patch. `with_reducible` on each `apply` matters (an unrestricted `apply` times out
  in `whnf`). Test in the carved bundle's context (a scratch file importing `<carve>/olean`), since its
  `attribute [-instance]` lines change what `fun_prop` finds.
- **"failed to synthesize" an instance in a bundle at `measure`**: read `work/repairs.json` first. A
  REPAIR that deleted an `omit`/`include`/`variable` line changes the signatures of everything after it in
  that section, so the error shows in a later file (q139). Else compare `trace.Meta.synthInstance` in the port's module: an
  instance that unification filled leaves no record (config `extra_deps` {declaration: [instances]}); a module's
  `local instance` the carve left out goes in as a repair (q895); and a search that is instant in the port but
  fails at any heartbeat limit in the bundle may meet a library instance the module never imported (config
  `hide_library_instances`, q902).
- **Test a patch on the stage file** before another re-port and re-measure, and keep the port's module
  compiling too: `LEAN_PATH=<carve>/olean:$(lake env printenv LEAN_PATH) lean -j1 -DautoImplicit=false
  -DElab.async=false <stage file>` (measure's `VERIFIER_FLAGS`; without the last flag a heartbeat timeout at
  `abstract nested proofs` passes, q359) from the workspace, with `~/claude/claude-private/tools/lean-cap`
  first on PATH (`which lean` shows the wrapper; `lake env env … lean` runs the toolchain's lean outside the
  cap, oaiq-114). After a failed `measure`, compile the failing files and their dependents this way, in import
  order, until they are clean, and only then resume: each patch edit re-runs `gen` (since 2026-12-23 about 5 min on q840, under an hour on q844) and `measure`
  stops at the first layer of errors (q841, q844, q846, q857; `openai-ports/q844-vojtaeff/tools/cbuild.py`).
- **"failed to synthesize Norm (Matrix ..)"** where the port has `open scoped Matrix.Norms.Operator`: the
  project declares that namespace too, so the carver dropped the `open`. List it in
  `config_set.library_namespaces` (q848).
- **Post-carve patches naming `<x>_oai`**: after a re-plan, re-read each; it is right only while `x` is
  still a piece target (oaiq-122).

### The import-edge check

- **`carve_measure.py` checks every import edge, and fails the carve on a false one**: every `import
  Theorems.*`, and a bundle's imports of this carve's other bundles. `work/false_edges.json` lists each false
  edge (with the bundle to import instead when the statement only brought one in), imports used only by dead
  code, and **orphaned statements** (imported by nothing, neither target nor forced: drop them from the plan).
  `--drop-false-edges` cuts the false import lines, and the cuts survive `carve.py gen`; `--allow-false-edges`
  reports without failing. Unused imports of a definitions bundle are only reported: a later `attribute
  [-instance]` line can need them.

## Running a carve: `scripts/carve_pipeline.py`

**Run carves with `scripts/carve_pipeline.py`; never write a job-dir driver** (dbenbenn 2026-10-25).

- **The command.** `carve_pipeline.py DIR --folder F --root-module M --target T --bundle-prefix P [--def
  …] [--forced …] [--patches …] [--compat-imports narrow] [--budget N] [--config-set JSON] [--fetch]` is
  the whole module route: fetch, inputs (the targets' published statements and `Def_` bundles, fetched
  into the workspace when missing), filter-patches, port, build, workspace build, config, graph, ext-defs,
  plan, gen, names, order, measure (edge check on), calibrate, publish-prep, prose-template, check-text,
  and a `split_run` dry run (`--publish` adds `split_run --go`).
- **`--fetch`** copies the root's import closure from the local openai/math clone (`~/claude/openai-math`;
  raw GitHub only for what it lacks, with backoff on 429). `inputs` and `config` refuse a goal whose
  imports reach a published file over 1 MiB, which the platform's import parser refuses (q361;
  verifier-failures.md). Never pass a whole openai/math tree as
  `--lean-src`: port and filter-patches refuse more than 50 modules outside the closure.
- **Write `DIR/oai_meta.json` before starting** (title, date, family, full commit, paper URL, `prefixes`;
  `p2mlib/prosetemplate.py` has the format). `prefixes` are `OAI.<top directory>` of the root module
  (what `oai_port_modules` strips, e.g. `OAI.Algebra`), never the result's folder: step `config` refuses
  another value (oaiq-031).
- **Parameters live in `DIR/pipeline.json`**: a different CLI value is refused, so edit the file. A
  changed `config_set` there reaches config.json on the next resume without re-running `config` (which
  would reset calibrate's `time_scale`): `patches` re-runs from `gen`, any other key from `plan`. Editing
  the patches file and resuming re-ports (stale-step detection). `--def` takes `Definitions.Def_X` (a
  bare `Def_X` is read so); `--measure-flag` takes the `=` form (`--measure-flag=--drop-false-edges`).
- **Each step is idempotent**, logged in `DIR/logs/STEP.log` and recorded in `DIR/pipeline_state.json`;
  the first failure stops the run with the log's tail, and the same command resumes. `measure` keeps
  going past a failing file and lists them all.
- **It runs from a snapshot**: it re-execs itself from a read-only copy of the skill at HEAD
  (`~/.cache/p2m/skill/<sha>/`; `--allow-dirty` snapshots an uncommitted tree). A resume stays on its snapshot;
  `--upgrade` moves to HEAD. Editing or pushing the live skill cannot reach a running carve.
- **To change a tool:** change the skill (tests first), commit, push; new runs pick it up. A running carve that
  needs the fix: `--upgrade --redo STEP`. Shell scripts in the skill keep their body in `main() { …; }; main
  "$@"; exit`: bash reads a script as it runs, so never edit a running one.

### Detaching, waiting and handing off

- **Run it detached and wait on it.** `carve_pipeline.py DIR … --detach` starts the run as a systemd user
  unit (log `DIR/logs/driver.log`); `carve_pipeline.py DIR --wait 100` returns its status, or exits 4 still
  running: re-arm that. Set the Bash tool's `timeout` above the wait (e.g. 7000000 ms for `--wait 100`):
  without it the harness stops a background command after 10 minutes (q137), and a Bash background
  command dies at 2 h. `--wait` reports only its own run. `--detach` refuses with exit 3, naming the pid
  and command line of a driver that holds the carve: stop that one or wait for it (oaiq-084).
- **Do not wait on a publisher for days.** Each wake of a `--wait` re-reads the agent's whole context,
  since prompt caching does not outlive a 100-minute wait (q172: ~$2.80 a wake for two days). Once only
  waiting is left (step `publish` waiting for its publisher, or hours of statements and pieces), commit
  the records, write a self-contained wrap-up brief, hand the wait to the machine's hand-off service if it
  has one (the brief names it), and exit; a fresh agent does the wrap-up. Keep `--wait` for build and
  measuring, where a failure needs you soon.
- **After a reboot**, `carve_resume.py` (at boot) resumes each detached carve whose run ended without a
  driver exit; read its log before restarting a carve by hand, and `touch NO_RESUME` in a carve stopped
  on purpose.
- **The driver publishes its own section `carve-<hash>` on the monitoring page** (steps, modules, items
  measured and live, processes, the stopping reason). A worker's own section need not repeat any of that.
- **`gen` is silent for hours** on a few thousand nodes (q154: 3.5 h, out/lib count still, 95–100% CPU):
  not a hang. A watcher on a carve's logs must not match `rror`, since calibrate's "no systematic error"
  line contains it: use `Traceback|FAIL|Killed`.

### What re-runs after `--upgrade`

Each step records the rules, code and inputs it ran with, and only what changed re-runs. What to choose:
- **A built port is kept**: `--upgrade` takes the new tools and leaves the port alone, however the port rules
  changed. `--redo port` takes the new rules (a changed `lean/compat_4_34.lean` then rebuilds every module).
  Before the build is done an `--upgrade` re-ports by itself; `--keep-port` prevents that.
- **Once publishing has started**, a changed input from outside (an
  edited patches file, a rewritten port folder) stops the run until you `--redo` that step, and a carver fix
  needs a deliberate `--redo gen`. Editing only a patch's `why` re-runs nothing.
- **A large published carve that needs one tool fix** takes it on a private snapshot, `--snapshot <commit>`,
  when HEAD also changed LeanInfo or the compat sources: `git commit-tree` of HEAD's tree with
  `prove2me/lean/` from the carve's old snapshot (built in a temporary `GIT_INDEX_FILE`), kept under a private
  ref such as `refs/q145/snap` and never pushed.
- **Hand repairs on a kept port start from a stale one** (q136): the workspace holds the port of the
  old rules, and `mkpatches.py` diffs against it. `--redo port` before repairing by hand.

### The port folder has an owner

- The port writes `WORKSPACE/Solutions/FOLDER`, outside the carve dir, and `.carve_owner.json` there names the
  owning carve: the driver refuses to start on another carve's folder. `--claim-folder` takes one over on
  purpose (an extension carve on its parent's port).
- **To rehearse:** copy the carve, point every absolute path in the copy's `pipeline.json` and
  `config.json` (`out`, `work`, `meta`, `patches`; `src` at the new workspace) at the copy, and run it with
  `P2M_WORKSPACE` set to a workspace of its own holding the folder (and its `.lake` build) as copies;
  never on `~/claude/prove2me_workspace`.

### A development of our own: `--native`

A Lean development we wrote ourselves, built in the workspace and too large for one submission, is carved
by the same driver in native mode (`p2mlib/nativecarve.py`).

- **The command.** `carve_pipeline.py DIR --native --folder Artin --root-module Solutions.Artin.KP.GR_Main
  --target ArtinKP.GR.goal --proves ArtinKP.GR.goal=PUBLISHED@ID --bundle-prefix P [--forced FILE.json]
  [--times TIMES.jsonl] --detach`. There is no fetch, port, build or workspace build; the steps start at
  `config`, and from `graph` on they are a port's, with resume, `--detach`/`--wait`, calibrate, overlap
  publishing and the monitoring section. The port's parameters (`--fetch`, `--patches`, `--def`,
  `--compat-imports`, …) are refused; a post-carve patch goes in `--config-set` `patches`.
- **Build the tree first, and do not edit it while the carve runs.** `config` refuses a closure module whose
  `.olean` is missing or older than its source. An edit to a closure module makes `config` stale on the next
  resume: rebuild, and the graph is read again. Modules outside the roots' closure are not the carve's input.
  While a carve builds, check a repaired module with `lake env lean -j1 FILE`, never `lake build`: two builds
  of one tree race over the oleans (q684: ~40 spurious "object file does not exist" failures).
- **`config` writes config.json from the roots' import closure**, external theorems and bundles included
  (budget 55, chunker `schedule`, `time_scale` 1.2).
- **`--times`** is a per-module measurement, `{"module", "build_s"}` a line (CPU of `lean` on one module, -j1),
  and `extdefs` (`carve_prep.py native-prep`) turns it into the cost model's build log less the 3 s import. A
  module it lacks takes the time LeanInfo recorded in `graph`; with neither, the step stops rather than plan
  blind.
- **`--proves LOCAL=PUBLISHED@ID`: the goal proves a statement already published under another name.** No
  stub is published for it; its piece is `Sol_<PUBLISHED slug>.lean`, keeps the local name, and is submitted
  against the live theorem, whose id must begin with `ID` (`names` checks it, and `split_run` stops the piece
  rather than send it elsewhere). The piece never imports the statement it proves: a `type_of% (PUBLISHED …)`
  in the development is rewritten to a reducible `<name>_Statement` inlined from the workspace's copy of the
  stub, and any other use of the target is refused. What rests on the target stays inside the goal's piece
  (`no_promote`, set by `extdefs`); never force such a theorem.
- **Write `DIR/native_meta.json` first**: `title`, `credit` (the development's authors), `repo`, the full
  `commit`, `paths` ({workspace module prefix: directory in the repo}), optional `paper`, `tags`, `license`.
  The prose templates credit the authors, link each declaration to its line in the repo at that commit, and
  say nothing of OpenAI; `check-text` runs on them as for a port. The links are only as public as the repo:
  for a private one write `"repo": null, "paths": {}`, and the texts credit the authors without any link
  or commit (Artin KP′, whose `p2m-standalone` is private; earlier Artin items carried no links either).
  A tree edited from the repo's commit (renamed into a namespace, imports narrowed: GRHLean, 2026-11-26)
  has lines that no longer match: write `"paths": {}` and `"ported_from": "<what was changed>"`, and the
  texts link the repo at the commit, no declaration, and say the split is carved from a port of it.
- **For a statement's blind read-back**, the carve's bundles are megabytes of proofs. `stage_auditor.py
  carve-view DIR/config.json NAME` writes the definitions of its signature closure alone
  (`readback_views/<slug>.defs.lean`); stage that as the imported file.

## Measuring and calibrating

- **The verifier limits are learned, not fixed** (`p2mlib/verifierlimits.py`): piece memory, piece time, closure
  seconds and import bytes come from the shared log of every informative verifier answer on this machine. See
  the current ones with `verifier_limits.py show --bands` before a big carve; the constants in the code are only
  defaults, and a pipeline.json setting (`piece_rss_limit`, `piece_cap`, `closure_limit`, `import_limit`) beats
  both. Pieces just over the memory or time limit go as *probes* by themselves (`memory_probes`, `time_probes`:
  false turns them off); a solution submitted by hand logs its verdict with `verifier_limits.py record`.
  Closure limits are not probed, because a published bundle freezes the shape: a person decides to publish the
  heaviest few early.
- **Trust the measurement, never the estimate** (the per-item error is 0.3–1.4× even at a fitted scale).
  `calibrate` re-plans at a larger `time_scale` by itself, at most twice, then stops with the offenders listed.
  Never publish before it passes. Outside the pipeline: measure everything (`carve_measure.py`), and if a bundle
  or statement is over 80 s, multiply `time_scale` by the worst measured/planned ratio and plan again, or
  `carve.py split` from the times.
- **Pieces are judged by the learned time limit; bundles and statements freeze at publish and keep a strict
  80 s.** When only pieces are over, re-planning does not help: force the heavy lemmas the piece keeps into
  statements (`forced` in pipeline.json; a private one by its graph node name,
  `_private.<module>.0.<name>`, published without the prefix) and resume `--from config`, or let overlap mode
  split it alone.
- **Memory, separately from time.** The verifier kills a file whose Lean peaks over about 7 GiB; `import
  Mathlib` alone peaks at 6.5 GiB. A piece over the limit is split alone, except one that cannot be split, is
  barely over once splitting stops shrinking it, or is fast and imports few statements: that is sent once as it
  is.
- **A bundle's memory is not judged by default** (q685): calibration holds back pieces only, and a published bundle keeps
  its shape. With heavy definitions set pipeline.json `bundle_rss_limit` (MiB) before the first publish: a bundle over it,
  or without a measured peak, then stops the carve. Accepted so far: up to 9,172 MiB. Give a heavy definition a module of
  its own and list it in config `isolate_modules`; `accept_bundle_rss` ["bundle:NAME"] excuses one. With the setting
  `rss_mib` is max(ru_maxrss, peak private + peak mapped memory): a machine short of memory drops mapped .olean pages and
  ru_maxrss alone read up to 2,760 MiB too low (2026-12-28). Cached records without the sampled parts are measured again.
- **Many imports are their own memory cost** (q154 `GramData.Block3.gram`, 2026-11-10): the verifier
  replays every imported module, which the local peak under-counts. `gram` imported 709 entry statements
  and was killed four times at ~7,450 MiB, and each split only made it import more. A piece like that
  needs its imports grouped under a layer of intermediate statements (rows of a matrix, say), not a split;
  calibrate_pieces says so when it stops for a person. The same flat shape cannot be cut by forcing
  mid-chain lemmas either. Before publishing, add the row lemmas by port patch and force them with
  `config_set.template_forced`; after (an edited patches file is refused), publish the rows by hand with
  `publish_standalone.py`, each proved from its entries and the aggregator from the rows, submitted with
  `submit_solution.py --carve DIR` for imports only the carve holds (q172).
- **Kernel computation is invisible to the cost model** (`decide +kernel`, `native_decide`) and is the
  usual cause of a slow item: see **Kernel time** under "Slow or odd failures".
- **`accept_over`** in pipeline.json excuses an item (`bundle:NAME`, `piece:NAME`) under a 200 s cap. For
  a bundle a few seconds over that few items import it is the cheap exit; a split round costs a full
  `gen` plus a re-measure (q154: about 8 h). Calibrate warns when an excused bundle gates 5 or more items.
- **A slow bundle is split alone by itself. Calibrate stops on one splitting cannot shrink**, profiled and named
  by its declaration: serialization-bound (name the type's large sides with `abbrev`s by post-carve patch,
  oaiq-124), kernel-bound (rewrite it, or `cost_factors` + `accept_over`, oaiq-092) or elaboration-bound.
- **Slow pieces made of private lemmas are not a cost-model error** (q143: re-planning twice took `time_scale`
  from 1.2 to 5.6 while the same pieces stayed over). If the same pieces are over after each re-plan, restore the
  first `time_scale`, add their private `keep` entries to `promote_private` (`config_set`) and re-plan once.
- **Compiles on a second machine**: with `~/.config/p2m/remote-lean.json`, clearly fast compiles go to another box
  over ssh; failures and slow items are redone here. `python3 p2mlib/remotelean.py status` says what it did.
- **Slow readings are timed twice**: with `~/.config/p2m/timing-core.json` (bosgame), carve_measure times an item over
  80 s once more on a reserved core, free of the machine's load, and counts that times 1.2 (`p2mlib/timingcore.py`).
- **One wild reading is the machine, not the piece** (q138: 1,595 s for a piece that takes 2.2 s alone). By hand,
  re-time a lone outlier with `lean -j1` and the carve's `olean/` ahead of LEAN_PATH (the toolchain's `lean`
  directly: `lake env` resets LEAN_PATH).

### Overlap mode: bundles and statements publish while the pieces are measured

On by default (`--no-overlap` opts out). With `--publish`, the bundles and statements are measured, calibrated
and checked first, then published by a background unit `carve-pub-<hash>` (output `logs/publish_early.log`,
progress `publish/PROGRESS.log`) while the driver measures the pieces and releases them in batches. Write the forced
statements' prose and the goal's and forced pieces' explanations before the start: the streaming `check_text`
covers pieces too, one missing file releases nothing, and writing it later needs a driver restart (q888, q902).

- **What is sent is frozen** (`DIR/published/`; config `frozen`, `forced` and `template_forced`, kept in
  `pipeline_state.json` `auto_config`): a step that would change a published file stops. A second publisher exits 3
  while the background one runs.
- **After a failure** (a piece that does not compile, a missing explanation, a slow piece) the driver stops and
  the publisher goes on. Fix and resume as usual.
- **A slow piece is measured once more, then split alone** (`carve.py split-piece`): lemmas it keeps become new
  statements, and nothing else is re-planned. By hand: `carve_pipeline.py DIR --split-piece NODE[=PARTS]
  --publish --detach`. It stops for a person when a piece is still over after its split, or its statement alone
  takes half its time (the type is the cost: `abbrev`s cannot be added to a live statement; `theorem
  _root_.solution` halves the serialization). Remedies then: `accept_over` (`piece:NAME`, under 200 s),
  `--split-piece` with more parts, or forced lemmas.

## Slow or odd failures: what to try first

Profile before forcing or splitting anything.

- **0. Slow "process pre-definitions"** (code generation; `noncomputable section` does not help):
  `config_set` `noncomputable: true` (q684: 448 s to 142 s). A `deriving` over such a def then
  fails `dependsOnNoncomputable`: wrap the derived types in `noncomputable section` by post-carve patch.

- **0b. A bundle stalls at its end, after its last declaration** (q685, Packet10: over 20 min). When it writes the
  olean, Lean walks the statement of every public theorem twice (`LibrarySuggestions`: SymbolFrequency, SineQuaNon);
  it skips private and internal names, and every proof-valued `def`. A bundle deprivatizes the private theorems it
  keeps, so a private junction theorem with a huge statement is walked there. `config_set` `keep_private_theorems:
  true` keeps `private` on those that no other file of the plan names (`carve.private_theorems_kept`). A forced
  theorem is published under its public name, so its statement is walked in its piece and in every solution.

- **1. Serialization.** `lean -o x.olean -Dprofiler=true FILE` (with
  `LEAN_PATH=<carve>/olean:$(lake env printenv LEAN_PATH)`). Profile the `chk/` file whose name matches
  the current plan: earlier plans' files stay there (oaiq-078). If `.olean serialization` dominates while
  elaboration is fast (oaiq-075: 316 s of 328, `sorry` just as slow), the statement's *type* is huge:
  print `Expr.sizeWithoutSharing` per binder (`forallTelescope` in a `#eval show MetaM Unit`) and of the
  body. Only declaration *types* cost; the same term in a proof or a definition's value is cheap.
  - Remedy: `abbrev`s naming the large sides or subterms, in a bundle (in the same `attribute
    [-instance]` context as the stubs), and the statement restated with them; its piece starts with
    `unfold` of them, and importers still work (even `with_reducible exact`). When the large part is the
    conclusion under binders, name the *whole conclusion* as a `Prop`-valued `abbrev` taking the binders
    (q140: serialization 316 s to 0.4 s; an `abbrev` of the subterm alone only halved it). Give the
    `abbrev` a type ascription and copy every instance binder the statement has (`[IsClosed (B : Set
    _)]`), else importers stop matching.
  - Where the type cannot shrink (a frozen statement), declare OpenAI's theorem directly as `theorem
    _root_.solution` instead of `<name>_oai` plus a `solution` copy: it halves the serialization.
  - The same holds for bundles (oaiq-124: 92 s to 55 s with an `abbrev` in the same bundle).
  - A *statement* over the limit stops calibrate: it publishes, but every verify that imports it times
    out compiling it. Never `forced`: the item is already one small proof.
- **2. A slow tactic.** `lean -Dtrace.profiler=true -Dtrace.profiler.threshold=20000 FILE` names the slow
  tactic with its position; plain `-Dprofiler` gives only the cumulative "type checking" (oaiq-074: a
  53 s `fun_prop` goal, fixed by `Real.continuous_exp.aestronglyMeasurable` as a term). Cheap gains
  (q159): explicit-function `comp_left` terms, explicit terms for `nlinarith`/`positivity`.
- **3. Many small lemmas, no heavy declaration.** Force two or three mid-chain theorems (`forced`, chosen
  by transitive-closure size at about 1/3, 1/2, 5/6 of the total; oaiq-074). For chains of `decide
  +kernel` theorems, force every kernel theorem the piece keeps, or an evenly spaced fraction
  (`~/claude/p2m-standalone/openai-ports/oaiq-047/resplit_prep.py`; oaiq-047, -084: 97–186 s pieces
  became 85–97 s and all passed), and in a kernel-heavy carve do it at the first plan rather than after
  the verifier's timeouts. Big carves take time: a 1,300-module carve took about 20 driver restarts and
  two days (oaiq-050).
- **Kernel time.** `lean -Dtrace.profiler=true -Dtrace.profiler.threshold=4000 FILE` prints `[Kernel]
  typechecking declarations [X]` lines (oaiq-092: single declarations at 23–474 s, which no bundle split
  can fix). Rewrite the heavy declaration by patch, else `cost_factors` + `accept_over`. The usual cause is
  one object in two spellings, or a local `let` under a projection or coercion: the kernel compares applications of
  an ordinary `def` argument by argument but unfolds reducible ones and heavy types (cohomology, `TensorProduct`,
  quotients) first. State the function up front; drop the `let`; prove the step over *variables* and apply it once;
  or wrap the proposition in an ordinary `def` and ascribe (`have r : At args' := r0`) (q876: 20 pieces at
  150-700 s; q904: 138 s, 16 GB to 3 s). Kernel pieces are load-sensitive: profile any
  kernel piece over ~30 s. In a kernel-heavy development, force the source's own block or merge lemmas at
  the first plan (oaiq-114).
  - A `decide` on `Finset.card` or Finset equality over a long `List.toFinset` is quadratic in the
    kernel. For a sorted list, prove `Nodup` from a strict chain (`List.IsChain (toLex · < toLex ·)` by
    `decide +kernel`, `List.isChain_iff_pairwise`) and use `List.toFinset_card_of_nodup` (85 s to 0.3 s).
  - A flat certificate chain (one aggregator over many `fin_cases` leaves): **Many imports are their own
    memory cost** under "Measuring and calibrating".
- **A slow, memory-heavy piece with a short tactic proof** (oaiq-123: 281 s, ~22 GiB): compile it with
  `set_option debug.skipKernelTC true in` on the theorem. If that makes it fast, the kernel is
  re-evaluating a certificate term a cheap `simp` left behind: rewrite the cached-value lemmas in before
  any arithmetic `simp`. On a loaded machine bisect with `sorry` truncations under `timeout 300`, not the
  profiler.
- **`first` alternatives**: `<;> (first | A0 | … | An)` over many goals elaborates every failing alternative on
  every goal (q903: 79 s, 7.3 GB to 9.7 s once each goal got its own; q888), and in a printed proof alternatives of
  hundreds of KB, or one large term repeated, pass in seconds locally and time out on the verifier (q901:
  `missions/q901-oai-ellipticrh-goal-retry/tools/unfirst.py`; name the repeated term with a `let`).
- **Kernel-bound in one or two terms**: a piece under the limit locally that times out on the verifier,
  elaboration a few seconds and the rest "type checking" (q131). Bisect with `sorry` truncations, two
  variants at a time; splitting cannot help. Try these in a scratch file with `trace.profiler` before
  `cost_factors` + `accept_over` (replacing `rfl` by `simp only` does not help: the kernel checks the same
  defeq):
  - A generic lemma about `compiled c` applied to a constant (`highLoop`) defined as `.seq A B`, with
    hypotheses proved for `compiled (.seq A B)` (q131): move the step into a local `have generic : ∀ {c
    first second …}, c = .seq first second → … := by intro …; subst hceq; exact …` and apply it as
    `generic (c := highLoop) rfl …` (134 s to 0.07 s; no declaration added, plan unchanged).
  - `Procedure.comp` typed `… (g ∘ f)` with a *named* `g` makes lazy delta unfold `g` first (q144): a
    local `compBeta q p : Procedure ea ec (fun a => g (f a)) := q.comp p`, used as `let p := compBeta …;
    exact p` (376 s to under 1 s).
  - An `rfl` between projections of a tuple and of a variable (`delta (T).1 (T).2.1 … = delta (6*x.1) W
    x.2.2.1`): a generic `rfl` lemma over variables, instantiated at the tuple's components
    (`deltaFn_apply (r W G N) : (fun x => delta x.1 x.2.1 x.2.2.1) (r, W, G, N) = delta r W G := rfl`,
    then `….congrFun (fun x => deltaFn_apply …)`).
- **`(kernel) deterministic timeout` where the elaborator accepted every step** (oaiq-068): typically a goal
  equating `f a i₁` with `f a i₂` for two proofs of a Prop-valued instance argument. State the irrelevance as
  a lemma, `@f … i₁ = @f … i₂ := by cases Subsingleton.elim i₁ i₂; rfl`, and chain with `.trans`. Other
  causes: `_` arguments left for the kernel at a junction of two lemmas (write them out, q855); in a bundle
  only, a `rw` with a lemma whose sides take different instance paths (state the equation as a `have` with the
  goal's instance, q852). Bisect by `sorry`-ing the tail of the proof (about 40 s a trial; three variants in
  parallel).
- **Certificate ports: `decide +kernel` lemmas** (oaiq-098, q152). The cost model weighs what a
  `decide` declaration names, and a re-plan (`--from plan`) splits such bundles itself: don't force each
  lemma. `promote_shared` promotes a theorem
  whose extra copies, cost × (pieces keeping it − 1), reach one piece budget: use it when pieces sum to
  several times the build time. Never `kernel_lemmas_in_bundles` ("Bundle shape").
- **Closure chains and closure bytes.** `plan`, `check` and `calibrate` warn on items with a long or heavy import
  closure, and before the first publish stop on one over both learned closure limits (pipeline.json
  `closure_stop`, `closure_limit`). In October and early November such closures timed out on cold workers (q152,
  q257, q149). Since then the GRHLean star carve (2026-11-28) published all 380 bundles, the deepest importing
  372 of them (9,356 s measured, 1.82 GB of .olean), so the verifier evidently no longer builds the whole closure
  inside an item's 300 s. dbenbenn agreed (2026-11-29) to make `closure_stop` "off" the default once one more
  large carve agrees. If bundle publishes do slow down or time out, re-plan the unpublished part with its lemmas as
  statements (the live bundles `frozen`) instead of pushing it through.
- **The CoeT WA: "failed to synthesize CoeT … timeout at `typeclass` (20000)"** (opus-kadison, oaiq-039,
  q129). For some polymorphic statements the verifier's plain type comparison fails and its `CoeT`
  fallback times out on a heavy type. carve_measure's local check
  reports such a piece. The cost is the type's unshared size (q129: 18.9M nodes failed, 8.5M passed);
  COE_CHECK prints `sizeWithoutSharing`. Remedies, in order:
  1. **Shortcut instances** for the carrier's algebraic classes, in a bundle the statement imports (a
     post-carve patch): `instance (priority := high) q129Monoid : Monoid (TracialQuotient τ l) :=
     inferInstance`, plus `StarMul`, `Ring`, `Algebra ℂ`, …, in a `noncomputable section`. q129's
     statement fell to 2,613 nodes. Try them in slow pieces of the family first (pieces are not frozen):
     they cut three pieces' kernel time from 306 s to 170 s.
  2. **State it monomorphically** if every importer is. Config `monomorphic` writes the listed
     statements and their whole pieces at universe 0 (`carve.monomorphize`) and `solution` without
     universe parameters, so the fallback never runs; when the goals are stated over `Type`, prefer it to
     folding (q151). Keep the set consistent: a live polymorphic statement's piece needs its imports
     polymorphic (fold the CoeT ones among them); every other CoeT statement and its unpublished
     importers up to the goals go in `monomorphic`, with the pieces of live `Type`-only importers. Compute
     it on the folded plan and iterate (folding changes imports); q151's script is in its RESUME.md. Set
     it before the first publish: `gen` stops if it would change a frozen stub (q240).
  3. **Fold, last** (folding makes the importers' pieces slow). `carve.py fold CONFIG NODE…` (config
     `folded`) folds the statement into every importer's piece, whose live statements stay; only those
     pieces are resubmitted, through split_run with a `comparisons/` note on each, since the old sketches
     are live. Fold the whole CoeT set at once (q240: one fold at a time promoted new polymorphic
     statements in the importers each round), and deprecate the folded statements that went live
     before the fold once the carve is done; they stay Open orphans otherwise. Regenerate pieces of a
     published carve with the carve's own snapshot (pipeline_state.json `snapshot`): a newer carver emits
     more `attribute [-instance]` lines than the frozen stubs have. Write the `comparisons/` notes *before*
     resuming.

  CoeT failures come in families: after `measure_pieces` fails, list every FAIL of the run (`awk
  '$1=="piece" && $4=="FAIL"'` from the run's `====` line) and treat them together (oaiq-122).
  **Pre-screen split points on a CoeT-prone family** (C*-algebra or Hilbert-space towers; q160): before
  the first `--publish`, read every candidate's `Expr.sizeWithoutSharing` with `#eval` from one Lean file
  importing the built port (it equals COE_CHECK's number). Every failure was ≥ 2.6e7 nodes and every pass
  ≤ 3.2e6 (q129: 1.9e7 failed, 8.5e6 passed): put every theorem over 1e7 in `config_set.no_promote`.
- **Platform lexer timeouts** ("Token scanner timed out after 10s", "Import parser timed out after 5s") are
  usually platform load and retried automatically, **unless the file has very long lines**: the scanner's time
  grows with line length, not file size (lines up to 65k characters went live; 72k and up failed over and over).
  `gen` breaks long lines itself where Lean ignores columns and prints `LONG LINE file:n` for what is left: break
  that one by a post-carve patch (the exact line as `literal_old`, the line-broken text as `literal_new`).
  `split_run` refuses an item with a line over `leantext.SCANNER_LINE_LIMIT` (RUN.json `"allow_long_lines":
  [ITEM, ...]` sends it anyway). `scripts/wrap_carve_lines.py CARVE_DIR [--go]` wraps the items of an existing
  carve that are not yet live, checks them, and prints the `--reset` a stopped piece needs. Do **not** `--reset` a
  stopped *bundle* you fix by patch: its terminal state is what thaws it for `gen`, and split_run resends it once
  its text changes.
- **Heartbeat timeouts on the server.** A bundle or piece that compiled in `measure` can still hit the verifier's
  `maxHeartbeats 200000`. split_run raises it and resends once by itself; a second failure waits for a person.
  See verifier-failures.md, "A heartbeat timeout the local build never shows".

## Publishing

- **The pipeline runs publish-prep, prose-template and check-text**; write by hand only what it lists as "needs
  written prose". check-text checks the explanation rules, that every backticked name exists, and that no stub
  contains a comment. So write bundle names in full: a backticked prefix such as `` `OAIQ030L…` `` is NOT FOUND;
  write "OAIQ030L000 to OAIQ030L035" without backticks. Credit OpenAI and the result family in every
  description and explanation.
- **Template prose for intermediate items; written prose only for the goal and the forced named
  results** (dbenbenn 2026-10-24). The templates (from `DIR/oai_meta.json` and the plan) make no mathematical
  claim the Lean does not show. A rerun regenerates only unchanged templates and keeps written prose unless
  `--force`.
- **Missing prose stops `check_text`** and the dry run, naming the files to write. In overlap mode write all of it before starting ("Overlap mode").
- **A patch `why` lands in the piece's explanation**: write Lean names in it in backticks, except a lemma our
  Mathlib lacks, which check-text looks up and stops on. Once publishing has started an edited patches file is
  refused, so fix the text by hand in the generated `publish/explanations/*.md`, which the template keeps.
- **The `names` step**, right after `gen`, stops on a planned name that is live with other text: then a
  `statement_suffix` and `--from plan`, or extend the earlier carve ("After publishing").

## After publishing: re-splitting, extending, overlapping carves

- **Overlap-mode carves freeze themselves**, and a slow piece is split alone ("Overlap mode"). The recipes below
  are for a piece the automation hands back and for real verifier timeouts. Statements the early-publish plan
  wrote into `published/lib` but never sent are locked too: with no publisher running, move the unposted ones out
  of `published/lib` (keep a backup) before the `gen` that should change them (q151).
- **Splitting one stopped bundle by hand after publish_early** (q172):
  1. Let the publisher end, or (on a HOLD from a worker) stop it and the driver: a running publisher
     locks every unsent item of its plan.
  2. `carve.py split config.json work/times.json --limit 55 --only X`. When the parts form a chain, the
     top part keeps the name X and no importer changes; otherwise the tool writes the changed importers
     into `pipeline.json` `thaw`. The old plan is kept as `work/plan.pre_split[.N].json`.
  3. Copy `out/lib` aside, then run `carve_pipeline.py DIR --upgrade --publish --detach`.
  4. Diff out/lib against the copy: only X, the new parts and any thawed importers may change. A posted
     importer cannot change, so that case needs a re-plan.
  5. split_run sends X again by itself, since its text changed after it stopped.
- **Re-split one item after real verifier timeouts** (two or more on a bundle or piece). Keep everything
  live as it is: in `pipeline.json` `config_set`, set `frozen` = {`plan`: a copy of the published
  plan.json, `bundles`: every live bundle, `lib`: `publish/out/lib`} and `forced` = the live intermediate
  statements plus the new ones you want (without the live ones the planner re-chooses intermediates by
  cost, dropping live statements: oaiq-071). Then `--publish --detach`: `--publish` always re-enters
  split_run, and an item stopped for a person whose file changed since is sent again by itself. `gen`
  needs each frozen bundle in `Definitions/`: `fetch_theorems.py --names Definitions.Def_X` (or the bare
  `X`). `prose-template` skips `forced` nodes; for a mechanical split, generate the prose on a scratch
  copy with `forced` emptied and copy the files back.
- **A re-plan only reshapes what is not live.** `plan` refuses one whose new statement is imported only by live
  pieces (it would stay an Open orphan): put it in `no_promote`, or write a `comparisons/` note to resend that
  piece. A hand re-plan after publishing: diff the new pieces against `publish/plan.json` first.
- **Post-carve patches on frozen files.** A frozen item the run state shows stopped (not live) takes post-carve
  patches. A patch whose only match is a live frozen file fails a full gen ("PATCH ON A FROZEN FILE ONLY").
- **After renaming published items** (config `statement_suffixes`), run `split_run.py RUN.json` without `--go` and
  check the renamed items appear under "would send now" (q151).

### Extending a carve

- **Extending a published carve** (a new statement after the first bundles are live) is the normal path:
  a second carve with the live bundles under `frozen` (`plan`: the first carve's plan; `bundles`: their
  names) and the live statements under `external_theorems`, then plan, gen, measure and `split_run.py` as
  usual, with a fresh run state.
  - **gen** writes each frozen bundle byte for byte from its published copy (`frozen.lib`, else the
    workspace's `Definitions/` via `fetch_theorems.py --names`) and refuses when there is no copy.
  - **split_run** starts every run (and the read-only dry run) by looking up every item of the plan on
    the platform and adopts each one live under its name with our text, without needing its prose. A live
    name with other text stops the whole run before anything is posted.
- **A later target of an already-carved family** (oaiq-057): extend it with the earlier carve's plan,
  bundles and lib as `frozen`; the planner takes the frozen plan's `external_defs` as its own.
  Not handled: a frozen bundle that imports one of the old carve's statements (then use a fresh
  `statement_suffix`).
  - **Clashing `Def_` bundles.** Each comparator file of a family carries its own copy of the shared
    declarations, so two goals importing different `Def_` bundles usually cannot share a frozen bundle (q228,
    q236, q240, q245: hours lost each). `config` and `plan` stop on such a clash, but only once the port
    is built (q897: a day): compare the published sources before porting. Then carve fresh under a
    `statement_suffix`; or, when the new goal's solution uses only a few results of the old development (read
    its calls), publish a bridge statement mentioning neither bundle (definitions unfolded into Mathlib
    terms), prove it in the old bundle's world, and the goal from it (q245: minutes, not a 513-module
    re-carve). If the comparator's proof calls one theorem that mentions neither bundle, that is the bridge, and a
    second target of the first carve (q896).
  - `defs` must hold every `import Definitions.*` of the targets' stubs; the `Def_` bundles those
    import come along by themselves.
- **Extending a carve that is still publishing** (q900): besides `frozen`, set `config_set.parents` =
  `[{"plan": …, "state": run_state.json}]`, so the publisher waits for the parent's items and never sends them.
  The parent's pipeline hashes its port folder: put new modules in a folder of your own that imports it, with
  `prefix` = `"Solutions.NEW,Solutions.OLD"`.
- **Two parents at once** (q902): `frozen` takes one plan, so merge theirs (`openai-ports/BSD/tools/merge_parents.py`),
  refreshed with the bundle texts before every `gen`, and run `carve.import_closures` on the result: a stale entry
  makes a cycle no file has (`calibrate` crashed after 2.5 h).
- **Extending another carve's frozen plan** (oaiq-088): a private node name embeds the old port folder
  (`_private.Solutions.OAIQ038_FA…`): rewrite the frozen plan's folder name to the new one, or a spurious
  import cycle appears. `plan` leaves out `external_theorems` entries outside the new graph, with a note
  (q260).
- **Extending a split whose bundle another carver made** (the zero-divisor K(G,1) clause): `carve.py`
  with a `frozen` bundle from an old per-mission carver produced pieces that imported none of the new
  bundles. Instead: merge the whole port (`build_solution.py`), drop by exact full name every declaration
  the published bundles define (list them with a Lean `#eval` over `env.constants` filtered by module) and
  every published statement, import those, rename OpenAI's copy of the target, then `prune_solution.py`.
  Traps: a bundle name can capture a bare name the port meant at the root (`GraphPresentation.Group`
  captured `[Group G]`; write `[_root_.Group G]`); `prune_solution.py` drops `include` lines after kept
  `variable` lines and keeps `variable` binders that mention pruned variables (repair script:
  `p2m-standalone/openai-tfzd-kg1/fixup.py`; fold it into prune_solution next time it bites).
- **Overlap with someone else's published work** (oaiq-067): `pipeline.json` `defs` replaces the list
  derived from the targets (keep the goal's own `Def_` in it); earlier published statements go in
  `config_set.external_theorems` (`{lean name: "Theorems.Thm_<name with _>"}`) after `fetch_theorems.py
  --names`; a clashing bundle is as above. Another user's *stalled* carve of the same goal (oaiq-082:
  a SKETCH_ACCEPTED reduction to Open leaves nobody proved): do not extend their leaves; carve under a
  `statement_suffix` and add the second decomposition, its goal piece sent with a comparisons note.
- **A goal someone else has already proved** (oaiq-068): split_run's piece is refused by the live-proof
  guard and waits. Read their proof; write `<carve>/publish/comparisons/<slug>.md` (beside
  `explanations/`), "Different from <id>: …" or "Same as <id>: …", and resume `--publish`: a "Different"
  piece is sent with that reason, a "Same" one is settled unsent.

## Retrying an earlier attempt

- **Read references for the symptom first.** A blocker an older batch recorded as "untried next steps"
  may have a documented remedy by now (oaiq-118).
- **Repairs left only in the workspace** (q147) are overwritten by any re-port, and a changed
  patches file re-ports even under `--keep-port` (q260: 14 repaired modules lost). Run `mkpatches.py` as
  each wave of repairs is done, before any resume. Start a retry by compiling
  the modules the last build log says failed; if they now pass, compare their mtimes with the log, diff
  against a pristine scratch port (`oai_port_modules.py … --ws SCRATCH`, on the carve's own snapshot), and
  turn what you find into patches first.
- **Before calling a prover part lost, look in the workspace too** (q157: a complete 746-line part sat
  untracked there). `workspace_audit.py --folder FOLDER` (the name in `import Solutions.<FOLDER>.Blueprint`)
  lists each file as `copy … = <repo path>` or `no-copy`; copy every `no-copy` part into the repo's
  `proofs/` before anything else, and a RESUME that calls work lost names both places it checked.
  `sync_workspace`'s summary counts no-copy files by folder (ports excluded).
- **A carve a full disk killed** (q150): the last log lines are an `OSError: [Errno 28]` traceback in
  `save()`, with a 0-byte `*.tmp` beside intact state files. Check that `pipeline_state.json` and
  `publish/run_state.json` parse, then resume on the carve's *own* snapshot with `--publish --detach`: no
  upgrade, no re-plan. The restarted publisher first looks up every unsent item (2–3 s each).
- **Leaves left Open by unsent pieces** (q129): before assuming a goal's open leaves are hard, check whether each
  has a pending, held or never-sent piece (`publish/release.json`, `held`).
- **A carve published on an old skill with a few broken items**: finish its own `publish/` rather than
  re-planning frozen across many skill versions, since newer graph rules infer needs the published
  bundles never had (oaiq-120). Compile each item against the *published* bundles (`fetch_theorems.py
  --names Definitions.Def_X …`), fix it, and resend with `split_run.py publish/run.json --go --reset
  statement:NAME`.
- **A `SORRY` verdict on a carved piece whose local `#print axioms solution` is clean** usually means the
  server failed to elaborate it (an unknown identifier): compile the submitted source (`GET
  /submissions/:id/solution`) against the published bundles; do not just resubmit (oaiq-120).
- **A goal Open with no open leaves**: `GET /theorems/:id/open-leaves` does not list a Disproved child;
  walk `/decompositions` (oaiq-109).

## Using a ported development inside another mission

- **Import the published bundle plus the accepted carved solution body**, never the `Solutions/OAIQW_*`
  module chain the port was built from: that chain's `Model.lean` redefines what the bundle declares, so
  importing both fails with `environment already contains …` (q167). The accepted carve solution
  (`Sol_<goal>.lean` in the carve's job dir) is self-contained over the published `Def_*` bundle; minus
  its `theorem solution` it is a drop-in module. Copy it into the mission repo's `proofs/` at once
  (viterbo-mission `proofs/capacity/OAIEngine.lean`), since the job dir is scratch.
- **Some published OAI bundles cannot be imported together**: `Def_OAIQ075A0xx` (Stinespring) clashes with
  `Def_KadisonRingroseSupport2` (`environment already contains OAI.PopaTypeII.AbelianProjection`). Before
  building a route on two ported developments, check that one file importing both compiles.
- **An "opaque" constant in an OpenAI existential is usually a chain of numeric cutoffs** (q339): trace
  each `∃ R`/`∀ᶠ` to its numeric inequalities (regex `∃ \w+ : ℕ, … ≤` over the published statements; a
  search for `∃R` alone missed `∃ qH`), prove them at an explicit cutoff, and publish `*_explicit`
  versions, before recording "blocked: constant not comparable".
- **OpenAI's stack-machine library is published**: `Realizes`, `RunsPoly`, `realizedMachine` in
  `Def_OAIQ241TT000`–`014`. A wrapper for another input encoding took one prover about 20 minutes (q339;
  q276 had called machine statements blocked for want of it). For `TM2ComputableInPolyTime` goals the published
  `Groundwork.PolyT` calculus (`Def_ToTuring_*`) proves `PolyT f` of an ordinary Lean function mostly by `fun_prop`;
  `missions/q907-stoc7-round-optimal-statistic-retry/proofs/Bridge.lean` gets from it to TM2 (two earlier rounds
  had called the goal a programming job). `fp` for a machine layer before building one.
