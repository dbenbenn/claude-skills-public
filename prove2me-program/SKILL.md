---
name: prove2me-program
description: Companion to the prove2me skill for machine-code (program) missions on prove2.me — verifying compiled AArch64 object code against a specification on the republished DeepMind semantics. Covers choosing and provenancing the binary, exporting it to a bundle (rust-obj2lean), writing contracts (placements, hooks, LinkOk, stack frames, registers, data, stack guard), executing every contract on the semantics before stating it, what the source audit is for when the object is a binary, milestone granularity, non-vacuity, and proving. Load it together with prove2me whenever a mission, milestone or standalone statement is about a binary, object file, library function or machine code.
---

# Machine-code missions on prove2.me

This skill adds to `prove2me`; it does not replace it. Load both. `prove2me` owns everything the
platform does (rulebook sync, the algorithm, read-backs, source audits, the gap review, Draft,
Submit, the queue, after-launch care), and every rule there applies here unchanged. This file holds
only what is different when the formalized object is compiled code. Where the two seem to disagree,
the difference is written here on purpose. If it is not, `prove2me` wins; fix this file.

Missions so far, each with its repo (RESUME.md, ITEMS.md, DECISIONS.md, `checks/`):

| Mission | Object | Repo |
|---|---|---|
| zlib `crc32_z` | our zig build of zlib 1.3.1, one block | `~/claude/zlib-crc32-aarch64` |
| x25519-dalek | DeepMind's libsignal object, 19 blocks | `~/claude/x25519-dalek-aarch64` |
| BoringSSL Poly1305 | our build; parked | `~/claude/poly1305-boringssl-aarch64` |
| libsodium Poly1305 | Debian's released `libsodium.a` objects | `~/claude/poly1305-libsodium-aarch64` |
| AES-GCM pilot | Debian OpenSSL 3.5.9 `libcrypto.a` assembly objects | `~/claude/aes-gcm-pilot` |

Shared packages: the AArch64 semantics (`~/claude/arm64-semantics-p2m`, 56 `Def_Arm64_*` bundles,
namespace `Arm64`, public, plus the ten `Def_Arm64V2_*` CPU-feature bundles) and libc contracts plus link sanity and the
address bound (`Def_Musl_StringContracts`, `Def_Musl_ExternHooks`, `Def_Libc_ExplicitBzero`, `Def_Glibc_*`, `Def_Link_LinkOk`,
`Def_UserSpace_Addr`). The libc bundles, the glibc sources they follow (`libc-sources/`) and their differential tests
(`LibcTests/`) are public in `arm64-semantics-p2m` (dbenbenn 2026-12-01: "the strtoul and other libc formalization
belongs in the public repo"); their publishing records stay in `~/claude/p2m-standalone/arm64-libc`. A mission's own
pre-Draft checks (contract executions, frames, end-to-end runs) stay in its private repo.
Upstream is google-deepmind/code-verification (Apache 2.0): keep its headers, mark our changes,
credit it. No further permission is needed.

## The shape of a line of work

- **Two missions per target.** Mission A is the mathematics or the specification (a paper, or an
  RFC when there is no paper: Bernstein 2006 for X25519, Bernstein 2005 for Poly1305,
  Kadatch–Jenkins for CRC). Mission B is the code, with a bridge milestone into A (the RFC function
  equals A's object). Important code may be formalized **without a paper**; the RFC or the source is
  then the specification.
- **Existing verification does not rule a target out.** DeepMind already verified x25519-dalek; it
  still went on prove2.me, carved into milestones. Credit prior work in the description.
- **Pilot first.** One routine, plain tactics, proved locally, before any item list: it tests opcode
  coverage, the export, and whether the proof method scales (`crc32-pilot`, `poly1305-pilot`).

## Choosing the binary

- **Prefer a released binary over our own build.** dbenbenn's rule (2026-11-25): compiled code is
  left untouched. A distribution's object (Debian's `libsodium-dev` → `libsodium.a` → `ar x`) is
  what users run, and verifying it also checks that the release is not tampered with. Do not strip,
  relink or edit functions to make the export or the proof easier: removing libsodium's keygen
  functions with `llvm-objcopy` was rejected.
- **Our own build** (when no release fits): zig cc with the flags `rust-obj2lean print-cflags`
  gives, pinned in `Implementation/build.sh`. Watch for libcalls the compiler invents: a zeroing
  loop becomes a `memset` call unless built with `-fno-builtin-memset`. Record the decision.
- **Read the disassembly before designing anything** (`source/*disasm*.txt`): which functions the
  compiler inlined or kept (GCC kept libsodium's `poly1305_update`, so it became a milestone), the
  externs, the data objects, stack frames, the stack protector, PAC/BTI hints.

## The public API and its documented behaviour (before the item list)

(dbenbenn, 2026-12-01, after AES-GCM D: `CRYPTO_gcm128_finish` was stated with a writable tag because only
its internal callers had been looked at; it is exported and documented with a `const` tag, so any program can
pass read-only memory, and the contract had to change during the gap review.) Before designing items, write
ITEMS.md Part 0, one row per function of the object:

- **Public or not, from the shipped artifacts:** in the shared library's dynamic symbol table (`llvm-nm -D
  --defined-only` on the `.so` the distribution ships), declared in an installed header (the `-dev`
  package's `include/`), or neither (internal: `static`, or hidden by a version script). The object's own
  export list is not this: a `.a` exports internals that no user of the `.so` can call.
- **Its documented behaviour, from the documentation the users read**, cited: man pages (OpenSSL's
  `doc/man3`, libc's), header comments, the project's API docs. Every parameter's direction (`const`, so
  callers may pass read-only memory), aliasing allowed ("in and out may overlap"), every failure return and
  its condition, `errno` and other side channels, and limits.
- **Its callers in the program**, for the internal ones: they bound what its contract must give.

This table drives the design: the goal is stated over the public API, **every function a user can call** (dbenbenn, 2026-12-06: "anything a user can call should be covered"; so helpers that are public in an installed header, such as `OPENSSL_malloc` or `ERR_put_error`, are in the goal too, not only milestones); a public function's contract covers
its documented behaviour, including failures and read-only arguments, whoever calls it inside the library;
an internal function's contract only has to serve its callers (prove2me-program, Milestone granularity).
Record where the binary is stricter or looser than the documentation; those are the notes the gap review
otherwise rediscovers one at a time.

## Provenance and the bytes

The bundle must hold the shipped code, and that is checked mechanically:

1. **Provenance chain** for a released binary, written up in `Implementation/<dist>/PROVENANCE.md`:
   archive key fingerprints from the distribution's key page → `gpgv` on `InRelease` → the
   `Packages` index sha256 → the `.deb` sha256 → `ar x` of the named objects, with their sha256s.
   `fetch.sh` redoes and checks every step. Model: `poly1305-libsodium-aarch64/Implementation/debian/`.
2. **Same code as the shipped shared library**: every function of the objects occurs byte for byte
   in the `.so`, except at relocated words (`tools/debian_so_match.py`).
3. **Bundle code equals the objects' `.text`**, and every word decodes (`checks/DecodeAll.lean`:
   count instructions and padding words; an undecodable word is a missing opcode).

## Exporting the object to a bundle

- **rust-obj2lean** (upstream, pinned commit) turns objects into an `Obj.PlacedLib` module from a
  `translation.toml` (objects, `namespace_prefix`, `[placed] placed_only`, `exports`). It needs a
  Rust toolchain and zig on `PATH`; see the mission RESUMEs for the store paths that worked.
  `--placed-witness` synthesizes a concrete placement (useful for the non-vacuity proof).
- **GCC branch-protection objects** carry `.note.gnu.property`; upstream rejects it. Build the
  patched exporter with `arm64-semantics-p2m/tools/rust-obj2lean/build.sh` (skips `SHT_NOTE`;
  offered upstream as issue #6 — PRs there are limited to collaborators).
- **`.data.rel.ro` is read-only** in the patched exporter (second patch, 2026-11-29): the object
  marks it writable only for the loader's relocations, and `PT_GNU_RELRO` protects it before any
  code runs. Unpatched exports (AES-GCM Debian's `PlacedObj`) give such a table, e.g. a `static
  const` method table of function pointers, to the contracts as writable memory; say so in the
  Formalization scope. The tests need `CFLAGS='-D_GNU_SOURCE -std=gnu11'` for the unicorn
  dev-dependency under Nix's gcc; two sandboxed-build tests fail offline before and after.
- **Prefer a single-block `PlacedLib`**: link the objects into one text block. A `MultiPlacedLib`
  gives hooks per block, and a hooked extern called from another block then has no usable hook;
  the libsodium multi-block export was unusable for that reason. DeepMind's x25519 object is
  multi-block and its contracts use no hooks.
- **Make it publishable**: `tools/inline_bytes.py` (copy from the libsodium repo) replaces each
  `include_bytes%` by a byte literal, maps `import Arm64.Trusted.X` to `Definitions.Def_Arm64_X`,
  drops the `IncludeBytes` elaborator, and adds a modification notice. Nothing else changes.
- **Upstream DSLs are banned** (the platform rejects `macro`/`syntax`/`elab`): a contract written
  in `rust_spec` or `c_type_spec` is published as the term it elaborates to, checked equal to the
  upstream constant (`x25519-dalek-aarch64/elab/`, `arm64-libc/tools/make_contracts.py`).
- **Local lake quirk**: in a project requiring `arm64-semantics-p2m`, a module named
  `Definitions.*` is looked up inside that package; name local object modules
  `<Mission>.PlacedObj` and rename at publication.
- Upstream builds on a newer Lean than the platform: compile everything on the platform's toolchain.
- **A whole executable as bytes: chunks of `Nat`, never one string.** Statements about a 58 KB ELF
  must be computable at the verifier's limits. A hex `String` literal costs more than 7 GB to read one
  byte back in the kernel (q758, 2026-12-11). Encode the file as 256-byte little-endian `Nat`
  chunks, byte `k` as one `getD` and a shift, the file as `(List.range len).map byteAt`, and state
  what the loader makes of it (`ElfImage.parse file = .ok img`, with `img` a literal segment table)
  as a milestone of its own. Contracts then quantify over the literal table rather than `∃ img, parse …`.
  Strip the symbol table (`strip --strip-all`) first: the loader ignores symbols, and they are half the file.

## Writing the contracts

The Spec bundle defines one judgment per kind of function and states each milestone with it.
Model: `poly1305-libsodium-aarch64/lib/Def_Poly1305Debian_Spec.lean`.

- **The judgment.** `internalOk fnName spec`: `fnName` is a symbol of the block, and for every
  placement `pl` with `lib.Placeable pl`, the guard and link hypotheses, and every hook table
  `externs` meeting the hook conditions, `subroutine_ok (lib.program pl externs) (lib.fnAddr pl
  fnName) (spec pl)`. `publicOk` adds `fnName ∈ lib.exports` and lends the data objects (below).
- **Link sanity: always assume `Link.PlacedLib.LinkOk lib pl externs`** (bundle `Def_Link_LinkOk`).
  Upstream `Placeable` checks only that relocations fit. In the semantics a branch to an extern's
  address runs the hook of the *first* extern listed there, while a contract assumes hooks by name:
  with `crypto_verify_16` and `sodium_memzero` at one address, two published libsodium statements
  were false (disproofs 0deb3f8b, 13e72391). `LinkOk` gives what a real link gives: externs at one
  address share a hook, no extern inside code or data, data objects disjoint from each other and
  from code.
- **Hooks for libc calls use the shared contracts**: `HookSat externs "memset"
  VerifiedLibraries.Musl.cryptoMemsetSpec`, `HookSat externs "sodium_memzero"
  Libc.explicitBzeroSpec`. Never invent a mission-local condition when a shared one exists; add a
  missing one to `arm64-libc` (with its own non-vacuity proof) and import it. These `cExtern`
  contracts let the hook use **4096 bytes below the stack pointer it is entered with**.
- **A shared libc contract states the function's whole documented behaviour**, not the part this caller
  needs (dbenbenn, 2026-12-01): `errno` (as an owned cell at the address `__errno_location()` returns),
  every failure return, locale dependence, every input the standard defines. A contract narrowed to one
  caller (`strtoul` without overflow, `getauxval` only for present types) needs a `_v2` the first time
  another mission cares, and published bundles freeze. Check it against the standard's text and the C
  library's source (glibc and musl), and execute it against a real build where one runs.
  `zig cc -target *-musl` is not musl for this: zig 0.16 links its own allocator and string functions
  (`lib/zig/c/*.zig`; `iconv` and the multibyte functions are still musl's). Link a real `libc.a` and check
  with `nm` that `__malloc_alloc_meta` is there (`arm64-semantics-p2m/LibcTests/pthread_malloc/run.sh`).
- **Bound addresses where the code needs it: `UserSpace.Spec.within S`** (bundle `Def_UserSpace_Addr`
  in `arm64-libc`; dbenbenn 2026-11-29, after AES-GCM B's 2^63 disproof; scoped 2026-12-02: "use
  UserSpace if it's necessary to bound pointers … leave it out whenever it's not necessary"). The
  model's memory is a flat 2^64 space, and a region wraps (`InRegion`), so an unbounded contract
  admits buffers no Linux process has: the semantics' own loader and `mmap` stop at 2^48. Use `within`
  when the code's behaviour depends on where a buffer lies: a compare of two pointers, especially with
  a signed condition (`b.ge`/`b.lt`/`b.gt`/`b.le` after `cmp` of pointers), pointer arithmetic whose
  overflow matters, or a callee contract (a hook) that itself needs the bound. When the code compares
  only lengths and counters (BoringSSL Poly1305: none of the above in the disassembly, M1 proved
  without it), leave it out: the unbounded statement is stronger, and the description's Formalization
  scope says the contracts bound no address and why. Executing the pointer edges (next section)
  decides which case you are in. `within` bounds the bytes the *precondition's heap* owns or reserves,
  not the whole memory: a hook contract preserves only the caller's own heap, so a whole-memory bound
  could not be re-established after a `memcpy` call, while this one follows from what the caller owns.
  `UserSpace.range_of_owns` gives each owned buffer's `b + n ≤ 2^48`. For an address the contract does
  not own (a code placement base), use `UserSpace.Range`. A hook contract that hands back fresh memory
  (an allocator) needs `within` on its postcondition too, or callers cannot pass that memory on. It
  excludes top-byte-tagged pointers (the model translates no address); say so in the Formalization
  scope.
- **Stack frames are read off the disassembly** and owned in the precondition (`stackFrame s0 n`).
  A function that calls a hook owns its own frame plus 4096 below the call's `sp`; for a tail call
  the hook enters at the function's own entry `sp`, so 4096 dominates. Write the arithmetic down
  in RESUME.md per function (libsodium: finish 4128, final 4144, one-shot 4320).
  When one stack need is shared by a whole API, state each contract a wrapper calls internally with a
  smaller one: the wrapper has already pushed its own frame (q798, q812).
- **Registers.** `subroutine_ok` already gives the AAPCS64 callee-saved set. Add a register clause
  only where a caller needs more: GCC's interprocedural register allocation lets a caller rely on
  registers a `static` callee happens not to touch (Debian's `poly1305_blocks` keeps `x0` and `x18`
  for its callers). Read the callers' code to find them.
- **Data objects** come from `lib.dataInit pl`; `withData pl spec` lends them to an exported call
  and asks for them back unchanged. A writable C object (non-`const` table) is owned, not read-only.
- **Stack protector through the GOT**: `guardSites` (the `adrGotPage` relocations to
  `__stack_chk_guard`), `GuardUniform pl` (all relaxed or none), `guardRes pl g` (the guard
  readable where the code reads it, relaxed or through a GOT slot). Copy from the Debian Spec.
- **PAC/BTI hints** (`bti c`, `paciasp`, `autiasp`) execute as no-ops in the model. Say so in the
  description's Formalization scope (decided 2026-11-25).
- **State representations.** For streaming APIs (init/update/final), the goal quantifies a
  representation predicate existentially, `∃ Rep, initOk Rep ∧ updateOk Rep ∧ finalOk Rep`, with the
  one-shot stated directly (agreed 2026-11-25). Accumulators are specified by value modulo the
  prime, as the source's comments do, not limb by limb; limb *bounds* are stated, and must be the
  real ones (next section). To split the proof of such a goal, take `Rep` to be the inductive predicate of
  reachable states (start, frame and call clauses, with every entry condition except secrets) and publish
  one statement per remaining clause; prove locally that any `Rep` in the family gives them all, so the
  pieces are false only if the goal is (q805).
- **Name every clause used twice** (prove2me's rule): `MemsetOk`, `GuardUniform`, `StateOk`.
- **Reuse published bundles** for the layout, invariants and tags when a second binary of the same
  source arrives (the Debian Spec imports the clang-era `Poly1305Libsodium_Spec`).

## Execute every contract before stating it

A false contract is disproved within hours by a prover running the semantics; every disproof so
far was something an evaluation would have caught. Before a statement enters a Draft, run it on the
semantics (`#eval`/`decide` on the placed program with a concrete placement) and keep the files in
the repo's `checks/`, listed in RESUME.md. Rerun all of them before the Draft goes out (not yet
automated; do it by hand and say so in the hand-over).

- **End to end**: the exported functions against the specification on many lengths, splits and
  keys (`checks/DebianE2EEval.lean`: one-shot 10 lengths, streaming 8 splits × 2 keys).
- **Every precondition at its edges, including values no caller uses.** A compiler that sees all
  callers of a `static` function may exploit them: Debian's GCC loop in `poly1305_blocks` ends when
  the pointer *equals* `m + bytes`, valid only for multiples of 16. The contract allowed any
  `bytes ≥ 16`, was checked only at 16, 32, 48, 80, and was disproved within the hour (88a8159d).
  Run the boundary, non-multiples (17, 31, 33), and the smallest and largest admitted values. A
  loop whose exit test is `!=` on a pointer or counter signals an unstated divisibility condition;
  a `do … while` signals an unstated nonzero condition.
- **Every pointer at its edges too**: address 0, a buffer ending exactly at 2^63, one crossing
  2^63, one wrapping past 2^64. The model's memory is a flat 64-bit space, so a contract that bounds
  no address admits all of these, which no real process has. AES-GCM Debian was withdrawn twice
  for it (2026-11-28): initkey ignored a null key's refusal, and the unroll8 kernels compare input
  pointers with signed branches (`b.ge`/`b.lt`), so an input crossing 2^63 gets 8 blocks right. Each
  needed only a precondition (`x1 ≠ 0`; `NoSignedWrap a n := a.toInt + n ≤ 2^63`), and each was
  found after Submit by a prover. Grep the disassembly for signed condition codes (`ge`, `lt`,
  `gt`, `le`) after a compare of two pointers. `UserSpace.Spec.within` (Writing the contracts)
  rules out the last three where it is used; run them either way: they show whether it is needed.
- **Bounds against the code's truncations.** Craft extreme but legal states and check every stated
  bound: a limb bound of `2^44` was false (a crafted state gives `2^44 + 16`; `checks/craft_h1.py`),
  and an earlier `h0` bound was false because only some carries are truncated to 32 bits.
- **Contract chains: run each consumer on what its producer's contract admits**, not only on
  states the producer really produces. If `finish` is wrong on a state `blocks`'s postcondition
  allows, either the invariant is too weak or the code is wrong; search for an input that reaches
  the state before deciding which. (One mission goal was false this way, exposing an upstream bug.)
- **Every return path.** List each `ret` and tail call and execute at least one case per path,
  driving callees into their error returns; a post field written late must hold, or be qualified,
  on the exits that skip the write (q511: `taglen = 16` was false on one_shot's callee-failure
  exits; all 424 checks had used fresh contexts). Run every admitted aliasing shape on every
  dispatch path too.
- **Composition, which no run checks.** For each layout a caller's contract (or a helper leaf)
  admits — an argument inside another buffer, split at the callee's chunk boundaries, owned `rw`
  where the callee asks `ro` — write the ghost each callee contract receives at each call. A key
  straddling a chunk boundary met neither callee form (q742), and a helper leaf wider than its
  callee could serve cost four hours and two `--replaces` (q754). Close a gap with a *lent* region
  in the callee (`a ↦ₛ b` returned unchanged; q755, q679) and keep old proofs by deriving the old
  contract from the widened one (q757).
- **Hooks and placement**: evaluate with two externs at one address and with adversarial hooks
  that still meet the hook contracts, to confirm the statement depends on `LinkOk` and nothing
  weaker.
- **Clauses no evaluation reaches**: an existential representation's side conditions (closure
  rules such as "a represented state stays represented when these fields change", invariants such
  as "`mres` ≡ |C| mod 16") are properties of the prover's `Rep`, not of a run, so no execution
  tests them. Check them against each other by hand: build the smallest state one clause forces
  into `Rep` and test every other clause on it. AES-GCM's `ViewStep` (2026-11-28) admitted a context
  one byte past a block boundary with `mres = 0`, which `MresOk` forbids, so `∃ Rep, GcmOk Rep` was
  false; `GcmView` lacked "|C| is a multiple of 16". A caveat auditor caught it, not the checks.
  **Entailment `⊢` in DeepMind's separation logic is exact, not affine**: `P ⊢ Q` means every heap of `P`
  *is* a heap of `Q`. A side condition saying "`Rep` shows these cells" is `Rep env o ⊢ cells ∗ anyHeap`,
  never `Rep env o ⊢ cells`; the bare form, next to an `InitOk` that puts the whole load image into `Rep`,
  made the no-leaks goal unsatisfiable (`ViewOk`, 2026-12-07, found by the bundle read-back).

- **A whole library: a native harness.** `#eval` is too slow once a closure has thousands of words and
  hooks that call back. ChaCha20-Poly1305 (2026-12-03, `chacha20-poly1305-boringssl-aarch64/lean/`) used a
  lake project requiring `arm64-semantics-p2m` by path, the bundles copied in under a non-`Definitions`
  module name, and a `lean_exe` driving `V2.fetchMem`/`V2.execDecoded` with Lean-function hooks: an
  allocator that unmaps on `free` (use after free faults), `pthread_*` with failure injection, a callback
  such as `pthread_once`'s routine run as program code on a scratch stack of its own. Map only the
  contract's footprint, the stack frame exactly as the contract states it. Three traps cost an evening:
  the semantics' memory is a closure chain, one layer per stored byte, so materialize the writable
  regions every few hundred steps and mark the builders `@[noinline]` (the compiler otherwise floats the
  rebuild into the lookup closure and redoes it on every read); serve read-only segments once per call;
  and make the harness refuse overlapping test regions, since the later mapping silently wins (three
  pointer-edge "failures" that day were test layouts, a wrapping output landing on the key).
- **Frames from a static bound, checked by execution.** A linear scan of `sp` adjustments is wrong
  when the compiler places an epilogue before a call site in address order (it gave 5,376 for a
  function that needs 5,456). For single-frame functions take every call as made below the whole frame
  and every tail call (`b`, `br`) after it is released, add 4096 per hook call, follow indirect calls
  through the method tables by hand, and run each contract with exactly that frame mapped.

- **Entry states no caller makes.** A call contract covers every state it admits, and a prover picks
  the worst one; runs from the real call sites see none of them (all seven first draft runs of the
  constant-time ChaCha20-Poly1305 mission returned FALSE, q758-q764). For each contract family ask, field by
  field (`x30`, `sp`, `tp`, the GOT, `errno`, flags, `x18`, `exclFails`, the process status, null pointers),
  "what can an adversarial entry state still do?":
  - *Registers*: `x30` is one of a literal table of return sites computed from the disassembly
    (`chacha20-poly1305-boringssl-ct/tools/return_sites.py`), `sp % 16 = 0` and `sp ≤ 2^48`;
    `ldaxr`/`stlr` need natural alignment.
  - *Regions*: each is bounded (no wrap past 2^64) and apart from the image, the GOT, the thread
    descriptor and the stack, fresh heap blocks included; aliasing is stated as the header allows it. Every
    byte the call reads, not only its outputs, is off the stack it may use (q770).
  - *Secrets*: a call's post-secrets include the stack below its entry `sp` when callers may hold secrets
    in callee-saved registers, and a battery's allowed differences are exactly the contract's (q768).
- **State the environment once, for every call**: one entry predicate and one "kept" predicate shared by
  all call contracts (`EnvOk`, `EnvKept`, `FrozenStatic` in `Def_ChachaPolyCt_Calls`). Clauses spread over
  the families left a new gap in each repair round (q762-q778). Take the libc statics from the disassembly:
  every one the reachable code addresses, syscall wrappers included, is owned by a family, frozen, or fixed
  by the start state (a list made by hand missed musl's `vmlock`, q787).
- **Prove the composition in Lean before the Draft.** No run or read-back sees a post that lacks what the
  next step needs. With the milestones as hypotheses, prove the goal; then, for each caller, every
  callee's precondition and the caller's own post, with each missing clause as an explicit hypothesis:
  the hypotheses left are the gaps (q766, q780: hours, against a repair round per gap). Redo it after every
  bundle repair. The contracts must provide:
  - every state before the return has `sp` at or below the entry `sp` and is outside the driver's `main`
    (`StaysNested`; execute it, `check_below.py`), or no caller can cut its run at a `bl` (q771);
  - a frame clause is local (its own bytes, permissions, metadata), never "every permission in memory
    unchanged" (q776), and every byte a stop state asks back is kept by every family's post;
  - a returned witness list has its shape pinned (nonzero sizes, distinct elements; q786).
- **Audit a representation or loop invariant by hand before publishing it**; the mallocng invariant took
  four editions, each a port of every proof (q811, q812, q837). Check that:
  - each `svc` the code reaches has its abnormal outcomes excluded, and every per-byte attribute it reads
    (`perm`, `anon`, `lazyFree`, …) is pinned, also on memory reserved but not yet used;
  - bytes the start predicate constrains (auxv, `argv`) lie where no frame may write;
  - counts and offsets are bounded, tried at size 0, where no read happens and so nothing fails (q804), and
    every degenerate value the specification accepts (tag length 0, q798) is one the code accepts;
  - it holds at the intermediate states internal contracts expose (claimed but not committed), and each
    post says how every state field a caller reads may change, or that it does not.

A disproof found while the proposal is In review stops the review; `prove2me` says what to do.

## What the source audit is for

(dbenbenn, 2026-11-25, after the Debian libsodium mission.) When the formalized object is a binary,
the paper-era notion of fidelity does not carry over. The object code is in the Lean byte for byte,
so the Lean cannot silently drift from it; the C source and the documentation are untrusted
accounts of the binary. Three things can still go wrong, and the audit spends its effort
accordingly:

- **The bytes.** The provenance chain and the byte comparisons above. Mechanical, no judgement.
- **A statement too strong** is false and gets disproved. That costs a resubmission, nothing worse.
  Prevent it by execution (previous section).
- **A statement too weak** is what nothing catches automatically: a precondition no caller can
  meet, a postcondition that says too little, a degenerate representation predicate. This is where
  the source audit earns its cost. Its claims still come from the C and the documentation. Each
  WEAKER or MISSING finding is first classified:
  - *the binary differs from the C* (shown by executing the binary): the statement follows the
    binary and the milestone's note documents the difference. This is decided by standing rule
    ("document the difference between what the C code does and what the object code does",
    dbenbenn 2026-11-25), so the row goes in the summary list for skimming, not to the human one at
    a time;
  - *the statement is weaker than the binary's documented or used behaviour*: a genuine row for the
    human.
- **Code quotes are commentary.** A milestone quotes the code's comments or lines to orient the
  reader; they are not a sentence the statement must match, and a bundle note need not quote every
  function it names. UNQUOTED findings on code are dismissed by this rule.
- **A quoted code line goes in a code span inside the quotation marks**, “`cmp $input_ptr, ...`”.
  Perlasm registers, shell variables and Perl sigils start with `$`, and the platform's KaTeX pairs
  two of them into inline math (AES-GCM B's InputNoWrap note rendered as garbled math, 2026-11-29).
- **Use the program brief: set `PROGRAM` in mission.py** (dbenbenn 2026-11-29: "DIRECTNESS, quotes,
  etc were more relevant for formalize-a-paper; we should try to get less false positive findings").
  `PROGRAM = dict(property='<what the mission states>', companion='<where the other properties are
  stated>')` makes `source_audit.py` use `source-audit-program-brief.md`, and the bundle audit gets
  `source-audit-program-bundle-addendum.md`. Claims are tagged PROPERTY / INTERFACE / FUNCTIONAL /
  DESIGN / SOURCE-TEXT; only the first two get verdicts, and four checks replace DIRECTNESS and
  STRENGTH: can each caller meet the precondition, does the post give each caller what it uses
  next, is anything public that the program keeps secret, what happens on degenerate inputs.
  Trial on AES-GCM C (readbacks/program-brief-trial/): enc-128 kernel 13 rows to 3, update 17 to 2,
  `CRYPTO_memcmp` 4 to 2; the surviving rows were caller questions, plus one false positive (make the
  secret verdict public) that the brief now rules out. **Give each item its callers' pages as
  `context_pages`**: the kernel's auditor saw no caller, so it could not settle its one question.
  The `companion` text is trusted: if it claims more than the companion mission states (that every
  function returns, when one is only a hook there), the audit stays silent about the gap.
- Recurring dispositions, already decided: DIRECTNESS "about the compiled code, not the C
  function" is inherent (dismiss); constant-time claims are out of scope (the model has values, not
  time; say so in Formalization scope); exact limbs vs value mod p, keep the value.

## Milestone granularity

Milestones are the public API layers and the hard core (the arithmetic, the final reduction, the
block step), each a function a reader would name. Compiler-shaped helper contracts (IPA-RA
register clauses, length quirks of an internal loop, segment lemmas of a long function) are not
milestones: provers publish them as auxiliary statements when a proof needs them. (dbenbenn liked
this as a first take, 2026-11-25; refine it with the next mission.)

**A program milestone exists only to help prove the goal** (dbenbenn, 2026-11-29; unlike a paper's
milestones, which are also the paper's own claims). So state each one in a form its callers can
use at the call: the caller's entry state as it really is (registers left by earlier code, not
just memory), and a conclusion about the return (frame restored, return value, the memory the
caller reads next). AES-GCM C's milestones were `ct_subroutine_ok`, which needs entry states equal
outside memory and says nothing about the return, so no caller could import them (q496 FINDING;
restated as the continuation-passing relational contract `CallCT`). Check it by
proving the composition ("Prove the composition in Lean", above).

## Non-vacuity

Every hypothesis of the judgments must be satisfiable together, proved as a published statement and
cited in the description (dbenbenn: a general requirement; `mission_captain.md` §5). Shape:
`∃ pl externs, lib.Placeable pl ∧ GuardUniform pl ∧ MemzeroOk externs ∧ MemsetOk externs ∧
Link.PlacedLib.LinkOk lib pl externs` (`Poly1305Debian.exists_placement_hooks`, in
`p2m-standalone/poly1305-debian-readings`). A shared hook contract gets its own
(`Libc.exists_hookOk_explicitBzeroSpec`).

**Put it in the mission, as a conjunct of each goal** (dbenbenn 2026-12-02, ChaCha20-Poly1305: "why
don't we include those as part of the mission?"): the goal reads "the hypotheses hold together ∧
under them the contracts hold", and the satisfiability statement is a milestone ordered just before
the goals. On the goal's proof path it is a genuine step, not an auxiliary result, and no proof of the
goal can exist over vacuous hypotheses. Its witness must supply hooks for every hook contract, so it
covers any new shared libc contract too. (libsodium and earlier missions published it as a
standalone companion after Submit; do not repeat that.)

**Inhabit every hypothesis family, not just the goal's**: a judgment such as `KernelOk k`
(placement views agree, the kernel answers alike) can be empty. Then every milestone that assumes it
is vacuously true, and a repair that makes it inhabited can make them all false at once. Prove
`∃ k, KernelOk k` (a Lean witness in `checks/`) before the first upload (q758, 2026-12-11: the
witness needed the process status in the view).

**Prove the witness before Submit**, as the first draft-mode queue target (prove2me, Expansion 10).
The native harness executes the code with C implementations of the hooks; it never checks that the
Lean hook contracts can hold *together*. ChaCha20-Poly1305 (2026-12-04): `Libc_Pthread`'s no-fail
`pthread_key_create` produced thread-specific data from nothing, so with `setspecific`/`getspecific`
no `Libc.Pthread` satisfied all three, and nonVacuous and both goals were disproved the day after
Submit. A witness proof would have hit that at once.

## After Submit: proving

- **Framework first, then fan out.** DeepMind's ProofLib tactics and DSL macros are banned in
  solutions, so proofs use plain tactics on a framework of stepping lemmas. Four x25519 batches each
  built their own in parallel (≈$370, much of it duplicated). Queue one framework batch first
  (fetch, step lemmas per instruction shape, relocation, separation-logic loads/stores, frames, a
  loop combinator), publish its cross-block facts (`X25519Dalek.steps_keepsFrozen` exists: import
  it), then fan out with each batch told to import the framework modules it uses, never an umbrella
  the framework batch is still extending (q505: one uncompiled module broke every downstream build).
- **Families are proved once and generated.** For key widths or enc/dec variants, finish one
  instance by hand, then port it with a generator re-addressed by aligning the two instances'
  walks offset by offset; each sibling took about an hour (q499, q506, q510).
- **A repaired statement or a new library under a finished development: change definitions, not call
  sites.** Weaken only the induction's stop definition, as a disjunction, so producers change by `Or.inl`
  (q851: 40k lines rebuilt first try); keep each private name and prove it by the library's lemma (q853).
- **Siblings watch each other.** A batch whose target imports a sibling milestone rechecks the
  sibling's status and RESUME at each stage of its own work; a Disproved sibling means "look for the
  same counterexample in my target first".
- **Narrow imports**: no `import Mathlib` in statements or machine pieces (prove2me's rule); the
  zlib pieces fell from 7.1 GB to 2.6 GB.
- Proof method — fetch lemmas, naming computed values, `clear * -` before `omega`, kernel-evaluated
  disproofs, guard lemmas, memory: `references/proving.md`.
- **An upstream bug found by a proof or disproof** is reported upstream only by dbenbenn
  (outward-facing; possibly a security report). Draft the report in the repo's `bug/`, keep the
  details out of anything public until the fix ships, and park the mission.

## Repo layout

`Implementation/` (build or fetch scripts, `translation.toml`, PROVENANCE.md), `gen/` (raw export),
`lib/` (bundles and statements), `source/` (C, disassembly, documentation, page renders),
`checks/` (evaluations), `statements/`, `prose/`, `readbacks/`, `proofs/`, `solutions/`,
`explanations/`, `tools/`, ITEMS.md, DECISIONS.md, RESUME.md, `published_ids.json`. Start from the
libsodium repo.
