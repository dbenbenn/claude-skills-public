# Proving machine-code statements with plain tactics

DeepMind's ProofLib (about 200k lines, hundreds of macros and elaborators) cannot be used in a
prove2.me solution: the verifier rejects metaprogramming. Proofs are written against the published
`Def_Arm64_*` bundles with plain tactics. Worked examples, each with a NOTES.md: `crc32-pilot`
(66 instructions), `poly1305-pilot` (117), `zlib-crc32-aarch64/proofs/` (508, split into pieces),
`x25519-dalek-aarch64/proofs/` (call composition), `poly1305-libsodium-aarch64/proofs/` (hooks,
stack guard, GOT). Reuse a framework before writing one (SKILL.md, "Framework first").

## The framework

- **State abstraction**: `mkS s0 pc sp mem ps r` with `r : Nat → BitVec 64` for the general
  registers and generic `rd_gpr`/`wr_gpr` lemmas, so one step lemma per instruction *shape* serves
  every register (`poly1305-pilot`).
- **Step lemmas** state results as `BitVec.ofNat 64 (Nat expression)`, so the arithmetic later is
  about natural numbers.
- **Name every computed value** (`reach_gen` or `generalize`). Composing steps without naming makes
  each value mention the whole previous register function: the term roughly doubles per
  instruction, and some passes are not sharing-aware (40 instructions 4 s, 48 instructions 16 s).
- **Code stays loaded across a call**: import `Theorems.Thm_X25519Dalek_steps_keepsFrozen`
  (published, Proved) instead of porting DeepMind's `Invariant.lean`. If a port is unavoidable, drop
  the `symtab` lemmas (77 s of its 134 s; pick what to drop by profile, not by guess).
- **Address computations hand back separation-logic facts**, not reads. A lemma for a GOT load
  (`adrp; ldr`, possibly relaxed) whose continuation gets `m.read64 x = g` is useless once the code
  writes the stack; give it `m ⊨ guardAt pl g x ∗ F` instead, so the fact survives later writes
  (libsodium `GuardPair.lean`).
- Generate long straight-line chains from the decoder output with a script (`tools/gen_chain.py`)
  rather than by hand.
- **Never let the kernel compare a run state by defeq.** Relate `(runI seg s).mem` to
  `(shlS (runI seg s) pc).mem` by `rw [shlS_mem, …]`, a field of `{ s with pc := … }` by its `rfl`
  lemma, and an equality that holds because a function ignores most of its argument (`leakedValues`,
  `(mkS …).mem`) by `simp only [f.eq_1]`; never by `exact`, `show` or a final `rfl`: the kernel
  unfolds the segment first ("deep recursion" or a timeout naming only the theorem; q502, q676,
  q677; q486: 180 s to < 1 s). Step lemmas themselves are fine as `rfl` unfoldings (`have e :
  execInstWithSvc … = … := rfl; rw [e]`; `simp [execInstWithSvc]` cost up to 7 s each, q489), with
  side conditions stated once per instruction shape (q506). Bisect with `sorry` per side condition.
- Never make `lib.Placeable pl`, `CodeLoaded` or decided facts about the code a `structure` field:
  wrap them in a `def` (q485: one field cost 82 s of kernel time; q507: timeout at the header).
- **Permute separating conjunctions by small lemmas** over abstract `SepProp`s and close
  `Satisfies.of_eq` by term `rfl`: `ac_rfl` also normalises address arithmetic and long `upd`
  chains, and timed out (q722, q741). Write spec lambdas with projections and `let`, not pattern
  matching, whose matchers a solution must reproduce verbatim (q754, q755).
- **A large kernel: one invariant per label, continuations as hypotheses.** `K<label> c := ∀ s,
  Inv c s → Reach … s c.Q`; each label lemma takes the next labels' `K` as hypotheses, so all are
  proved in parallel without stubs and the glue composes them (q724: a 1,120-instruction kernel).
  Cut a program-sized function the same way before executing any of it (q786, q789). Check first that each
  `Inv` states every register and stack cell its code reads before writing: a reduction to unprovable
  lemmas still compiles (q788).

## Fetching instructions from a large block

- **Never let the kernel evaluate the code block at an offset** (`wordAt`, `patchedWord`,
  `gotPairAt`, `relaxableAt`): it walks the code list up to the offset, 10-35 s per fact near the end
  of a 67 KB block (q490, q491, q493, q495, q507, q614, q728). Prove one `Slice` per function
  (relocated words included, with per-offset `relocAt? off = none`), take words from it by
  `wordAt_of_slice`, and derive `gotPairAt`/`relaxableAt` by rewriting the `relocAt?` facts (q491:
  142 s to 7 s). The remaining closed facts go by `decide +kernel`, never `rfl` or `decide`: `rfl`
  makes the elaborator keep the whole code literal (+1 GB per module in zlib).
- For a large block, decode once in chunks: prove `wordsOf code n = codeChunks.flatten` by
  `decide +kernel` over literal chunks of 32 words, the generic `wordAt` ↔ chunk lemma, then each
  `decode (chunk.getD r 0) = some I` on a short list. zlib's 502 fetch lemmas: 19 s, against
  2–3 min per-address and 17 GB for one big `decide` (`zlib-crc32-aarch64/.../tools/gen_code5.py`).

## Arithmetic

- **`clear * -` before `omega`/`bv_omega`.** In a long chain the context holds dozens of `% 2^64`
  equations, and omega takes all of them: one side goal went from over 5 min to under a second.
  Write each fact as `have … := by clear * - h₁ h₂; omega`, and clear per-step hypotheses once used.
- `omega` treats products as atoms: supply bounds as facts about the product terms, and prove
  modular identities with `ring` (or `linear_combination`; `grind` costs memory).
- Small exactness lemmas for 128-bit add/mul/extract (`mul128`, `add128`, `extr128`) keep the
  carries readable.
- Keep the kernel off `BitVec` constants: slow elaboration after a branch is often `base + k`
  unfolding to `Nat.mod` (`attribute [local irreducible] BitVec.add in`; q677: 159-215 s to 11-49 s),
  and `rfl`/`omega` on `s - 48#64 = s + 0xff…d0#64` recursed to 21 GB (use `BitVec.sub_eq_add_neg`
  and a decided negation; q722).

## Bit-level and GF(2) facts (AES-GCM pilot, 2026-11-26)

- **`bv_decide` is unusable in solutions**: on this toolchain it adds an axiom
  `<name>._native.bv_decide.ax_…` (`#print axioms`). Use `simp`/`interval_cases`/`getLsbD`
  reasoning, and `decide +kernel` for tables (S-box, `gfMul` by 2 and 3 over all 256 bytes).
- **Carry-less multiplication (PMULL/GHASH)**: do not case-split or evaluate on basis vectors; map
  to Mathlib `Polynomial (ZMod 2)` (`reflect`, `AdjoinRoot`): PMULL = polynomial product, SP
  800-38D `•` = product mod x^128+x^7+x^2+x+1 read msb-first, OpenSSL's twisted key = H/α, the
  Karatsuba + two-fold reduction is a Montgomery identity. 8 s, reusable
  (`~/claude/aes-gcm-pilot/lean/AesGcmPilot/Proof/Ghash.lean`). Traps: pass degrees to
  `reflect_mul` explicitly; `linear_combination` in char 2 needs `ring_nf; simp [two_eq_zero']`.
- **AES rounds**: `simp` unrolls `evalAesOp`'s loops; per-byte lemmas, then a generic
  `cipher_eq` (round chain = FIPS `CIPHER`) independent of where round keys come from (`Aes.lean`).

## Constant-time proofs

- **Import the published lockstep library, do not write one**: `Arm64Ct.*`
  (`~/claude/p2m-standalone/arm64v080ct-lib`: `treach_step`, `treach_call`, `ctCallOut_of_treach`) and, for
  the ChaCha20-Poly1305 driver, `ChachaPolyCt.Inst.*` (`p2m-standalone/chachapolyct-instance/INSTANCE-NOTES.md`).
  Both are for semantics v0.80.0.
- Before executing a callee inside its caller, look for a sibling statement that gives it a contract and
  compose with that (q793: three runs executed musl's locks inline and did not finish).
- **Reuse the functional walk.** If every instruction passes a computed public-register check, two
  single-run walks ending at the same `ret` give observational equivalence; a two-run walk is needed
  only where no functional proof exists (q504: three contracts in one session).
- State permissions, register frames and public-register propagation as decidable checks over the
  instruction list, not per-segment tactic proofs (q497: 215 s to 90 s).
- In a two-run walk, generalize the state after every step and never relate the runs by `rfl`
  (q470, q471). In glue code cut the chain every 4-6 instructions into a lemma over an arbitrary
  `X : Bool → State` with facts as hypotheses: nested `{ s with … }` literals stop `rw` from matching and
  send the kernel into deep recursion (q782, q796).

## Disproofs by kernel evaluation

Since platform 0.14.5 a disproof may import Proved theorems, so a heavy one splits at published
lemmas. A run-based disproof over symbolic memory is reusable: harness trace, one generated step
lemma per instruction (aes-gcm-openssl-aarch64 `proofs/publicOk_unroll8_eor3_aes_gcm_dec_128_kernel/`
`gen_dis.py`; q488, q495).
- Reuse the placement and hooks of the published non-vacuity statement (copy them in).
- Run the concrete program in the kernel (`decide +kernel`, never `native_decide`).
- Never index a long list literal in the kernel: each `getD` re-walks the chain (~30 ms per lookup;
  `CodeBlock.patched` cost 25 s / 6.9 GB). Encode byte strings as one little-endian `Nat` read with
  shifts, convert the bundle's list once by `decide +kernel` on `bundleList = bytesOfNat n N`, and
  `generalize` huge values as variables. One disproof went from 86 s / 6.8 GB to 26 s / 2.4 GB.
- Bisect a slow `type checking took` with `#exit` and `set_option profiler true`.

## Memory and CPU budget

- Measure peak memory as soon as the skeleton compiles (`prune_solution.py --check`), not only CPU.
  Most of a piece's peak is often `import Mathlib`; narrow it before splitting.
- Above about 6.8 GB, move a self-contained lemma block into its own published statement
  (pre-approved) and import it.
- Never name a development declaration after a core type (`Fin`, `List`): after merging, a
  sub-namespace resolved `Fin D` to it and the error surfaced only after 7 minutes.
