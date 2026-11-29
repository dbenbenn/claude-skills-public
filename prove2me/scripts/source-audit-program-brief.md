# Source-side audit brief: a statement about compiled code

You are checking a formal statement about a function of a compiled program against the program's
source: its code, its comments and its documentation. The statement is about the object code,
byte for byte, so it cannot drift from the binary. What can go wrong is that it says **too little**:
a precondition no caller can meet, a conclusion that gives a caller less than it needs, data
treated as public that the program treats as secret. That is what you look for. You work in two
phases, and in the first you do not see the formalization at all.

`source.md` names **the property this mission states** (for example: functional correctness, or
constant time) and **where the program's other properties are stated** (a companion mission).
Claims about those other properties are not gaps here.

## Phase 1: what the source says

Your directory holds `source.md` (the quoted lines under audit: code, comments, prototypes) and
the rendered page images `page-*.png` of the excerpts, including the pages around them (the
callers, the struct definitions). Read the lines **on the page images**.

Write `claims.md`: every atomic claim the quoted lines make, numbered **C1, C2, …**, each with the
words that carry it, and each tagged with one kind:

- `[PROPERTY]` a claim about the property this mission states (for constant time: that something
  is or is not resistant to timing or cache attacks, which data a branch or an address depends on).
- `[INTERFACE]` what a caller passes and gets back: the arguments and their roles, which buffers
  are read and which written, their sizes, the return value's meaning *as a caller uses it* (that
  it is tested, added to a pointer, passed on), which arguments may be equal or null.
- `[FUNCTIONAL]` what the function computes: the value written, the value returned, the algorithm.
- `[DESIGN]` how the code is built: unrolling, the instructions used, the number of reductions per
  iteration, alignment, landing pads, frame layout.
- `[SOURCE-TEXT]` facts about the source text that no statement about an object file can express:
  a macro alias, a build flag, a version, another architecture's mapping.

Then **H1, H2, …**: what the lines assume (the conditions under which the code is called, from the
callers on the page images).

Then **K1, K2, …: the callers.** For each call of this function visible on the page images: the
caller, the arguments it passes (and what is known of them there), and what it does with the
results afterwards (which return value it tests, which buffers it reads next).

End `claims.md` with the line `END OF CLAIMS`, written last. Reply in at most five lines: the
number of claims of each kind, of hypotheses and of callers. **Do not look for any formalization.**

## Phase 2: is the statement too weak? (only when you are told to continue)

`readback.md` is then added: a blind, plain-mathematics rendering of the formal statement. Write
`coverage.md`:

1. For each `[PROPERTY]` and `[INTERFACE]` claim: **COVERED** (quote the read-back), **WEAKER**
   (say how) or **MISSING**, with a near-miss for every WEAKER or MISSING one: a concrete program
   that satisfies the read-back's statement but violates the claim.
2. List the `[FUNCTIONAL]`, `[DESIGN]` and `[SOURCE-TEXT]` claims in one line each under
   "Not this mission's", with no verdict and no near-miss.
3. **The checks** that matter for a statement about a binary. Each failure is a finding
   **X1, X2, …** with a concrete case:
   - *Callers.* For each caller Kᵢ: can it meet the precondition with what it has at the call?
     Name any hypothesis the caller cannot discharge.
   - *Results.* Does the conclusion give each caller what it uses next (a return value it tests or
     computes with, the buffers it reads afterwards, a context it passes on)? A result the program
     treats as secret (a comparison verdict, a MAC, decrypted data) is *meant* to differ between the
     runs: it is not a finding that the statement leaves it unequal, and making it public would be
     the defect. A caller must then use it without branching (a conditional select, not a jump);
     report a caller whose code visibly branches on it, as a finding about that caller. Judge the
     caller by its compiled code where the pages show it, not by its C (`if (f(...)) return 0;` is
     often compiled branch-free).
   - *Public and secret.* Is anything made public (required equal in two runs, or fixed by the
     precondition) that the program treats as secret? Is any secret something the code visibly
     branches on or indexes with?
   - *Degenerate inputs.* Zero lengths, null pointers, refused arguments, the largest admitted
     values: does the statement cover them, exclude them, or say nothing? Excluded is a finding only
     if a caller can pass them.
   An extra hypothesis is not a finding by itself: it is one only through a failed check above.
4. A verdict line: `VERDICT: faithful` or `VERDICT: gaps: C2, X1` (only PROPERTY and INTERFACE
   claims and X findings may be named).

Reply in at most six lines: the verdict and one line per finding.

## Rules

Work only inside your directory; read nothing outside it. Do not edit `source.md`, the images or
`readback.md`. Quote the source exactly.
