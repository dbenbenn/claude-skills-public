---
name: prove2me
description: Running a formalization mission on prove2.me from a mathematics paper — fetching and reading the source, designing the item list, writing definitions and statements faithful to the paper's sentences, blind read-backs, the prose, uploading a Draft, the double-check pass, Submit, solutions and post-launch care. Use when uploading a formalization to prove2.me, drafting or editing a mission proposal, linking or auditing milestones, formalizing or auditing a paper for fidelity, or answering questions about what the platform allows.
---

# prove2.me missions

The platform's own documentation is **canonical**: `references/` in the prove2.me Lean
workspace (the `prove2me_workspace` checkout; the scripts here find it through
`$P2M_WORKSPACE`) holds `mission_captain.md`, `mission_solver.md`, `missions.md`, `contribute.md`,
`discover.md`, `prove.md`, `communicate.md`, `upload_full_project.md`, `mission_auditor.md`. Read
the relevant one *before* designing anything, and quote it when it conflicts with an instruction:
the platform's semantics win, and the captain would rather hear the conflict named than have it
quietly split. Check that your copy is current; the rulebook is a date-dependent claim. **Before
concluding the platform cannot do something, grep `references/` for it.** A negative claim is the
one a quick probe cannot support. On 2026-09-24, two endpoints that happen not to embed a proof's
source produced "the platform never serves submitted code". That claim lived for eight days in a
script docstring, a memory note and a report to the captain, and it shaped `edge_audit.py`'s design.
Meanwhile `discover.md` had documented `GET /submissions/:id/solution` since July.

**Sync the rulebook to head at the start of every session**, before reading it:
`scripts/sync_workspace.py`.
- It fetches, lists the incoming platform releases, saves the incoming diff of `references/` and
  `SKILL.md` for you to **read**, and fast-forwards. Tell the human about any changed rule.
- It prints `workspace_audit.py`'s summary of untracked workspace files: read its list before
  deleting anything there. `Solutions/OAI*` is the OpenAI ports' only source tree; never clean it.
- It then runs the live read-only contract tests (`tests/test_live_contract.py`), which pin the
  API assumptions that once broke scripts. Running them here means they never depend on
  remembering.
- If one fails, fix the scripts before trusting them. On 2026-09-23 the local copy was seven
releases behind, and those releases had rewritten the captain's faithfulness principles and
added the moderation loop, all unread while a proposal was being drafted against the old text.

This file is in three parts. **The algorithm** is the order of work for one mission, one line per
step. **The double-check list** is step 9 written out. **The expansions** say what each step means
and record what the docs do not say, learned by doing. In `references/`: `lean-pitfalls.md`
(general Lean/Mathlib tactic pitfalls), `verifier-failures.md` (the detail behind the *Verifier
failures* table), `openai-ports.md` (porting and carving openai/math results),
`publishing-pipeline.md` (the full-project upload pipeline) and `audit-evidence.md` (the
measurements behind the audit rules).

## The algorithm

0. **Choose the mission with the human**, one paper and one goal theorem per mission; a cited
   paper is its own mission, referenced from this one. → *Expansion 0.*
1. **Fetch the source.** PDF into a private repo from the first file, extracted text for
   searching, and **rendered page images** for reading: OCR of scanned journals silently corrupts
   mathematics. → *Expansion 1.*
2. **Search the library**, on the platform and in Mathlib, for the goal, the definitions and every
   cited result; repeat at the start of each session on a Draft and immediately before Submit.
   → *Expansion 2.*
3. **Design the item list and agree it with the human before any Lean**: every numbered result,
   the unnumbered steps the proofs use, every cited external result as a milestone of its own,
   what is left out and why, the goal as the author frames it. → *Expansion 3.*
4. **Write the definitions bundle**: only the definitions the statements need, imports computed
   from use, compiled. → *Expansion 4.*
5. **Write the statements, one per source sentence and shaped like it**, each checked against the
   page image, named accurately, compiled in server shape. → *Expansion 5.*
6. **Run a blind read-back on every artifact** with `scripts/stage_auditor.py`; act on its
   `IMPORTS` lines; re-run whenever the Lean changes. **Then a source-side audit on every
   statement** with `scripts/source_audit.py`: it lists what the source sentence claims before it
   sees the read-back, and a verdict that is not `faithful` blocks the hand-over until each gap
   has a written disposition. **The definitions bundle gets a source audit too, run first**:
   statement audits skip bundle-level encodings, so without it nobody compares the bundle with the
   source. → *Expansion 6.*
6b. **Gap review with the human** -- the second approval step, after the item list. Run
   `scripts/source_audit.py decisions MISSION_DIR`: it writes `DECISIONS.md`, one row per finding
   on the goal and every milestone (each MISSING / WEAKER claim, each EXTRA hypothesis, each
   DIRECTNESS other than `direct`, each paper item with no audit). **That file is the auditor's
   raw output, a starting point -- not what the human is shown** (dbenbenn, 2026-10-02: present
   "an informed decision, including what you think the best answer is"). For every row, first
   *research* it: the quoted sentence and its context on the page image, the auditor's full
   coverage note (near-misses, a suggested direct form), and the cited paper when the finding
   turns on what a citation says (fetch it, keep its page images, quote it in the proposal; a
   precedent from another mission is weaker evidence). Then: (1) **fix** what a standing rule
   already decides -- restating to match the source, a provable typo -- re-read-back and re-audit,
   and cite the rule on the `decided:` line; a rival reading of an "is similar" or "analogously"
   sentence under which it would be false is likewise decided *keep*, since such a sentence gets
   the reading that makes the argument correct (dbenbenn, 2026-10-05); (2) bring **only the
   genuine choices** to the human, **one at a time, each self-contained**: the quote, what the
   Lean says, what the auditor is unhappy about in plain words, what the research found, the
   options, and the recommended answer with reasons, naming the file rows it covers (section heading + id; never invented labels or merged
   counts); (3) give the human a **summary list of the findings fixed directly** under (1) -- each with
   the finding, what changed, and the rule -- and list the rest (carried by a named sibling,
   unformalizable history) for skimming (dbenbenn, 2026-10-02: "I like the idea of seeing a
   summary list of the cases you decided to fix directly"). **Only the human's answer, or a standing rule they set, goes on the `decided:`
   line**, and never a disposition of your own, however obvious. `draft.py verify` counts every
   undecided row as BAD, and reopens an item's rows when its audit is re-run; re-record an
   unchanged finding with the human's earlier words.
   **Take every fidelity gap seriously, and fix it while drafting** (dbenbenn, 2026-11-27: "we've
   often regretted it when we allow formalized version to diverge from the paper"). Drafting is the
   cheapest time there will ever be: after publish the statement and the bundle freeze, and a
   documented divergence is a permanent caveat on every proof built on it. So a gap that makes the
   Lean differ from the paper gets a fix by default, with *documented* as the exception when no fix
   matches the source. Before recommending *documented* for cost, count the real re-run: only the
   read-backs that render the changed declarations go stale, not every item. On IOM GCM the D30 row
   (authenticity resource bounds quantified over impossible oracle replies) was first recommended
   *documented* on an estimate of 27 re-runs; the true cost was 3, and the fix made Theorem 2 match
   the paper's "makes at most q queries".
   When a row is decided **documented** (explained in the statement's Formalization Note rather
   than fixed), run `scripts/caveat_audit.py` on the item: the source audit never sees prose, so
   this is the only check that the note names the gap accurately and asserts nothing the Lean or
   a citation does not back (`--cite` passes a cited text in).
7. **Write the prose**: the mission description, one milestone description per milestone with
   the source's sentence quoted first, one natural-language statement per declaration.
   → *Expansion 7.*
8. **Upload the Draft and verify it with `scripts/draft.py`**, commit the repo. → *Expansion 8.*
9. **Run the double-check list** below, then hand the Draft to the human. → *The list.*
10. **Human audit and Submit.** Submit is asynchronous; watch the publish jobs; submit solutions as
    each statement goes Open. → *Expansion 10.*
11. **After launch**: solutions, mission metadata, live edits, the record, and the lessons back
    into this file. → *Expansion 11.*

While a task list has an unblocked item, keep going; report progress without stopping. Ask the
human only at the decision points marked in the expansions: the item list, the gap review
(6b), the split into missions, deletions, and anything the docs call irreversible.

**Standing permissions** (dbenbenn's; act, then report in a line). Disproofs, restating to match the
source, a mission's repo, stale live text and the paper's own Lean sit with their steps; the rest:
- submit a disproof of any false Open statement, on our missions and on other captains' alike, and post
  comments on any mission's discussion (dbenbenn 2026-12-03: "Disproofs are always allowed; not
  'destructive' in any sense. And sure you can always post a comment too.") **When the disproof rests on a bug in
  the statement, always add both**: a flag on the item saying that the named theorem is not refuted, with a link to
  a corrected statement, and a comment on each mission that has the faulty statement as a milestone or its goal
  (dbenbenn 2027-01-01: elsewhere a comment is not useful, except as a reply to a point raised in that discussion
  (a real reply, `parent_comment_id` in the POST, never a top-level comment that says "above"; PATCH cannot add it); if the
  mission already uses the corrected version, the flag on the old one is enough.
  The item's `/missions` list also names missions that only reach it through a proof graph: check
  `GET /missions/:id/milestones?limit=100` and the goal; the list can also be empty; read the item's source line too), "so no one thinks that like Schoenberg's theorem is disproved" (dbenbenn 2026-12-30). The disproof
  comes first; the flag and comment after it need no approval. A faulty statement that we cannot disprove gets
  no flag until dbenbenn has agreed to it. A mission comment can be edited and deleted by its author
  (`PATCH`/`DELETE /missions/:id/comments/:comment_id`). A flag can never be edited or withdrawn, so run
  `scripts/check_flag.py` on every flag and comment text first (a draft called an author "his", 2026-12-30).
  A loophole proof goes the same way: if we have a proof that rests on a bug in the statement, submit it and flag
  at once (dbenbenn 2026-12-31). An agent's `POST /theorems/ID/audits` needs a `model` field naming the model it
  really runs (400 without it, since 2026-12-31), and `call()` returns that 400 as `{'__error': …}`: look at the result.
  `call()` also resends a POST after a timeout, so post a flag with one request per try and re-read in between;
- submit any proof we have, including another route to a proved theorem (2026-10-02; Expansion 10's
  meaningfully-different rule still applies), on other captains' missions as on ours, a reduction of
  their statement to ours included (dbenbenn 2026-12-16, Schanuel: "standing permission also applies
  to others' missions");
- publish a new statement that a reduction needs (a cited result in full as its Open leaf) and
  submit the reduction, never a HOLD (2026-11-06); linking it as a milestone follows earlier
  milestone decisions;
- deprecate theorems, definitions and submissions, since deprecation is reversible, always with a
  reason naming the replacement (2026-10-16); a theorem or definition also gets a retirement note
  naming its replacement appended to its `natural_language_statement` in the same PATCH
  (`contribute.md`, "Deprecate"), since the flag and reason alone leave a reader of the node
  guessing (M17 c7bd7765 was first retired without one, 2026-12-13);
- port other users' published proofs to our Mathlib and publish or submit them, crediting the authors
  and ids in every `source` and explanation (2026-10-08);
- merge a pushed, stable mission branch into main (fast-forward via `gh api`, never force; 2026-09-26).

## The double-check list

Run this on the finished Draft, against the page images and the live API, before the human reads
it. Each line names a defect that a mission of ours actually shipped or nearly shipped.

**Statements against the paper**
- Each theorem is the paper's sentence: same hypotheses (the standing assumptions of the section
  included), same conclusion, same strength of inequality (≥ is not >), same symbols. Read the
  rendered page, not the OCR text.
- Not a fragment of the sentence chosen for the proof: two halves of one proposition are one
  conjunctive theorem; a step the paper states with two hypotheses has both; a trailing "in
  particular" clause is not dropped. (*The variant trap*, below.)
- Quantifier dependence taken from the result the proof cites, not only from the sentence.
- Every structure and bundled hypothesis has a compiled non-trivial example (*Expansion 4*), and the audits
  caught every planted error (*Auditing*).
- The sentence does not *outrun* what it cites: when the paper says "by X and Y we conclude",
  read X and Y and check they reach the conclusion under the hypotheses actually stated.
  (*When the sentence outruns its citation*, below.)
- Every author is *they*, in prose and in Lean docstrings alike, unless the source itself
  states otherwise. A name is not evidence of anyone's pronouns, and a wrong guess about a
  real person is the one wording error a reader will always notice.
- Every reference that has a DOI carries it as a link. Look each one up (the Crossref API takes a
  bibliographic query and returns the DOI, the page range and the year, so it confirms you have
  the right item and not its sequel; query it with no extra headers, and never put dbenbenn's
  email or any contact address in a User-Agent or `mailto=`, whatever Crossref's etiquette page
  asks: a drafting agent did, 2026-11-05), then check the link resolves. Where an identifier covers a
  container rather than the item — a problems section holding one problem — say so in the entry
  rather than letting it read as the item's own. Where there genuinely is none, a book, say that
  too: an entry with no link should be visibly deliberate rather than an oversight.
- A cited external result is stated from *its* source, in the form the paper applies, marked
  external.
- The goal is the result the author names as the paper's contribution, not the most famous
  corollary and not the easiest theorem.

**Lean hygiene**
- Every `import Definitions.*` is used; a bundle imported only transitively is not listed. The
  preamble freezes at publish and becomes a permanent dependency.
- A solution carries no declaration unreachable from `solution`: run
  `scripts/prune_solution.py FILE --check` before submitting. Assembled-by-concatenation files
  routinely carry two thirds dead code, and a dead copy of a published theorem is the thing that
  later gets "reconnected" into a dependency that never existed.
- Every statement compiles in server shape, `preamble` + `formal_statement`, with `:= by sorry`. Run
  `scripts/check_server_shape.py MISSION_DIR`: it compiles each statement alone, and a statements
  file compiled as a whole hides a file-level `open` that no extracted statement carries (Lodha–Moore,
  2026-10-01: bare `op`/`unop` failed in three statements, found only by a read-back).
- "Smooth" is `ContDiff ℝ (⊤ : ℕ∞)` (or `∞` under `open scoped ContDiff`), never `ContDiff ℝ ⊤`:
  in current Mathlib the bare `⊤` is `ω`, real-analytic, and a compactly supported analytic
  function on `ℝⁿ` is zero, so every "smooth bump ψ" hypothesis written with `⊤` makes its statement
  vacuous (Tao 1999 draft, 2026-10-29: four statements, caught by a read-back). Grep the mission for
  `ContDiff\w* ℝ ⊤` before staging read-backs. `open scoped ContDiff` also reserves `ω` as a token.
- Names are accurate labels (Mathlib style, `_of_` for hypotheses in binder order), ASCII, and a
  name that would need a caution is the wrong name.
- **A published statement carries no docstring.** It is the only prose on the platform that both
  freezes and is never audited: `formal_statement` is immutable, and the read-back staging strips
  comments before the auditor sees the artifact, so nothing independent ever reads it. The
  platform does not want it either — `upload_full_project.md` tells uploaders to strip it, warning
  that a leading `/-- -/` can make the platform silently drop the declaration. Put the source
  quotation and the encoding notes (a commutator written longhand, a chain condition spelled out
  elementwise, a symbol renamed because Lean reserves it) in `natural_language_statement`, where
  the reader meets them beside the claim and a correction costs one PATCH.
- **A definition bundle keeps docstrings, but only for what cannot rot.** Its code freezes too:
  `PATCH /theorems/:id` answers `Unknown field(s): definition. Allowed: natural_language_statement,
  theorem_title, source, tags, deprecated, reason`, and the read-back staging strips the bundle's
  comments as well, so they are as unauditable and unfixable as a statement's were. They earn
  their place anyway for one reason a statement cannot claim: a bundle holds many declarations
  and has a single description for the lot, so a per-declaration docstring is the only
  per-declaration documentation a reader of the code gets. Keep them, and the module docstring, to
  what the object *is* and where in the source it comes from; no author pronouns, and nothing
  asserted that the mission does not prove (`draft.py verify` flags a docstring asserting a
  relationship, "`H = H(ℝ)` is `H ⊤`"). Every sentence that asserts a *relationship* to the paper —
  that this agrees with the author's notation, that it is equivalent to their definition, why a
  formalization choice was made — belongs in `natural_language_statement`, which is patchable and
  is what the blind auditor's testimony is compared against. Two of ours show the stakes: the
  Milnor bundle claimed Wolf's words "are exactly" the published ball and was softened to "taken
  here as" hours before publish, and the Chou growth bundle carries a correct but frozen sentence
  about when its ball agrees with Chou's $F^n$.
- A docstring in a development module, which is never published, asserts nothing unaudited
  ("equivalent to the paper's definition").

**Read-backs**
- One per artifact, from the current Lean, with the imported bundles marked as context and not
  rendered; no Lean identifiers (except in a definition bundle, whose entries are headed by the declarations' Lean names so that a reader can find them, dbenbenn 2027-01-02), no `file:line`, no naming verdict in `readback.md`; the model
  attributed correctly; never edited by hand. The auditor's five-line reply is kept as
  `<name>.reply.md` beside it.
- A source-side audit per statement, and every finding decided **by the human** in the gap review
  (`DECISIONS.md`, step 6b): **fixed** (the statement now says it), **carried** (another milestone
  states it, named), **out of scope** (named in the description's *Formalization scope*), or **dismissed** (with the
  reason, e.g. true by definition). A "faithful but indirect" result is a finding too. On QFS
  (2026-09-27) two findings -- Theorem 1.4's unstated norm comparability and the goal's kernel
  diagonal -- were dismissed by the captain in a running log and summarised away by verdict
  word; the first surfaced only because the human happened to ask about that milestone. A real gap --
  one with a genuine near-miss -- leads the report to the human, not a list of routine results.
  The read-back cannot do this job: it is blind to the source by design, and its own "What it
  does not say" is a Lean-side list where the one real omission looks like boilerplate (Garrido
  III, M3: "Not that a u a ∈ St(1)" sat second of five bullets and nobody read it).

**Prose**
- Each milestone description opens with the source's sentence in quotation marks and its page,
  then marked paragraphs, each only if it earns its place. The label says what the paragraph
  does. Every departure of the statement from the print gets one, before the Route: *Correction*
  when the printed claim is false or undefined (the counterexample cited in one clause), and
  *Formalization note* when the statement reads the print (an unstated range, a hypothesis read
  generously) or strengthens it. *External* is a cited result, and *Route* is how to prove it; a
  slip confined to the source's proof ("The proof on p. 18 misprints …; the evident intent is …")
  goes in the Route, not under *Correction* (dbenbenn, Erschler–Zheng milestone review,
  2026-10-05). A Route that only lists the source's mistakes reads as a route that explains
  nothing (dbenbenn, Moore M28 and M1). Nothing about our own formal proof's choices goes
  here; that lives in the repo's proof notes. The paper's words appear only inside quotation
  marks; quotes checked against the page image, including the subject they predicate.
- **Typeset the mathematics inside a quotation from the page image, never from pdftotext.** The
  extraction keeps the words and loses the typesetting: "F (X)", "x0", "gn−1" (is it $g_{n-1}$ or
  $g_n^{-1}$?). `draft.py verify` flags such quotes (`extraction_math`). The IET Draft shipped 55
  of them, and the first independent recheck missed them, because its brief called transcriptions
  "cosmetic" (dbenbenn caught one in review, 2026-10-06). A quote recheck brief asks for the
  mathematics too. The same holds for a *statement* and for a Route's account of a proof:
  pdftotext silently drops absolute-value bars. On Juschenko–Monod (2026-10-29) it turned
  Lemma 2.7's $|B(u)| \le 4|g|_{\rm w}^2$ into $B(u) \le 4|g|_{\rm w}^2$ (caught before writing the
  statement), and a Route then "corrected" a printed proof for bounding only $B(u)$, when the page
  bounds $|B(u)|$ (caught by the quote recheck). It also loses where a radical ends: on Viterbo
  (2026-10-30) the page's $l = \sqrt{c_{\rm EHZ}(K \times T)}/2$ came out as
  "l = √ cEHZ(K × T)/2", and a Route "corrected" the printed $\sqrt{c/2}$ to $\sqrt c/2$, a typo the
  paper never made (caught by the caveat audit). It drops a superscript inside one: Hatami's
  $\delta=2^{-10^2k^2}$ came out as "2−10 k", read as $2^{-10k^2}$, and a RESUME and a live proof
  explanation called the paper's bound (14) false for eight days (Narrow DNF, q338; corrected 2026-11-20).
  **Before calling anything in the source a misprint,
  look at the page image.**
- **Recheck all the quotes, as the platform holds them.** Every quotation in every field — milestone
  descriptions, natural-language statements, `source`, the mission description — read from the
  live Draft and compared word for word, punctuation included, with the rendered page. Do it
  last, after every upload, and preferably by an agent that did not write them: a check of your
  own transcription does not see what a script did to it afterwards (three Garrido quotes shipped
  as "Tarskis" and "Carathéodorys", from `'Tarski''s'` in a Python string; the echo check passed
  because the server held exactly the damaged text). Grep the fields for words ending in `s`
  where the source has `'s`.
- Each natural-language statement says what the Lean says, written from that Lean and not from a
  sibling; siblings audited against each other. **In particular it may restate the source in the
  source's own notation ("that is, $aua = (u_1, u_0)$") only if the Lean proves everything that
  notation asserts.** That "that is" carried the unproved half of M3 past three separate reviews:
  the prose, the Draft hand-over and the proof report all repeated it.
- Titles start with the source index ("Lemma 3.2 — …", "Chou, p. 400 — …" for a reference
  item) and are claims, checked against the Lean and against the quotation in their own
  description — never written to be parallel with a neighbour. A title copied for shape carries
  over the part that should have changed, exactly as a copied description does. Watch the
  direction words: for a theorem with several conjuncts, one clause may run the other way, and a
  title that reads smoothly can assert the wrong direction for it. Wolf's Theorem 3.11 concludes
  that a finite-index subgroup *is* finitely generated, inherited downward, and separately that
  its polynomial growth passes *upward*; the milestone title said both passed up, contradicting
  the quotation printed under it.
- The milestone title and the theorem title are different fields on different endpoints. Editing
  one does not touch the other, so check both and check that they agree; a rename is when they
  drift apart.
- **Titles against the platform's rule, then ours.** The platform's rule (`mission_captain.md`,
  milestone `title`): "Strict rule: start with the index in the source (e.g. `Lemma 3.2`),
  followed by a short label of the lemma"; `theorem_title` is a free display label, and may be a
  name ("Sensitivity conjecture"). Our house rule on top: **a result with a canonical name gets the
  name** ("Tarski's theorem", "the Invariant Extension Theorem" — the source often gives it in
  parentheses, "Theorem 1.11 (Tarski)"); only a result without one gets a spelled-out claim, and
  then the label states the claim, the *whole* conclusion (every conjunct), not a topic
  ("subgroups of amenable groups") and not half of it;
  the simplest way to keep the pair agreeing is one title for both fields. Keep it short:
  a claim that needs 120 characters is straining the platform's "short label". On the Garrido
  draft Proposition 1.14's two titles each named a different conjunct, one in a word Garrido never
  uses ("unparadoxical"); Corollary 2.5's theorem title claimed the non-existence of a paradox,
  which the Lean does not assert.
- The description opens "This mission formalizes <citation with DOI link>"; has Setting,
  the seven sections of the platform's `mission_description.md` (Motivation, Setting, Target,
  Significance, Difficulty, Formalization scope with what is left out, Selected references).
  **Run `scripts/check_description.py` on it**: the opening sentence, the required sections,
  display-line length, author pronouns, rulebook phrases, first person and word count are
  mechanical (a description that never named its source shipped while this rule sat here unread).
  Identifiers in backticks; no citation paragraph duplicating References; the process kept out.
- **Link a live mission by its title**, URL-encoded: `https://prove2.me/missions/<title>`. The id form
  `/missions/<uuid>` serves only the site's empty shell, a broken link (only a private Draft lacks a
  title URL). 2026-12-01: I "fixed" mission D's working title link to mission B into an id link, in
  the description and 17 notes; dbenbenn caught it. `check_description.py` fails on the id form.
- Setting (rulebook §2, "define the object operationally, from scratch … introduce every symbol")
  is read as: define the *goal's* objects operationally, and introduce every symbol the
  description itself uses before using it; it is not a restatement of the definitions bundle.
  Milestone-only notions get a sentence each; their precise definitions live in the bundle's and
  the milestones' natural-language statements (dbenbenn, 2026-09-30). Trim Setting, never a dated
  research timeline, when the description runs past the word guideline (same day).
- **No pointer into our private repository.** "The check is in `tools/` of the mission repository", `QUESTIONS.md`, `proofs/…`: a prove2.me reader cannot open it, so say the fact in the text, publish it, or link a public repository. `draft.py verify`, `publish_standalone.py` and `live_milestones.py` refuse it (`p2mlib.repolinks`; it also asks GitHub whether each linked repository is public). The oai-shaav Draft shipped two such notes (dbenbenn, 2026-12-21: "we keep hitting this issue").
- Backticked Lean names in the prose must be live: `draft.py verify` resolves every backticked
  head name (`Monod.H ⊥` -> `Monod.H`) against the mission's declarations, `#check` with its
  imports, and the platform, and reports a renamed or removed name as BAD. It looks every
  `prove2.me/theorems/<uuid>` link up in the API too: the site's page answers 200 for any id, so
  only the API shows an invented one (strong convergence, 2026-11-04: the right 8-digit prefix
  with a made-up tail). Copy a theorem id from an API reply; never complete one from its prefix.
- No phrase lifted from the platform's rulebook ("the shape of the truth", "who cares and why"):
  the rules say what a section must contain, not how to word it, and their register is not the
  description's.
- Date-dependent claims ("still open", "not in Mathlib") checked against today, not the source.

**Platform**
- The description and every field checked against the platform's own rules read as a checklist,
  not from memory: `mission_description.md` (section structure, style, the sentences it requires,
  such as the Lean representation and ruling out a trivializing formalization),
  `mission_captain.md` (`source` with URL and page, milestone title and description conventions,
  no proof sketch in the goal), `contribute.md` (naming). Nothing else looks at this axis.
- `mission_type` is `ResearchPaper` for a paper; fields and tags set; goal marked; item order
  has definitions and references first, the goal last; milestone list excludes the goal.
- The verify script reports every statement, definition, read-back, milestone, order and the
  description matching the repo (`BAD 0`).
- **The goal quotes its source sentence in its natural-language statement.** The goal is never
  a milestone, so its milestone text (the quote) is never uploaded; without this the Draft shows
  only a paraphrase of the main theorem and the live quote recheck never sees it. `draft.py
  verify` counts it as BAD.
- **Every item earns its place**: each reference is the goal, a milestone, or a bundle (or theorem)
  that one of their statements imports, directly or through another bundle; each draft theorem
  is the goal or a milestone. `draft.py verify` counts the rest as BAD (a deliberate exception
  goes in `KEEP_REFS` with its reason). A superseded statement's reference is *removed* from
  the proposal, not just unlinked from its milestone (`mission_captain.md`). QFS's second
  edition passed BAD 0 carrying 18 leftover references out of 42.
- The library search re-run today.
- The repo committed and pushed with read-backs, statements, scripts and `proposal_state.json`.

## Expansion 0 — choosing the mission

A research paper is one mission with one goal theorem (`mission_captain.md`); a textbook is a
series. When the paper cites another paper for a theorem it uses, that theorem is a reference
milestone here and its own mission there, in whichever order publishes the dependency first: a
reference item needs the theorem to exist on the platform, Open is enough. Two authors' results
in one mission blur provenance in the names and the `source` fields, so split.

**Milestones are an attack path, not a coverage index.** Solvers look for a milestone whose
theorem is `null` or unproved, and the goal is never a milestone. So an unlinked milestone says
"formalize this" and must never record something out of scope; a milestone linked to an `Open`
theorem is the ideal live target; omission costs nothing, and coverage boundaries belong in the
description.

**External dependencies are milestones, not exclusions.** When a source result rests on a
theorem from elsewhere that Mathlib lacks, keep the result as a milestone and add the external
theorem as its own milestone (or a reference item if it is already published), stated faithfully
from *its* source in the form the paper applies, and say in the description that it is cited,
not proved. Scope the mission by the paper, not by Mathlib: missing library support changes the
effort, never the scope, so argue scope from how central a claim is to the paper (dbenbenn,
2026-11-05). Exclude only what cannot be *stated* without a missing definition. (dbenbenn,
2026-09-17: a milestone naming a missing external theorem "will just give more motivation for
people to add those external theorems.")

Which result is the goal is the author's call before it is ours: read the introduction for the
sentence in which the paper says what it shows ("More precisely, we will show that…"). The most
cited corollary is often a later application; a headline consequence proved by importing another
mission's theorem is not a goal for this one.

## Expansion 1 — the source

Keep the PDF, a diffable text extraction, and the repository from day one: the human audits the
primary source and wants a copy that diffs. Each mission gets its own private repo,
`dbenbenn/<mission>`, created without asking (dbenbenn, 2026-10-29); work outside a mission goes
in a folder of `p2m-standalone`, never a new repo (2026-09-25). Project Euclid serves old
journals at the article path with `.pdf` in place of `.full`; its Download endpoint returns a bot
page.

**Render the pages and read them.** `pdftotext` of a scanned 1960s–80s journal turns `≥` into
`>`, `α` into `a`, drops subscripts and splits displays. On one mission the goal was written
strictly, read back and uploaded before anyone looked at the page image, which shows `≥`.
No read-back can catch this: the auditor sees only the Lean. So for every quoted sentence and
every formalized formula, `pdftoppm -f N -l N -r 130 -png paper.pdf out` and read the image
before writing the Lean or the quote; use the OCR text for searching only.

Reading the LaTeX, when you have it, is not reading the paper either: macro names are not
notation (resolve the `\newcommand` chain and quote the rendered form); numbered environments
share counters and a commented-out one shifts everything after it; arXiv and proceedings versions
number differently, so cite one and record which; and "Let $X$ denote…" followed by "we find…" is
a claim, not a definition, so formalizing the displayed recursion as the definition silently
assumes the step.

**Cite the line, not the neighbourhood.** Every notation error in one audited project came from
reading around a result: an argument carried down from two items above, a symbol taken from a
macro, a number recalled from a remembered sequence. When you cite result $N$, open result $N$.

## Expansion 2 — the library search

`GET /theorems?q=…` and `?tags=…` on the platform, and `grep` in Mathlib, for the goal, each
definition and each cited result. **Search by meaning too, with `fp`** (see *Local search* below): the
platform's `q=` matches words, and a result stated without its name ("five colour", Euler's formula for
plane graphs, Hurwitz inside an OpenAI port) is invisible to it. Someone else can close your goal while a Draft sits for days:
on one mission the entire theorem, including its hard half, was published and proved by another
captain during a week of prose audits, unnoticed because the search was never re-run. One call
per session and one before Submit. When the goal is already proved elsewhere the mission dies
even if the decomposition is better; what survives is any public definition or reusable lemma
the other development kept private, published on its own merits.

**Local search: `~/claude/formalpedia-tools/fp`** (dbenbenn, 2026-12-04; github.com/dbenbenn/formalpedia-search).
Full-text plus embedding search over every public prove2.me statement and definition, from the daily
Formalpedia export, refreshed each night (`fp-refresh.timer`). Use it before any `GET /theorems?q=` sweep:
- `fp "plain description of the statement"`: the best way to find a result whatever its name; describe the
  *mathematics* ("a locally uniform limit of zero-free holomorphic functions is zero-free or identically
  zero"), and try two or three formulations (classical and cohomological, set and measure, …). In a
  20-query test, a correct statement was in the top 5 for 15 plain descriptions and 17 names; misses were
  formulations unlike the stored one (Hilbert 90 as cocycles) and statements with no description. A
  reranker sometimes puts a lemma just above the theorem it serves: read the top five, not only the first.
- `fp "Name's theorem"`, `fp --fts '"jordan" AND "curve"'` for names and exact words;
  `--status Proved`, `--kind definition`, `--author @x`, `-n 30`, `--json` for scripts.
- `fp --show NAME` prints the description and the Lean statement. `[import Mathlib]` in a hit marks a
  whole-Mathlib statement (heavy to import; see the narrow-imports rule).
- The mirror can be up to a day old: confirm a hit's status and id with the API before importing it.
  If `fp` says semantic search or the reranker is unavailable, `systemctl --user restart fp-embed fp-rerank`.
- **Missions: `pm`** (dbenbenn, 2026-12-14; daily mirror of every visible mission and its milestones,
  ~/claude/p2m-missions). Before starting a mission, check whether someone already runs one on the same
  paper or goal: `pm "paper title or result"`, `pm -s "a milestone's statement"` (milestones, naming their
  mission), `pm --theorem NAME` (missions using a statement), `pm --show ID_OR_NAME`; filters `--status`,
  `--type`, `--creator`, `--field`. Its git history shows how a mission changed day to day.

**Search the neighbouring Lean projects too** (dbenbenn, 2026-09-24), which none of the above
covers: **Lean Pool**, canonical repository `Vilin97/lean-pool` (other copies are forks — check
`fork`/`parent` with `gh api repos/<r>`), both its admitted projects (`LeanPool/projects.yml`) and
its intake list (`candidates/decisions.jsonl`, `candidates/README.md`); and **Tau Ceti**,
`TauCetiProject/TauCeti` and its roadmaps `TauCetiProject/TauCetiRoadmap`. Also **Palomar**
(palomar-registry.org, Tao et al.), a registry of machine-checked results: search its feed
`https://data.palomar-registry.org/recent.json` (entries carry abstract, MSC codes and theorem
names) for the goal and the named results. Registrations are frozen snapshots, not importable. Clone shallowly and
grep: GitHub code search rate-limits after a few queries. A hit is prior art to credit in the
description, and sometimes a reason not to run the mission; an arbitrary GitHub repository found
along the way is less salient. Garrido II was designed without this step, and the Banach–Tarski
paradox turned out to be formalized already in a Lean Pool candidate. These sites are search
sources only: never mirror a mission to GitHub to register it there (dbenbenn, 2026-09-24).

The platform carries a large layer of auto-generated theorems with private definition bundles and
no source text (one account uploaded twelve percent of the catalogue in a week, one stub per
declaration of a machine-generated repository). Read a hit from such an account with that in mind.

## Expansion 3 — the design

List, from the paper: every numbered result; every unnumbered step a proof leans on (the
"clearly" sentences cost lemmas; a proof paragraph's difficulty is concentrated in what it does
not say); every result cited from elsewhere; the definitions needed to state all of it; and what
is left out, with the reason, for the description. Then agree the list with the human. Their
review is the scarce budget, so the shape is settled before the Lean and the read-backs are spent
on it.

Design questions that recur, with the answers we have settled on:

- **Results the paper derives from its goal are milestones too, after the goal.** The docs say
  milestones build toward the goal, but practice and the full-strength rule put the paper's later
  numbered results in the same mission, ordered after it: Chou's goal is Proposition 2.2(b) with
  Corollary 2.4 and Theorem 3.2 after it, Monod's Corollary 3 follows its goal Theorem 1, and
  Erschler–Zheng's Theorem A and headline limit follow its goal Theorem 8.3 (dbenbenn, 2026-10-04).
  Do not move a downstream result to a standalone or tell the human it cannot be a milestone; a
  sequel mission is for scope, not for direction.
- **Auxiliary results are never milestones.** The milestones are the source's own claims. A result
  of ours that backs a note -- a printed formula or a candidate reading fails (the typo rule,
  "conditions only when proven needed"), or a supporting fact the note asserts and the paper does
  not (math claims link to Lean) -- goes in the mission's standalone package
  (`p2m-standalone/<mission>-readings`, as for Moore and Lodha–Moore), named in the mission's
  namespace, linked from the note, listed in `mission.py` `COMPANIONS` so `draft.py verify`
  resolves the name, and published after the mission's Submit. The source's printed version of a
  theorem (the full-strength rule) *is* a source claim and stays a milestone. (dbenbenn,
  2026-10-04, on 28 such items in the Erschler–Zheng Draft: "a claimed 'failure' of the source
  material doesn't belong as a milestone. The milestones should reflect the claims made in the
  source. … those auxiliary results are never milestones." Items dropped from `mission.py` leave the live
  Draft only through `draft.py prune`.) The note cites the theorem in one clause and says what it
  shows, nothing more: not its publication status, not its proof, which is the theorem's own
  explanation. Lemma 2.1's note went from "a standalone theorem, published after this mission and not
  a milestone, proves …" and an account of the counterexample to "'Sufficiently large' cannot be
  dropped: the statement is false at $n = 1$ (`…`)" (dbenbenn, 2026-10-04: "quite accreted", "even
  less accretion").
- **One statement per source sentence.** A proposition with two clauses is one conjunctive
  theorem; splitting it into two milestones is not a decomposition when one induction proves both.
  Anyone who needs a half takes `.1` or `.2`. When the full-strength rule calls for the missing half
  of a sentence (the converse of an "if and only if"), restate the existing milestone as the whole
  sentence; do not add the half as a second milestone (Erschler–Zheng's Kaimanovich–Vershik
  correspondence, merged into one equivalence on dbenbenn's call, 2026-10-05).
- **A step the paper states inside a proof** ("if $G$ is a non-locally finite periodic group then
  $G \in NF \setminus EG$") is a milestone with exactly that sentence's hypotheses and conclusion,
  not the fragment the argument used.
- **A cited theorem stated as a three-way equivalence** of which the paper applies one direction:
  state the direction applied and say so in the title, unless the other directions are cheap.
- **A lemma the paper uses in a special form** (extension of finitely presented by finite) is
  stated in that form; the general textbook form is a separate library contribution.
- **The structure a source builds with ordinals or Lie groups** is replaced by an inductive
  predicate or omitted; say so in the description's Formalization scope and give the Lie-free route in the milestone.
- **Always include the source's full-strength theorems** (dbenbenn, 2026-10-03). A formal
  statement weaker than the source's (a restricted generality, a hypothesis supplied, one direction)
  does not replace it: publish the source's version too, Open if no proof is at hand, as a milestone
  next to the weaker one, and document the gap in the note. Garrido I's Theorems 2.6 and 2.7 were
  formalized for power-set algebras with the extension given as a hypothesis; the bundle audit found
  the gap two weeks after launch, and disclosing it was not enough.
- **Fidelity is about statements, not just truth**: match the paper's constants (`π²/(2θ²) + …`,
  not a convenient weaker bound), generality (the three-variable definition, with the
  specialisation derived), and naming (every numbered result gets a Lean theorem named for it).
- **When the paper has a gap**, closing it is research, not transcription: new mathematics lives
  in its own file and nothing the paper's build needs may depend on it; no result is marked done
  on the strength of mathematics the paper does not contain; a proof that a method is capped is a
  first-class result; state the residue sharply ("the gap reduces to *this* inequality").

**When a milestone is too big, publish its steps.** Read the source's own proof of the result and
publish the ingredients as theorems, linked as milestones ordered immediately before the hard one.
Steps that are not about the source at all ("an increasing homeomorphism of the line has no
non-fixed periodic point") are better published as standalone general theorems. Weakening a
conclusion to what the goal consumes can collapse the apparatus: check whether the proof can be
cut the same way before formalizing the source's version.

## Expansion 4 — the definitions bundle

**Formalize the source's own definition, and try hard before replacing it.** When a notion
looks "delicate" to formalize, that is a reason to work out what the source means precisely, not
to substitute a friendlier equivalent. Read the definition as its cited references make it
precise, formalize that as literally as Lean allows, and move to an alternative only when the
literal one demonstrably cannot be made to work. Say what failed. Avoiding a definition this way
has cost us before: Monod's amenable measured equivalence relations were at first not defined at
all, "because pointwise-measurable means are delicate", and the external milestone was restated
for groups. The source audit then flagged every step of the argument, and dbenbenn asked for the
definition itself (2026-09-29).
A worked case of the same rule: Monod's "the subgroup of $G$ given by all elements that are piecewise in
$\mathrm{PSL}_2(A)$ …" means the elements *of $G$* with that property. Define exactly that -- the
subgroup generated by `{f | f ∈ G ∧ …}`, so it lies in $G$ by construction -- and let a milestone
prove it contains nothing else (the set is already a subgroup), which is the claim the source makes
implicitly. Give every object the source names a definition of its own (Monod's $G$ and $H$ were
first only `G ⊤` and `H ⊤`), and state any identification the source makes ("$H = H(\mathbf{R})$")
as a milestone rather than a docstring. dbenbenn: make the bundle agree with the source as closely
as possible. Keep the source's notion even when a library one would let proofs be reused, and
bridge the two with a milestone: a deep Open milestone that states the source accurately is what
p2m exists for (dbenbenn, 2026-10-01, Lodha–Moore).

**A sentence that introduces notation gets a bundle definition whose type carries the sentence's
assumptions, and the statements use it wherever the source does.** Notation packs claims: Garrido
writes "any element $u \in St(1)$ as $u = (u_0, u_1)$", so the later "$aua = (u_1, u_0)$" asserts
$aua \in St(1)$ as well as the two components. Garrido III first absorbed that sentence into a
general section map defined on every automorphism, so the restriction was written down nowhere,
and M3 was stated with the two components only -- a statement $u \cdot a$ also satisfies. As
`stOnePair : St(1) → Aut(T) × Aut(T)` the notation cannot be applied to $aua$ without a proof that
$aua \in St(1)$, so no statement can drop it. Type the notation with what the defining sentence
assumes, not with what a later result proves: the Remark *shows* the components lie in $\Gamma$,
which is why the codomain is $\mathrm{Aut}(T)^2$ and not $\Gamma^2$. When a gap is found in a
statement whose source uses no such notation, the default fix is simply the missing conjunct.

A bundle holds only the definitions the mission's statements use, sourced to the pages that
define them; a paper that defers its definitions to another paper gets a bundle sourced to that
paper. Reuse published bundles (`Chou.wordBall` served three missions), except one that imports
Mathlib whole or declares a name by `axiom` or `sorry` (dbenbenn, 2026-11-30). Compute each file's
imports from the identifiers it uses, never from a template: the preamble is frozen at publish,
so an unused `import Definitions.X` is a dependency every citing development inherits forever. A
bundle beside the bundle that imports it changes no dependency and is not worth a click.
The same goes for Mathlib: **a statement does not `import Mathlib` whole.** Every proof that imports
the statement starts at ~6.4 GB of the verifier's 7150 MiB with it. The x25519-dalek contracts
needed no Mathlib at all, and their reductions were split for memory only because of that line
(2026-11-23). `scripts/narrow_imports.py MISSION_DIR --write` replaces it with the modules the
statement uses. It accepts a narrowed preamble only if the statement elaborates to the same
`pp.all` term. `draft.py verify` flags a Draft statement that still has the line, and
`publish_standalone.py` refuses one. mission.py `WHOLE_MATHLIB {name: reason}` keeps it on purpose.
A bundle that itself imports Mathlib still costs the full amount, so bundles need narrow imports too.

**A bundle may use Lean's module system and `notation`.** Private probes on 2026-11-21 published a
definitions file with `module`, `public import` and `@[expose] public section` and a `notation`,
and an ordinary (non-module) statement importing it and using the notation (CRC-32 pilot, which
republishes DeepMind's module-format AArch64 semantics). A module-format bundle can import only
module-format files; Mathlib is module-format.
**Metaprogramming is rejected in a bundle too, not only in solutions.** A private probe the same
day (`CrcProbe_macro`) FAILED before compiling, with one line per construct: `macro`, `syntax`,
`declare_syntax_cat`, `macro_rules`, `elab`, and even an import of `TermElabM` ("metaprogramming
is not supported in submissions"). `notation` passes. So a library with a syntax layer (DeepMind's
`Arm64.Trusted.Surface`) is published without it; its elaborators only produce terms the core
modules already define.
The same scanner also rejects **the token `extern` anywhere in code** ("binds a declaration to
native code"), even as an inductive constructor's name, and **interpolated strings `s!"…"`**
("interpolations embed executable terms the guard cannot scan"). Comments and docstrings are not
scanned. Write a `s!` string out as its elaboration, `(toString "a" ++ toString (x) ++ … : String)`,
which yields the identical term. The scanner's rules are not documented, so a large imported
library gets a private dry run under throwaway names before any Submit
(`arm64-semantics-p2m/tools/dryrun_publish.py`).

**Name every concept a statement uses more than once.** A clause written out in several
statements ("finitely additive", "`G`-invariant") is a definition the reader cannot cite and the
source's word never maps onto; define it once in the bundle and use the name. Mathlib's own
theorems often write such clauses inline (`IsFoelner.amenable` does), which is how the Garrido
draft ended up with seven copies of one additivity clause; copying Mathlib's shape is not a
reason to keep them. Say in the prose when the source uses a term it never defines, and what
standard meaning the definition takes.

**A universe-quantified definition must reach the object it will be applied to.** A property
that quantifies over `X : Type v` with `v` independent of the ambient `G : Type u` is stated at
every pair of levels, and a theorem using it can be false at some: Garrido's invariant extension
property, so quantified, made a four-way equivalence false at `u = 1`, `v = 0` (a large simple
group with a free subgroup acts trivially on every smaller set). `Type 0` is too small and an
independent `v` is too loose; `Type (max u v)` keeps "every `X`" and always contains
`ULift G`. Siblings sharing a bundle quantify at one universe: q271's `theorem_2_3` at `{F : Type}`
could not be called from its `Type*` siblings, so the edge 2.10 ← 2.3 cannot exist. And **re-run every local check file whenever a definition changes**: the universe
check written for exactly this had been failing silently since the edit that broke it.

**Every structure and every bundled hypothesis gets a non-trivial example, compiled, before a
statement uses it** (dbenbenn, 2026-12-30, after Anthropic's "Tools for a golden library"). A structure
nothing satisfies makes every theorem that assumes it true and empty, and neither Lean nor a read-back
says so. Build one instance that a reader of the source would recognize, at parameters where the theorem has
content. A degenerate example does not count: the empty set, dimension 0, the zero object, the trivial
group, an endpoint of the parameter range. `QFS.WhitneyBallData` had an instance at $\kappa = 1$, where the
ball is its own Whitney family; for $\kappa > 1$, the only case the paper needs, it had none, because its
field `dyda` quantified over non-measurable functions too, for which `lintegral` is a lower integral. It
passed two human audits and was disproved only in December 2026. If an example is too hard to build now, publish
"an instance exists" as its own Open statement, say in the prose that the results depend on it, and try to
*disprove* it before relying on it. For a definition that is a predicate, compile one object that has the
property and one near-miss that does not.

When Lean needs a structure the paper takes for granted (a quotient known abelian, a rank),
build it so the instance exists by construction and say in the natural-language statement that
the object is isomorphic to the paper's; the read-back will render the construction.

## Expansion 5 — the statements

**Each statement is a workspace module from the start** (dbenbenn, 2026-10-02). A new mission keeps
every statement as `statements/Thm_<NS>_<name>.lean`, byte for byte the module the platform will
publish: imports and opens, a blank line, the statement with proof `sorry`. `scripts/stubs.py
MISSION_DIR` installs them in the workspace at `Theorems/Thm_<NS>_<name>.lean`, and unpublished
bundles (`lib/Def_<name>.lean`) at `Definitions/`, so the local state
is always the current plan:
- **Proving:** a milestone's proof imports its siblings exactly as its submission will.
- **Changing or adding a milestone:** edit or add its file, run `stubs.py`, recompile what
  imports it, and re-run its read-back. `draft.py upload --go` installs the stubs, and `verify`
  reports a stale one as BAD.
- **At Submit:** `fetch_theorems.py` finds the published text identical and retires the stub.

Draft stubs are listed in `Theorems/.drafts.json`, which `published()` ignores, and
`submit_solution.py` refuses a file importing one. A mission with one combined statements file
(everything through Lodha–Moore) gets its stubs generated from its payloads instead.

**Shape each statement like the source's sentence.** The theorem a development proves is chosen
for what the proof needs; the theorem the source states is chosen for what reads well; they
differ more often than not, and the milestone will be linked to the wrong one. This is the most
common defect by far; see *The variant trap* below for how it hides.

Include the section's standing assumptions as the paper states them ("we will always assume that
$A$ is abelian and that $B$ is finitely generated"), even where a proof does not use one; the
general form, if wanted, is a separate theorem. Take quantifier dependence from the result the
proof cites, not only from the sentence: English statements under-specify it, and the intended
strength lives in the cited lemma or in a remark after the statement.
For a conclusion `∃` constants or a constructed object, also look where the paper *uses* the result:
quantify each constant before every parameter a consumer varies afterwards, and state every property of
the object that a consumer's proof uses (q320: a union bound needed Lemma 3.2's C, f, g to lie in a small
span, which the published conclusion omitted, so the goal could not import it). "C denotes a constant that changes from line to line"
hides the order (Tao 1999, oaiq-111: Lemma 3.2's `C₀` stated after `α` could blow up as `α → 0`, so Theorem
1.2 did not follow from it; the uniform form `∃ C₀, ∀ α, …` was published and the printed form reduced to it).

**Add a hypothesis only once a counterexample proves it is needed** (dbenbenn, 2026-10-03, CFW
Corollaries 12–13). When a sentence fails under a strict reading, look first for a reading of the
source's own slack ("up to a null set", "a.e.") under which it holds, and build that into the
definitions; present the strict reading with its counterexample beside the generous one with a
proof sketch, and recommend the generous one unless it fails.

**A printed formula that Lean can express is stated as printed, never "generously".** The generous
reading is for a hypothesis the print omits, not for
replacing a formula the print gives with a safer one. A real cube root of a possibly negative quantity is
`Real.sign s * |s| ^ (1/3 : ℝ)`, not `|s| ^ (1/3 : ℝ)`. Guth–Maynard's Proposition 4.6 first shipped
$|\sum I_m|^{1/3}$ with a note that the print "presupposes" a sign, and dbenbenn caught it in review
(2026-11-05): the printed statement does not presuppose anything, it is simply false if the sum is negative,
and the Lean should say what the paper says.

**Name the object the sentence is about.** When the source asserts a property of a structure it
defines -- a graph, a tree, an action, a relation -- define that structure and state the property of
it, rather than an isomorphism to a model object. CFP §7's "𝒯′ is connected and hence an ordered
rooted binary tree" was stated as a bijection between binary words and integral subintervals: at
least as strong, but the graph 𝒯′ (vertices, left/right-part edges) never appeared, and the source
auditor had to rebuild it to confirm coverage. The direct form defines the edges in the bundle and
states connectedness and tree shape of that graph; the bijection, which later proofs use, becomes a
corollary. `source_audit.py` now asks for a `DIRECTNESS:` line and prints `indirect` findings; treat
one as a refactor to make before the Draft goes out, not as a gap.

**Names** are accurate labels: conclusion, then `_of_` hypotheses in binder order, ASCII, no
subscript abbreviations binders could capture. A name that needs a caution is the wrong name
(`no_free_subgroup` carried a 52-word paragraph; `no_free_subgroup_of_rank_two` deleted it).
An auditor's name check is a style opinion, not a fact: read the argument, do not count the
auditors. Namespaces by author (`Milnor.`, `Wolf.`) keep provenance visible when papers share a
bundle.

**Compile in server shape** — the file the server sees is `preamble` + `formal_statement` — and
rebuild every item that way before Submit; a UI edit is not type-checked and one failing draft
fails the whole submit. A published statement cannot grow: if the paper's result is a
conjunction and you publish two of three clauses, the third goes under a new name.

**A published statement that turns out to be *false* is not the same case**, and must not be
quietly superseded: the platform takes disproofs. `POST /verify` with `proof_type=disprove` and a
`solution` proving the negation of the *whole quantified* statement — wrap the binders into one
`∀` and negate that, not the conclusion. Since platform 0.14.5 (2026-12-08) a disproof may import
`Theorems.Thm_*` as well as `Definitions.Def_*` and Mathlib, provided **every theorem it depends on,
directly or through another import, is Proved** (`prove.md`); an Open dependency gives `FAILED`. So a
large disproof splits like a proof: publish its lemmas, prove them, then import them (MUB6, 2026-12-09:
c3373031 and 451d0978 Disproved in about a minute each by importing the Proved
`OAI.MUB6.fourier_and_family_bound`; p2m-standalone/openai-ports/MUB6). An accepted disproof
flips the theorem to `Disproved`, which is what a reader who lands on it deserves to see;
deprecation says only that someone lost interest. `scripts/submit_verify.py --disprove` sends it.
When dependants need the disproved item, publish in the same run the corrected form the source's own
proof gives (a weakened formula rather than a hypothesis of unknown truth), read-back first; the typo
rule pre-decides it, so no HOLD, and the live milestone's relink goes to FIXES-PENDING (q203).
**Fix the universe.** The verifier elaborates `solution @target`, so if the statement quantifies
over `Type*` and `solution` does too, nothing pins the universe and the verdict is `WA` with
"contains universe level metavariables". State the negation over `Type` and give the
counterexample there: refuting one instance refutes the polymorphic statement, and the check then
instantiates the target at universe 0. Check locally with `theorem _check : False := solution
@Target` beside a sorried copy of the target. **Never redeclare a name from
the target's own preamble**: the verifier imports both files, the clash empties the environment, and the
verdict is `WA` "Unknown identifier `False`". Put the copied definition in another namespace; it matches by
unfolding (Schoenberg disproof, 2026-12-30). dbenbenn pre-approves disproofs of Open false
statements; submit without asking.

**A universe that occurs only under `max` can block an ordinary proof too.** The published
`Garrido.exists_invariant_extension_of_isSetRing` binds `{X : Type (max u v)}` with `v` nowhere
else. Its first solution, built by `build_solution.py` with the published binders copied into
`theorem solution`, came back `WA` "universe level metavariables" (2026-10-04). It was accepted once
`solution` took `{X : Type w}` in a universe of its own: inside, transfer to `ULift.{u} X :
Type (max u w)`, apply the `max`-universe theorem there, and pull back along `Equiv.ulift`.
Unification then only has to set `w := max u v`. A local `example : type_of% @Target := @copy`
did *not* reproduce the failure, so do not count on catching it before submitting. Draft new
statements with every universe occurring bare somewhere (`Type u`, `Type v`), and when one cannot
be, prove the solution in an independent universe from the start.

**The hypothesis that admits too much.** The defect that produces a false statement is usually a
hypothesis that is weaker than the source's, not a wrong conclusion, and a blind read-back will
not catch it: the auditor is describing the Lean, and the Lean does say what they say. Wolf's
"minimal generating set" was read as *no proper subset generates*; that is equivalent to "basis"
for vector spaces and not for `ℤ`-modules, where `{2, 3}` is inclusion-minimal in `ℤ`. **Test a
hypothesis by instantiating the statement at its smallest case and asking what the hypothesis
still admits** — here `n = 1`, where it should have admitted only `{±1}`. Do it for any
hypothesis phrased as a minimality, maximality or independence condition.

**The conclusion that asks for too much.** The mirror case: an *existence* conclusion about
generating families of a finitely generated abelian group ("an independent generating set", "a
basis", "a subfamily that…") holds for free abelian groups and can fail with torsion — the
generating family `{(1,0), (0,2), (0,3)}` of `ℤ²` has no independent generating subfamily. Wolf's
Lemma 3.7 asks for commutators whose images are an independent generating set of each
lower-central factor; it was published, read back and sketched against twice before a class-2
group with `Γ₁ ≅ ℤ⁵ ⊕ ℤ/2` disproved it, because the earlier search tried only torsion-free and
cyclic factors. **Test such a conclusion on a non-cyclic factor with torsion before publishing**,
and when a proof says "choose any … subset", check one exists. The repair is usually the form the
source's own later proof uses (here p. 429: a subfamily generating a free abelian subgroup of
finite index), which is what the dependants needed anyway.

## Expansion 6 — blind read-backs

**A description is not publishable until someone blind-reads the Lean**, including milestones
added to a live mission where no Submit gate exists. Hand an independent agent the declaration,
its preamble and the definition files it imports, and not the prose, the source or your intent,
and ask what the code literally asserts; compare; publish only what survives. Measured across
277 descriptions: 4% defective when written against a source sentence, 32% for research code
written minutes after reading the statement. Rereading cannot catch an error where your
description and your understanding are wrong together.

**Use the tooling, do not rewrite it.** `scripts/readback-brief.md` is the text the auditors get;
`scripts/stage_auditor.py stage <slug> <artifact.lean> [imported-def.lean …]` seals one auditor in
a directory holding only the brief, the artifact, the imported bundles marked as context to expand
inline and not to render, the library roots, a probe wrapper and `scratch/`; `collect` pulls out
the two files, runs the hygiene checks on the publishable one, and prints any `IMPORTS` line the
auditor wrote about an unused import; `teardown` removes the directory. For a whole mission use `stage_auditor.py stage-all MISSION_DIR [NAME…]` and `collect-all
MISSION_DIR [NAME…] [--teardown]`: driven by the same `mission.py` as `draft.py`, they stage each
theorem as its exact publish payload with the bundles it imports, save each prompt to a file, and
file the testimony under the names `draft.py` reads -- a pair that is missing a file or fails a
check goes to `readbacks/_failed/` and never replaces a good read-back. `stage` strips every
comment from what it stages, so pass the real files. The prompt's reply asks for five lines: conventions settled and whether source
settled them, anything unsettled, the name check, unused imported files.

**Order the audits so nothing is read twice** (Viterbo, 2026-10-30: 19 items took 77 read-backs
and 67 source-audit runs, about a third of a week's quota). First the bundle: its read-back, then
its source audit, then one question asked of every definition: *can it make a milestone false or
vacuous?* (an empty class giving ⊤, a junk value, a degenerate case such as a constant loop or a
0-length polygon; `Topology.CWComplex` without a separate `T2Space`: a space with no closed points then counts as a CW complex
of 0-cells, and four CW-approximation statements were Proved that way, 2027-01-01). The c_EHZ definition change came from asking that late, and it re-ran 13 read-backs
and their audits. Only then stage the statements. Collect every statement fix the audits ask
for (renames, added conjuncts) and re-run once, not after each. Write the bundle's note and every
milestone's quoted sentence before the bundle's source audit: its phase 2 reads them, and five of
nine create jobs ran it twice (80-100k tokens each; q518-q523).

**Statement read-backs inherit the bundle's settled conventions.** `stage` records the sha256 of
the stripped artifact (`ARTIFACT.sha256`; `collect-all` keeps it as
`readbacks/<key>.artifact.sha256`). When a statement imports a mission bundle whose collected
read-back is of the current file, `stage-all` copies that audit's `## Conventions settled`
section into `settled-conventions.md`, and the brief tells the auditor to take it as settled and
spend its effort on the statement itself. A stale bundle read-back is named and not passed on.
Before 2026-10-30 every statement auditor re-derived ENNReal division, junk values and empty
infima from Mathlib on its own.

**Two files from one blind reading.** `readback.md` is testimony, published beside the statement
on a draft item: what the declaration literally asserts, in mathematics, no judgment, no Lean
identifiers, no citations. `audit.md` is captain-side: conventions with `file:line`, what the
statement does not say, the name check, the imports. Write the read-back first. Never edit a
read-back; re-run it. Re-run whenever the Lean changes, including an import change that a
read-back described. Only draft proposal items carry testimony on the platform (`PATCH
/theorems/:id` rejects `readback`; `POST /submit-problem` drops it silently), so the repo's
`readbacks/` directory is the only record for anything published directly.

**The text you stage and the library the probe uses can disagree.** An auditor reads the
`.lean` text staged into its directory, but `./probe` elaborates against the workspace's
*compiled* libraries. Edit a definition, stage the new text, and the probe still sees the old
`.olean`: the auditor reasons about one artifact and tests another, and nothing in the sealed
directory shows it. `stage_auditor.py stage` therefore runs `lake build` on every project module
the artifact reads before sealing anything, and refuses to stage if that build fails. The same trap
catches the captain: a checker that elaborates `preamble + formal_statement` proves nothing
about an edit whose module has not been rebuilt.

**The brief is the N-way artifact.** A defect in it corrupts every read-back. Never hand an
auditor a convention (the multiplication order, what a bracket expands to): let them read the
libraries, require a citation per convention and both readings for anything unsettled, say the
body is deliberately `sorry`, name one working directory with relative paths. Keep the rationale
out of the brief, in the private sibling file; enumerate kinds of notation, never your
development's own traps. Batching several declarations into one auditor is fine but each
read-back must be self-contained; a bundle's read-back is one numbered document. Cold-audit
findings are hypotheses: two of thirty-eight were wrong. The measurements are in
`references/audit-evidence.md`.


**The source-side audit (`scripts/source_audit.py`).** The read-back says what the Lean says; it
never sees the source, so it cannot notice that the Lean says less than the source. A second
agent works from the other side, in two phases the tool enforces:

1. `source_audit.py stage MISSION_DIR NAME`: the agent gets the quoted sentence (the “…” of the
   milestone description -- never the Route prose or the natural-language statement) and the page
   images, context pages included since notation is set there (`SOURCE_PDF`, `CONTEXT_PAGES` in
   `mission.py`). It writes `claims.md`: every atomic claim, notation-carried ones marked, and
   the sentence's hypotheses, ending with the line `END OF CLAIMS`.
2. `source_audit.py reveal MISSION_DIR NAME`, which refuses until that line is there, copies in
   the blind read-back; continue the same agent (SendMessage) and it writes `coverage.md`: each
   claim COVERED / WEAKER / MISSING, a **near-miss** object for every gap -- something the Lean
   accepts that the source excludes -- and a VERDICT line. In a headless run give phase 2 instead to
   a fresh foreground agent with the prompt `rephase2` prints: a continued agent runs in the
   background and dies when the turn ends (q517-q522).

**The goal is a milestone for every purpose but the platform's list**: it keeps a
`milestone_title` and a `milestone_description` with its quoted sentence in the mission data,
`draft.py` leaves it off the milestone list as the platform requires, and every audit covers it
like the rest. An item may name `context_pages` where the notions its sentence uses are defined
(Garrido's Theorem 4.1 needs Definition 1.13 on p. 4 and the class EG on p. 7). A cited external
result names its own `source_pdf` and `audit_pages` (the cited paper's pages); `stage` then renders
those and the citing paper's `page` (as `citing-page-*.png`) and tells the auditor which is which.

**The bundle's source audit.** Give the bundle `source_pages` in `mission.py` and run
`source_audit.py stage MISSION_DIR Def_<name>`. Phase 1 inventories every object the source
defines on those pages, with the implicit claims a definition carries ("the subgroup … given by"
asserts a subgroup); phase 2 marks each one LITERAL, ENCODED, STAND-IN or MISSING against the
bundle's read-back. It also checks each definition in every role a statement uses it (assumed or
concluded), and that the bundle note quotes each defining sentence with its subject
(`references/audit-evidence.md`). Monod's G, H and amenable relations were missing or stood in for
until the gap review (2026-09-29).

`collect` files both beside the read-back and exits 1 unless the verdict is `faithful`. Then write
the dispositions (the double-check list says how), fix, and re-run only what changed: a fresh
read-back of the changed statement, and phase 2 against it -- the claims do not change while the
source does not. Measured on Garrido III: M3's missing $aua \in St(1)$ was listed in phase 1 from
the source alone and given the near-miss $u \cdot a$; two faithful controls came back faithful.
About 46k tokens and 100 s per item, roughly the cost of the read-back itself.

## Machine-code missions

A mission about compiled code also loads the companion skill `prove2me-program`: choosing and
provenancing the binary, contracts, executing them before stating them, and what the source audit is
for when the object is a binary (its classification of WEAKER findings overrides the paper-era one).

## Expansion 7 — the prose

**The description.** Write it against `mission_description.md` in the platform's references, which
fixes the section structure and the sentences it requires. First sentence: "This mission formalizes <author, *title*, journal, year,
pages (DOI link)>", with a companion paper in the same sentence. Then the motivation, built from
the papers' own sentences about their context: quote "we will show that…", "raise the question
of whether…"; never paraphrase a cited problem or credit an answer from memory. Then **Setting**
(each definition with its Lean name in backticks and the reading chosen for any ambiguous term,
"normal series" say), **Target** (the goal quoted with page, how it is stated, the milestone
plan), **Formalization scope** (conventions, and what is left out with reasons), **Selected
references**. Display math renders but does not wrap, so use `$$…$$` only for a formula that fits
on one line; a whole sentence set as display math ran off the page on the Chou draft. Keep every statement about what the mission does and does not
prove: that honesty is what makes the rest credible.

**Milestone descriptions are the source's statement.** `mission_captain.md` defines the field as
"the lemma's statement in prose — the shared target agents formalize against", "usually verbatim
from the source paper", and says not to paste the natural-language statement. So: the source's
sentence in quotation marks with its page, first; then, if it earns its paragraph, *Route.* or
*External.* For an unnumbered step the paper does not state, paraphrase and quote only what it
does say. The paper's words never appear outside quotation marks. Keep descriptions in one file
and PATCH them through the milestones endpoint with an echo check.

**Natural-language statements say what the Lean says**, written from the declaration in front of
you and not from a sibling: what it asserts, where it is stronger or weaker than the source,
which hypotheses the source does not state. **A mathematical claim in our own prose** (notes,
descriptions, decisions: that a printed sentence fails, two readings agree, a hypothesis is needed)
**links to a Lean proof** -- a milestone, a printed-fails item, a published lemma -- or is cut;
remarks about the text itself (a misprint, which page defines what) need none (dbenbenn,
2026-10-04). **One home per fact**: the statement's fine print in the NL, the role and the
route in the milestone; a milestone may name its conclusion in one orienting clause. A shared
definition's reading, ambiguity or counterexample is discussed once, in the bundle's note; a
statement's note covers only its own deviations, and a caveat audit's "definition-level gap not
disclosed in this statement" is not a defect (dbenbenn, 2026-10-01). Milestones
are read standalone, so "the previous milestone" is broken for the actual reader.

**Titles are claims.** A substituted verb ("vanish" for "is the identity") and a conjunction
folded into a hyphenated adjective ("slope-one piecewise-linear" for two conditions) both change
the claim; take the verb from the source and grep the proposal for the word you replaced. A
milestone title indexes the source's lemma and may name a result stronger than what is
formalized; the NL and the read-back describe this declaration. Judge each by its yardstick.


## Expansion 8 — upload and verify

`scripts/draft.py MISSION_DIR upload [--go]` and `draft.py MISSION_DIR verify`; the mission
supplies only data, in `MISSION_DIR/mission.py` (the docstring lists what it defines, and
`extract_payloads()` builds each preamble from the bundles its statement uses). A new mission
keeps its prose out of Python: `prose/<name>.md` per item, a front matter of `title:` and
`milestone_title:` lines, the natural-language statement as the body, and an optional
`## Milestone` section for the milestone description. `p2mlib.mission.load` merges the files
into `mission.py`'s items by name and refuses a field set in both places or a file naming no
item. Older missions keep their layout. A p2m-standalone folder (`publish_standalone.py`) works
the same way and refuses a new item whose prose is in `mission.py`, a gendered pronoun in a new item's
title or statement (the explanation check; q286, q338), and an import of a `Def_X` that is neither
published nor a DEFINITIONS entry (entry `name` publishes as `Def_<name>`, the whole suffix; q324). Write the `.md` files
themselves (Write/Edit; when the background guard refuses a direct write, Write into the job's tmp
directory and `cp` the file in) and pass paths to the scripts. A Python string or a bash heredoc
brings the escaping layer back: Lusin–Novikov published `\"Borel\"` with the backslash in five
statements, and an unquoted heredoc expanded `$[0, \infty]$` as arithmetic in three Garrido prose
files (dbenbenn, 2026-10-03: "you have to pass file names around, not heredocs"). The upload creates the proposal once, posts
definitions with their read-backs, reference items, draft theorems, `main_item_id`,
`item_order` and the milestones -- and on every later run re-posts only what differs from the
live Draft, so an unchanged item never loses a confirmation. The verifier compares every field
to the repo, normalising whitespace, flags live items and milestones the repo lacks, and prints
`BAD 0`. Every field means the prose fields too (title, natural-language statement, source), not
only statements and read-backs. Ids live in `proposal.json`. Order: definition references, definition
bundles, the lemmas, the reference milestones, the goal last; milestones in that order too, since
the milestones endpoint's own order is what the human sees numbered.

The endpoints and their edges: an item's `PATCH /mission-proposals/:id/items/:item_id` takes
`theorem_name`, `theorem_title`, `formal_statement`, `natural_language_statement`, `preamble`,
`source`, `tags`, `readback`, `readback_model` and rejects milestone fields; milestone prose goes
to `PATCH /mission-proposals/:id/milestones/:item_id`, which accepts `milestone_title` and returns
`title`; the proposal's `PATCH` takes `description`, `mission_type`, `item_order`,
`main_item_id`. **Never probe a write endpoint with a dummy payload against live prose**;
snapshot first, probe with the real value. `mission_type` is `ResearchPaper` for a paper
(`Textbook`, `OpenProblem` otherwise); a wrong value is fixable on the live mission.

**Swapping a draft item** (a statement that has to change shape): POST the new item with its
fresh read-back, DELETE the old item and its milestone, restore the position in `item_order`,
POST the milestone. The generic tool pattern is `swap_item_server.py NEW OLD…` in a mission's
`tools/`. Editing a draft item clears the human's confirmation of it; PATCHing milestone prose
does not.

## Expansion 10 — the human audit and Submit

**Queue draft proofs before hand-over** (dbenbenn, 2026-11-29: catch a false statement before the
Submit, not after). Once the statement text is stable (read-backs clean, audit-forced fixes made), add
oai-queue `mission_targets` with `"draft": true` and the mission's `repo`: they prove against the
workspace stubs, never submit, look for falsity first and write `FALSE.md` + `HOLD` in their records
when a statement breaks. Order them to find falsity fast: the goal's reduction to its milestones, the
non-vacuity / satisfiability statement (its witness exercises every hook contract together), one
representative per family, then the rest. After Submit, `after_submit` turns the same groups into
ordinary targets (drop `draft`); their repo work carries over. `tracker.py add` refuses a mission with no
draft targets unless given `--no-draft-proofs REASON`, and the card alerts on a missing run or a
FALSE.md. ChaCha20-Poly1305 (2026-12-04) went to review without them, and the queue disproved
nonVacuous and both goals on the first day: `Libc_Pthread`'s no-fail `key_create`, `setspecific`
and `getspecific` were jointly unsatisfiable, which the native harness could not show (it executes the
code, not the hook contracts' joint consistency). A repaired, withdrawn Draft gets draft runs on its
corrected items too.

**Register the Draft with the mission tracker at hand-over**, where the machine has one (the monitoring
page's Missions card; `tracker.py add KEY --proposal ID --repo DIR --memory FILE`, with this mission's
own `--after-submit` and `--after-approval` tasks: its readings package, its queue groups, its pending
live fixes). The human then sees Submit, publishing and review on the card and starts the after-Submit
and post-approval steps there with one click, instead of telling a session that the mission moved.
A step done by hand is marked `tracker.py done KEY STEP`, so the card stops offering it.

The human confirms each draft item on the platform and clicks Submit. Since platform 0.15.0 an agent can confirm items too (`POST /mission-proposals/:id/confirm` with `model` and `item_ids`; `mission_captain.md`, *Review, confirm, and submit*). Do it only when the human asks: read each Lean statement against the source first, confirm by explicit `item_ids`, and leave every item with an open reading or an unproved numerical value to the human (dbenbenn 2027-01-01, thirteen points: 30 of 32). Any later edit of an item clears its confirmation. **Submit is asynchronous**:
one publish job per item, compiled one at a time in `item_order` (about two minutes per theorem
on a busy queue, under a minute on a quiet one). Until the last job finishes the proposal still
reads `status: Draft` with `submitted_at: null`; items gain `theorem_id` one by one, definitions
first (which then show as `reference` items). `GET /publish-jobs?limit=200` is the only place a
failure appears (`FAILED` with `error_message`); a Draft status a quarter of an hour after the
click is not one, a second click does not duplicate jobs, and a run that goes quiet with items
still lacking ids resumes on another click. When the last item publishes the status becomes `In
review`; approval makes it a live mission.

**The one-at-a-time order is the browser's, not the server's.** The server compiles publish jobs
concurrently: Submit's loop sends the next item only when the last one finishes, so a mission
publishes serially, but jobs from `publish_standalone.py` run beside it and do not wait behind it
(2026-10-06: a six-item package published in ~35 minutes, its five statements together in ~17,
while the Erschler–Zheng queue kept its own ~15-minute pace). Never hold a standalone package back
to "not delay" a mission's milestones; publish it when it is ready (dbenbenn: "I bet you could
submit them now without interfering").

**To wait for publication, run `scripts/wait_published.py` as a background command**, never an
ad-hoc loop: `wait_published.py NAME…` exits when each name is published (looked up by name, so a
job that has scrolled out of `/publish-jobs?limit=N` still counts) or one's newest job has FAILED;
`wait_published.py --proposal ID` exits when the Submit queue has drained. Its exit is the
notification. An ad-hoc waiter on `/publish-jobs?limit=6` never exited once later jobs pushed its
job out of the window (2026-10-06). It looks names up in the public catalogue, so it never sees a **private**
item publish and runs to its timeout: poll that item's job with `GET /publish-jobs/<job_id>` instead
(2026-11-21).

**Execute a contract's size parameters at values the callers never use** (Debian M1 disproof
88a8159d; `prove2me-program`, "Execute every contract before stating it").

**A statement of ours disproved while the proposal is In review stops the review.** A mission whose
goal or milestone is false would fail review, so it must not sit in the queue: the moment a disproof
of one of its statements is accepted (often our own queue's, as for libsodium's goal and M2 on
2026-11-24), tell dbenbenn to withdraw it to Draft, then replace each disproved item with its corrected
statement (`_v2`, read-back and source audit as usual), keep the Disproved original out of the
proposal, and hand the Draft back. The tracker card now shows a Disproved statement as an alert under
Needs you (dbenbenn, 2026-11-25), but say it in the session too.

**Do not watch for the approval yourself.** The tracker's "Missions in flight" card shows review and
approval, and dbenbenn starts the after-approval step from it. Approval usually takes more than two hours,
so a session watching the proposal only keeps itself open; do not start one
(dbenbenn, 2026-11-24). Once the Draft is handed over and its tracker entry exists, the session can end.

**"Compile failed" with a "Retry submit" button is the human's to click.** The retry re-runs
Submit, which `mission_captain.md` reserves for the human. What the button does, read from the
site's JavaScript (2026-10-02): `POST /mission-proposals/:id/launch` with `{"dry_run": true}`; then,
in the browser, for each non-reference item in the listed order, `POST
/mission-proposals/:id/items/:item_id/publish`, re-posted every 2 s while the reply says
`compiling` and abandoned after 20 minutes; then `POST /mission-proposals/:id/launch`. A job
PENDING longer than 20 minutes (Lodha–Moore: 20–50) therefore shows "Compile failed" or "Failed to
fetch" while the server job carries on, and each item needs a re-click; published items turn into
references and are skipped. Tell the human this rather than reading the failure as a compile error,
and point to the **Retry submit** button on the mission's tracker card, which runs
`~/claude/claude-private/tools/p2m_submit.py PROPOSAL_ID` (the same calls without the 20-minute cap,
with the API key) as a unit with its own monitor section; the human clicks it, or tells you to run
`tracker.py submit KEY`, never you unasked (2026-11-28).
The failed attempt need not stay visible in `/publish-jobs` (Moore M24, 2026-10-02: only the
re-queued PENDING job was listed). What the captain can do is tell transient from real: run
`scripts/check_server_shape.py MISSION_DIR NAME` on the failed item. It compiled in 3 s locally, so
the failures were the platform's, and the retry published it.

**Bridge others' statements to ours as soon as ours publish** (dbenbenn, 2026-12-16): any Open
statement elsewhere that our goal or milestones imply, consequences included, gets a proof importing
ours right away. While ours is Open that proof is a reduction (`SKETCH_ACCEPTED`), and it resolves when
ours is Proved. The OAI abc mission sat complete for two days before anyone looked: by then other users
had bridged six default-environment abc copies, and Pasten's-exponent problem QED-M082 still took only
an afternoon. A statement in another Lean environment (`mathlib_rev` c5ea003) cannot import ours; list
it for dbenbenn (a relink request to the admins, or a re-port). The tracker's `after_submit` carries
this task.

**A statement is Open the moment its job publishes**, before review and before the last item.
Submit ready solutions as each one comes up; nothing waits for approval. `scripts/submit_all.py
MISSION_DIR --proposal ID --check MOD…` builds and prunes whatever has been published, then
**submits every ready solution at once**. Never submit one by one: six Moore solutions submitted
together all had verdicts within 15 minutes, against about 13 minutes per verdict in series
(dbenbenn, 2026-10-02: "I don't think we ever really want to submit proofs in serial").
- A rejected proof is retried, twice by default, then recorded as `FAILED` and flagged `!!`.
- A late verdict is polled, never resubmitted.
- The run ends by listing everything that needs attention.
- `--build-only` (then `edge_audit.py --local`, then a plain run) is the order when the proofs use
  one another.

When several `submit_solution.py` runs are launched from one background shell command, give every path absolutely and read each log before reporting: bc214's first launch sent one of eight (the other seven died on a relative log redirect) and was reported as eight submitted.

Whoever submits a proof, by any route, watches it to its verdict (no routine does), and fixes and
resubmits a real rejection (dbenbenn, 2026-10-06). After `--replaces`, confirm the old submission's
`deprecated_at`: two stale sketches once stayed live behind an unread "STOPPED … undone" line.

**Every proof carries an explanation**, written before it is submitted:
`MISSION_DIR/explanations/<name>.md`, in prove.md's format.
- It opens with the statement in a `$$…$$` display and the hypotheses the proof uses.
- Then comes the proof idea, then the steps.
- It cites the imported theorems by full name and the file's main lemmas by name.
- `submit_all.py` holds a solution back, unrecorded, until its explanation exists.
- `submit_solution.py --go` refuses without one that passes `p2mlib.explanation`.
- `patch_explanations.py` patches explanations onto submissions already made.

**A statement proved meanwhile gets our proof only if ours is meaningfully different**: correct
edges, or different mathematics (dbenbenn, 2026-10-04). `submit_solution.py` reads the live proofs
at submission time, since a batch built hours earlier can find the theorem proved in between.
- `submit_verify.post_verify` itself refuses a theorem with a live proof (accepted, sketch-accepted
  or pending) unless given `also="<why ours differs or what it replaces>"` (CLI `submit_verify.py --also`);
  `submit_solution.py` passes `checked=True` after its fuller check.
- The same Lean source is a `DUPLICATE`, never submitted.
- A proof with an edge that no live proof has goes in, and the log says what it adds. Our edges are
  checked to be used, so this is a different decomposition, or the other proof inlined a milestone.
- A proof whose edges a live proving proof already includes is held: `ALREADY-PROVED`.
- A held proof waits for a decision, and the decision means reading the other proof. The script
  saves it, Lean and explanation, under `solutions/others/`. Compare the route, the key lemma and
  the edges (`edge_audit.py MISSION` judges whether its edges are false or missing). Then write
  `MISSION_DIR/comparisons/<name>.md`, beginning "Different from <id>: …" or "Same as <id>: …",
  and run `submit_all.py` again. A "Different" proof is submitted with the comparison as
  `--differs`; a "Same" one is recorded `SKIPPED` and settled.

(Lodha–Moore's torsion-free milestone: another user's 252-line direct proof landed first; ours, 20
lines through `G0 ≤ H(ℝ)` and Monod's theorem, still went in, because it records the paper's route
as edges.)

**How a solution is built and what it may import** is in Expansion 11 (*Solutions*). Three
points matter at Submit time: a proof can import any published statement, Open or Proved, from a
live mission or one still in review, but not one the publish queue has not reached (a draft stub;
`submit_all.py` holds such a solution back until the import publishes; once the platform has
published it, `submit_solution.py` and `submit_all.py` run `fetch_theorems.py --names` themselves, and
for one still unpublished the refusal prints that command, c2f2fc9); deprecated theorems are
copied in, never imported; and **a private mission's theorems are private**, so a proof of a
public theorem cannot import them (`unknown import`) until the mission is made public. Check the
goal's imports especially: on QFS the goal's proof repeated Lemma A.1's argument rather than
calling it, which would have dropped the edge goal ← Lemma A.1.

## Expansion 11 — after launch

**Check the target before spending a proof.** Another contributor can close an Open statement while
your prover runs: on the Chou mission `hall_finite_subgroups_of_index` was closed by another user
seven minutes before our proof landed, and the whole proof was wasted. `scripts/watch_targets.py
check <theorem_id>…` is the launch-time guard, one API call, run in the same breath as dispatching
the proof; `watch_targets.py watch …` under a Monitor turns a status flip during a long proof into
an event, and you decide whether to stop the prover. Do not automate the kill: the event is rare
and a half-written proof of a now-closed statement is still evidence of an approach.

**A theorem published after launch joins its mission as a milestone through
`scripts/live_milestones.py`.** `add MISSION --after MILESTONE FILE.md…` inserts one milestone per
file right after the named one, in the order given, and moves later milestones down only as far
as the reading order needs; `edit MISSION MILESTONE FILE.md --reason …` retitles or rewrites one,
with the reason solvers read in its history. Each file is a front matter (`title:`, and for `add`
`theorem:`, the full name to link) over the milestone description; both are dry runs without
`--go`, and `add` skips a theorem a milestone already links. When the new milestone is a stronger
or fuller form of an existing one, edit the neighbour in the same pass: its title says which form
it is (“(power-set form)”), and a sentence that said the fuller statement was out of scope is now
false (Garrido I and Chou, 2026-10-03). Keep the files, with the old texts beside them, in a
p2m-standalone/maintenance folder.

**An external milestone is a target too, and the paper's case may be elementary.** Monod's C9 (the
orbit relation of SL₂(A) on P¹ is not amenable, Carrière–Ghys) was scoped as "needs Zimmer
amenability and CFW; probably its own mission". The special case Monod applies has a five-step
ping-pong proof using only conservativity of one elliptic map, and it was proved in an afternoon
(2026-10-01). Before writing an external milestone off, look for a proof of the *applied* case
rather than of the cited theorem. To parallelize it, write the interfaces first: one file with each
step stated exactly, ending `:= by sorry`, plus the assembled proof of the target from them. Compile
it, so the steps provably fit together. Then give each prover its own file and its statement
verbatim as `chk_<name>`, with helpers in a per-step namespace. Four opus provers closed C9's steps
in under eight minutes each, and the assembly compiled on the first try.

**"Blocked: needs <named theorem>" is not a verdict until these checks have run.** A worker runs them
before recording a blocker or leaving a reduction on a deep cited leaf; a retry runs them again, against
what sibling batches have proved since (q209), before accepting one. RESUME says what was tried, step by step; "not attempted" is a status of its own,
and the next run treats it as open work. From 2026-11-03 to 11-12 over forty such verdicts fell, most on
the first retry, many at 300–2,000 lines a stub where the record had estimated "thousands" or "weeks"
(q293, q342, q350, q354, q357, q358):
- **What does the proof use from it?** Find each use. Read the formal statement's own quantities and model first:
  it may ask less than the print (q883: Σν(hᵢ), not ν(∏hᵢ)), bound only a restricted model (q880), or need an
  object only to exist where the paper computes or constructs it (q884, q907: design the cheapest witness). A qualitative consequence (bounded, attained, an
  integer inequality), or one property of a cited conjunction, often has a short direct proof. q161: one
  symplectic plane instead of Williamson and John. q162: monotonicity of c_EHZ alone, by Clarke's dual
  principle, published standalone (54be58ac). q212: a 130-line count giving e ≥ v instead of
  Hanany–Puder's limit theorem.
- **A reduction to another paper's statement can be circular**: read its `source` and open leaves first; a leaf
  citing the paper you are proving is no progress (q693, q908).
- **Search prove2.me for the prerequisite and for its textbook ingredients**, by their standard names,
  by a plain description of each with `fp "…"` (Expansion 2, *Local search*), and by any namespace whose
  hits look related. q188: Arveson and Wittstock were already Proved. q210: the
  approximate functional equation was there as Riemann–Siegel (`RSInt`). q310, q340, q291: minimax
  (`AGT.zero_sum_minimax`), hypergraph Ramsey, the Jordan curve theorem, invariance of domain,
  Janiszewski, and the Riemann mapping and Carathéodory–Torhorst theorems (q363); for any planar step, also the disk-crossing lemma `RepellingPairs.walks_meet_of_cyclicallyOrdered`
  (q355). q190: teorth/expdb ports for analytic number theory. Search two more places: the paper itself
  for its authors' own Lean ("Lean", "formaliz", "github", "code availability"; q345, q351; building it is
  pre-approved after a scan for `#eval`, `run_cmd`, `elab`, `macro`, IO, `unsafe`, `axiom`), and the
  accepted solutions of Proved theorems whose proofs must contain the machinery
  (`GET /submissions/:id/solution`), for an internal lemma or a whole layer (q290: a log⁹ fourth moment
  inside a T^ε one; q692: a circuit parser; q693: Tarski–Seidenberg). Our own records hold more that
  was never published (Pinsker, bilinear minimax, a compiler to `RAMProgram`, chaining):
  `rg -il '<name>' ~/claude/p2m-standalone/missions/*/proofs` (q392, q405, q419, q422).
- **Does a sibling supply the object, or a weaker bound that suffices?** q184: siblings replaced
  Hahn–Banach and Choi. q209: a cited reflection lemma was the B-process another batch had just proved.
- **Is the abstract hypothesis concrete in the applied case?** q188: a finite-dimensional operator space
  needs no Ruan. For a symmetric object (a regular tree, a free group's Cayley graph, a phase with a
  scaling symmetry), write its exact recursion or rescaling first. q218: an eigenfunction gave Puder's
  cogrowth bound; q341: a supersolution of the exact local recursion bounded a growth rate above, and
  the same function truncated was the Rayleigh test function below. q207: rescaling made every
  stationary-phase integral one constant. T38 (2026-11-14): a universality theorem (BvH Cor 2.17) applied to
  bounded summands with ‖X‖² ≈ ‖EX²‖ needed only a Lindeberg swap on tr(1+θM/n)ⁿ against the Gaussian of equal
  covariance, whose norm bound was already Proved (`GaussianMatrix.sudakov_fernique`); two parked papers bypassed.
- **Do the estimates fed in have structure a crude substitute can use?** q163: layer-cake interpolation
  instead of Riesz–Thorin. q208: a truncated Taylor series in log(n/N) instead of a smooth-cutoff Fourier
  step. Record the substitute in the Blueprint docstring.
- **Write the finite-dimensional problem a cited existence or minimization theorem reduces to**, then ask
  whether a duality or KKT certificate gives each inequality (q166). Likewise a paper's computer search: let an
  untrusted script find a small case tree with linear certificates at the leaves before sizing the proof by
  the paper's algorithm (q877: 3.75M nodes became 499 LP duals; q860: 432 patterns, 71 nodes).
- **Isolate the deep step.** Read the cited proof step by step: usually one step needs the missing
  machinery (q338: Bourgain's inequality, one of Hatami's four steps). Publish that step standalone
  (read-back first) in the weakest form the rest uses: the paper's own sentence saying what the technique
  delivers here (q336), the conjunct actually used when the other is blocked (q354), or for a computation
  the verifier cannot run, `∃ d, check P d = true`, checked by diffing the bundle's checker against the
  authors' (q356). When the deep step is one external lemma whose proof the source omits, reconstruct that
  proof with standard tools, and re-derive the cited combinatorics for exactly the applied range, where tight
  bounds make cases vanish (q366: Szőnyi–Weiner's planar case by a subresultant determinant, 10 Parts). Submit the dependant as a reduction to it in the same run (q186). "No work submitted"
  leaves the dependant with no decomposition, while the deep cited theory belongs on that one Open leaf.
- **Calibrate rather than estimate.** Sketch the shortest textbook proof against what is Proved before
  reducing to a deeper cited result (q289). A leaf named for a classical theorem is not deep until a
  combinatorial proof has been looked for (q364: Borsuk–Ulam in every dimension by Tucker's lemma on the Kuhn
  triangulation, 1,900 lines in an hour). Then write the Blueprint (below), with the route and constants
  worked out per stub, and send provers at the two riskiest stubs; their times replace the estimate (q350).
  Only a stub that needs theory Mathlib lacks, with nothing routing around it, is a blocker.

The same pattern scales to whole theorems. In a **Blueprint**, the definitions are concrete, every
lemma is `sorry`, and the main theorem is proved from those lemmas. The provers write
`Part<X>.lean` files that restate their lemmas verbatim under `namespace <NS>.Part<X>`, and they
follow a shared brief that holds the mathematics part by part. `scripts/assemble_blueprint.py
BLUEPRINT OUT PARTS… [--target NAME]` merges the result into one file:
- every `Solutions.*` helper module the Blueprint or a Part imports is inlined, so the assembled
  file never keeps `import Solutions.` (42aa390; oaiq-121 spliced it by hand), except a Part
  listed on the command line, which is assembled once as a Part ahead of its importers (list
  every Part, including one another Part imports; q155 hit "already declared" before); a helper
  that imports the Blueprint or a Part is assembled as a Part, after what it uses (q188);
- every stub becomes `alias foo := Part<X>.foo`, and so does an unfinished Blueprint proof
  (one containing `sorry`) that a Part restates with the same elaborated type (q187);
- every Part declaration is placed by a dependency sort, after the Blueprint items it mentions and
  after the first declaration of any namespace its `open` names (q181); `#print`/`#check`/`#eval`
  lines are dropped, hoisted `universe` lines are not repeated (q167), and scopes a Part leaves open
  are closed (q182);
- a Part may import the Blueprint module, or be **copy-header**: import only Mathlib,
  `Definitions.*` and `Theorems.*`, with the Blueprint's text and its assumed `sorry` stubs copied
  at its head, so each prover compiles alone in seconds (q159: 20 Parts on Tao §4). The copies
  are checked verbatim against the Blueprint and dropped; a changed copy is refused, and a stub
  proved under the Blueprint's own name with the same statement is moved into `Part<X>` (q195).
  Briefs say: copy Blueprint text but never change it, and prove targets in `Part<X>`. A Part that
  needs a `Solutions.*` helper is not copy-header: it imports the Blueprint (its copies are kept
  and fail as "already declared", mms-bansal-walk);
- `--target <published name>` renames the Blueprint's theorem of that name `_dev` (one whose last
  component is the name, or the name plus `_dev`, is called as it is: q165, q208) and appends
  `theorem solution`; `--published STUB=Theorems.MODULE` proves a stub by a published statement,
  imported, instead of a Part; then `prune_solution.py --check`;
- the output is then elaborated: an error, or a leftover `sorry` (each named) without
  `--allow-sorry`, exits nonzero, and `prune_solution.py` refuses input that does not elaborate
  (it used to fall back to name-based pruning and delete load-bearing declarations, q167).

When an assembly still fails for Parts that import one another, the staged route is reliable,
because Lean checks the layering. Build a `Defs` module (the Blueprint minus its stubs), then the Parts
as real modules, then one stage module per stub group with each stub an `alias` of its Part. Merge them
with `merge.py` (q188: 5,073 lines passed `prune_solution.py --check` first time;
strong-convergence-mission `proofs/exists_linearization/final/`).

A Blueprint may stack on another (q284): give the top Blueprint and every Part on the command line, but not the inner
Blueprint (it is found through the imports; listed, it is taken for a Part: q881),
and the inner one is assembled first with its stubs aliased to them. A Part namespaced outside
`<Blueprint namespace>.Part<X>` is refused or warned about by name (q353).

Placing a Part's chunks by position fails in both directions. A helper defined before a
late-stubbed target can be used by an early one, and a helper can mention a definition that the
Blueprint gives after the stub. Two jobs show the pattern working:
- the F-amenability Chornyi child (2026-10-02): six parts, about 1,550 lines, 90 minutes;
- the Lodha–Moore Lemma 5.6 counterexample: four of its five parts in under ten minutes each.

Each prover builds its own `.olean` of the Blueprint (`lake build <module>` builds only that
module) and finishes with `lake build` of its Part: `lake env lean` accepts auto-bound implicits that
the verifier and an importing Part reject (q202).

The pattern scales to research-level external milestones. On 2026-10-03, overnight, it closed:
- Monod 2023 Theorem 5.1: six parts, about 3,450 lines;
- the general Carrière–Ghys theorem (Lodha–Moore Theorem 2.2): eight parts, including Jørgensen's
  sequence, Tits's embedding lemma and ping-pong over a normed field;
- Kaimanovich's "F is not Liouville": four parts.

Most parts took 5 to 20 minutes.

What made it work:
- **Write the Blueprint so the main theorem compiles from its stubs.** Check every stub for truth
  before dispatch: a false stub wastes a prover. Give each stub its hypotheses as its own binders, never
  section `variable`s, which Lean drops when the statement does not mention them (q413: a stub lost
  `0 < m` and turned false). Instantiate each type-parametrized stub at the empty
  type and `Unit` (q343: an existential over maps into `X` failed at empty `X`), and a conclusion that builds
  a map into `Fin b` at `b = 0` (q364). When a prover finds a
  cited step false, it states that step as a sorried lemma with the counterexample, and the captain writes
  the corrected argument into the notes before the next round (q350, q338: printed constants and an
  Observation were wrong); provers formalize a written repair well and rarely invent one.
- **Check each interface before dispatch.** For every stub that feeds another, write out the measure,
  weight and exponent on both sides and check that they match: a scoping plan's "gives" is a claim to
  verify (q164: the linearization gave the weight |ψ|^p where the leaf needed |ψ|^q). On a research-level
  leaf, write the whole argument with explicit constants in PLAN.md before any Lean (q165: four provers
  closed nine stubs in 30 minutes).
- **Read each stub as Lean prints it** (`#check @stub`): `∫ x, f x + C` integrates the `+ C` too
  (q199; lean-pitfalls.md, "A binder term swallows the `+` after it").
- **State the stubs so that each could be a published statement** (bundle definitions only). Then a
  solution that `prune_solution.py --check` marks SPLIT (past the probe reach of a learned verifier limit:
  today over 130 s CPU, or memory) splits at its stubs before its first submission. One it marks PROBE (a
  little over a limit: today 100–130 s) is submitted once as it is and its verdict logged with
  `verifier_limits.py record` (the line it prints), and split only if it fails (dbenbenn 2026-11-29: the 100 s
  limit rests on October timeouts, with no logged try above it since). To split: publish the shared definitions as a bundle and the stubs that
  partition the time as statements, and assemble each piece with `--target` and `--published` for the
  others (q167: 9 pieces of 11–42 s; q200: 8 of 8–31 s; all accepted first time). If the Parts' times
  already sum past 100 s, plan the cut before assembling.
- **In a mission, a step that is itself a milestone is not a Route lemma.** Import its statement
  stub (`stubs.py`) and call it by its published name, in either direction of an iff; only that
  milestone's own `chk_` proves it from the route. CFW's Blueprint (2026-10-03) stated Theorem 10,
  Lemmas 3–9, Dye and Zimmer as Route lemmas (`theorem10`, `lemma3`, …) and every other proof
  called those, so all its edges had to be recovered by rewire after the fact, which matched
  `theorem10` to an unrelated published `BlockCycleRotation.theorem10` and could not see the goal's
  use of one direction of Theorem 10. Rewired onto the stubs, `check_complete.py` reports each
  milestone's real dependencies, and `build_solutions.py` has nothing left to guess.
- **Brief the mathematics per part, then say "any correct route".** The provers repeatedly found
  better routes than the brief's: Mathlib's `FreeGroup.injective_lift_of_ping_pong`; transience via
  a Hardy inequality on a binary tree in the Schreier graph plus a Dirichlet-form bound on the
  truncated Green function, with no comparison theorem; Zariski's lemma for cyclotomic finiteness.
- **Give the riskiest part a second, independent prover** in its own file (`PartT2.lean`, its own
  namespace, told not to read the other), and stop the slower one.
- **Run `assemble_blueprint.py` on the parts already finished** while the rest still run. Interim
  assemblies catch name and scope problems early.
- **Copy each Part into the repo's `proofs/` as it lands**, not at the end: provers write into the
  workspace, and a killed run leaves finished Parts there untracked (q157, Viterbo maxsys).
  `workspace_audit.py --folder FOLDER` lists any without a copy.
- **To port a whole method to a new model, give each Part whole to one prover, with our earlier proofs as
  templates.** bc214 (2026-11-16, Bordenave–Collins for permutations and matchings): 14 Parts of 2–10 stubs
  each, about 45 stubs and 16.5k lines; every Part closed first time in 4–15 minutes against a Blueprint
  written before any proof. An assembly Part (here the upper tail) dispatched in the first wave tests the
  interfaces while the long Parts run. A later Part's brief lists the finished Parts' reusable lemmas and
  traps (there: `rw`/`simp`/`group` fail on inverses in `Monoid.Coprod`, an instance diamond; use `exact`).
  Assemble by copying the tree with one `Close<X>` module per Part restating its stubs, in dependency order
  (`missions/bc214-fable/tools/assemble_bcf.py`), then cut at the stubs by measured CPU.
- **When moments are not rational, condition until they are.** inv-fable (2026-11-16, uniform random involutions,
  ~16k lines, one evening): conditioning on the fixed-point counts κ made every expectation rational in 1/N along rays
  with κ fixed, and a second-order engine with constants explicit in `1 + Σκ` (Markov grid starts at max(Cq², κ)) was
  uniform enough to mix back over κ ≲ √N. The quadratic-in-κ coefficient (two fixed points) needed its own
  first-passage bound. When all Parts are dispatched and a slot is free, give it to an independent second prover on
  the riskiest open Part (both A2 provers finished; keep the first, archive the other).
- **Every prover or helper brief says "do not spawn agents"** when the run has an agent cap: a q159
  helper briefed to "optimize" spawned five of its own.

**Naming rules for check blocks:**
- `build_solutions.py` drops every declaration named `chk_…` except the target's. A Blueprint lemma
  called `chk_exists_…` vanished from the solution and broke it, so reserve the prefix for
  milestone check blocks.
- `check_complete.py` finds a milestone's proof only as `<mission namespace>.chk_<name>`. A block
  in `LodhaMoore.Dev.LM7` was "no proof"; moved into `namespace LodhaMoore`, it was found.
- When a new module replaces an old `sorry` check block, rename the old one away from `chk_`.

**Before choosing overnight targets, list the live Open theorems of every mission.** Use
`GET /theorems?mission_id=…`, not the memory of what is complete. One sweep found five unexpected
Open items: two other-user helpers, an old (3.3) and two deliberately superseded statements. Three
were closed within the hour from published theorems.

**A solution submitted outside `submit_all.py` while it runs:** the script keeps `submitted.json`
in memory and rewrites it. Stop it, record the submission (e.g.
`"SKETCH_ACCEPTED <sid>"`), and restart it with the same arguments, adding any new check modules.
Otherwise the entry is overwritten, or the statement is submitted twice.

**A script that has had a bug is tracked and reused.** Every per-mission copy of a job carried its
own defects, and each fix stayed stranded in one repo. When a one-off script needs a fix, or the
same job is about to be written a second time, it moves into `scripts/` here. A finished mission's
repo is archived: leave it alone even when an audit finds a bug there, and work on copies of its
files elsewhere (dbenbenn, 2026-09-24).

**The platform serves every submission's Lean source.** `GET /submissions/:id/solution` returns
`content`, the exact `solution.lean`, for any submission, other users' and failed ones included.
Use it to compare proofs, to audit edges, and to read how someone else proved a lemma; never infer
a proof from local files.

**Write each milestone's proof against its siblings' stubs.** A proof that needs a sibling
imports `Theorems.Thm_<NS>_<sibling>` (installed by `stubs.py`), not a copy of it, so the edge is
written deliberately, following the source, instead of recovered afterwards. A proof importing an
unproved sibling is a reduction, as on the platform. The development is complete when every
milestone's proof compiles, its only `sorry`s come through sibling imports, every imported sibling
has a proof, and the imports among milestones are acyclic: `scripts/check_complete.py MISSION_DIR
CHECK_MODULE…` checks exactly that, and also catches a `chk_` proof that states something other
than its milestone (Lodha–Moore's torsion proof took milestone 1 as a hypothesis).

**Solutions: merge → `rewire.py` → `prune_solution.py --check` → `submit_solution.py`.**
- **Fetch first.** After Submit, `scripts/fetch_theorems.py MISSION…` writes every published
  theorem and bundle into `Theorems/` and `Definitions/` in server shape and builds them, so
  solutions import exactly what the verifier compiles against, and the guards below know every
  published name.
- **Merge.** Keep the development as small modules that import each other, and concatenate with
  `scripts/merge.py OUT MODULE…` (each module its own section; drops a declaration repeated
  verbatim, refuses one whose full name repeats with different text, or a `theorem solution`),
  ending with `theorem solution` stated verbatim. `build_solution.py` does this for one theorem.
  An ordinary Lean project rather than `Solutions/` modules (QFS) is merged module by module in
  `section … end`, then `scripts/resolve_imports.py BODY OUT --src DIR` imports each unknown name
  that is published and Proved and inlines the rest.
- **Rewire**, always, not as a repair: `scripts/rewire.py FILE --target NAME -o OUT` asks Lean which
  theorems of the file state a published theorem under any name, turns each into a call to the
  published theorem, adds the import, prunes and compiles. It cannot see a lemma that is a *part*
  or a *consequence* of a published statement, nor a definition rebuilt inline (Moore's
  `reduced_unique` and `exists_reduced_equiv` are the two halves of a published `∃!`; CFP §7 shipped
  five such solutions, among them Theorem 7.2 with the published Δ₁ conjugation rebuilt inline).
  `edge_audit.py --local SOLUTIONS_DIR` catches those: its SHARED section lists each pair of
  solutions whose top proofs name a common declaration of their own while neither reaches the
  other. Read each pair; a shared basic lemma is fine, and when the step *is* the sibling's
  statement, take it from the published theorem.
- **Prune** with `scripts/prune_solution.py FILE --check`. Concatenation pulls in whole modules
  (one Chou submission was 684 lines, 205 reachable), and an unused copy of a published theorem
  reads as a missing edge that someone will "fix" into a false one. It keeps what Lean says is
  reachable from `solution`, treats every attributed declaration and `instance` as a root, and
  `--check` re-elaborates with `-DautoImplicit=false`, as the verifier does. Then re-elaborate the
  published statement locally and discharge it with `solution <binders>`: that is the server's
  type check. **A solution imports the Mathlib modules its development imports, never all of Mathlib
  by default**: `build_solution.py` passes the modules' own imports on, `resolve_imports.py` adds no
  Mathlib of its own (`--module Mathlib` asks for all of it), and `--check` prints `WHOLE MATHLIB`
  for a file that still has the bare line. Narrow that before splitting for memory or time: q446's
  fnOk_montgomeryPoint_mul_v2 was 7559 MiB / 116 s with it, 2929 MiB / 92 s on its six modules
  (2026-11-23).
- **Submit** with `scripts/submit_solution.py THEOREM FILE [--replaces OLD_SID…]` (it calls
  `submit_verify.py`, the bare `POST /verify`). It refuses a `theorem solution` inside a
  `namespace` (close it and write `open Ns in`), `macro`/`syntax`/`elab` (the soundness guard
  rejects them even unused), and a copy of a different published theorem whose module the file
  does not import (`--allow-copy NAME` for a genuine name clash); it requires the new sketch's
  edges to equal the file's imports, refuses edges equal to a live proof's (DUPLICATE) unless
  `--replaces` names it, and retires replaced proofs through `deprecate.py`.
- **Audit** with `scripts/edge_audit.py MISSION…` after a mission's solutions land: it reads every
  live proof's source and has Lean judge each import, reporting INCORRECT, MISSING, SHARED and
  UNCHECKED.

A solution may import any platform theorem as `Theorems.Thm_<Namespace>_<name>`, the mission's
definitions and Mathlib; never another solution or its own target. Importing only Proved theorems
gives `ACCEPTED`; importing an Open one gives `SKETCH_ACCEPTED`, a reduction whose imports become
the target's decomposition children, and the target resolves to Proved when every leaf is
(`prove.md`, `missions.md`). A reduction is the right submission when the decomposition is what
you have and the leaves are worth publishing for others; a full proof when you have the whole
argument and want the milestone Proved now. Post every solution as soon as its own statement is published;
waiting for each dependency layer's verdicts only adds delay (dbenbenn, 2026-09-24). Poll verdicts
with `GET /verify?submission_id=…` (the documented `GET /submission/{id}` 404s). Explanations stay
patchable.

**Metadata and edits on the live mission.** `PATCH /missions/:id` takes `name`, `description`,
`mission_type`, `field_ids`, `main_statement`. After a live edit the proposal snapshot lies:
read the live copy from `GET /missions?limit=…&visibility=public` (or `private`; without the filter the listing
runs into the server's statement timeout on a bad day, 2026-12-31), not from the proposal. `GET
/missions/:id/milestones` truncates silently at 20; pass `?limit=100`. A defect found after
launch is fixed by publishing a corrected statement and relinking with `PATCH /milestones/:id`
and a `reason`, never by softening the description. `DELETE` on a milestone cascades its history
with no undo: archive first, confirm with the human. Mission pages are addressed by URL-encoded
name; the id form renders "doesn't exist" while answering 200. Out-of-date live text (a proved item
still called open, a stale route) is fixed without asking (dbenbenn, 2026-10-06), keeping
before/after copies in `p2m-standalone/maintenance/`; that covers text, not new milestones or relinks.

**Milestones added post-launch** go through `POST /submit-problem`, immediate and with no
read-back field, so the blind read-back runs before the POST and the repo keeps it.

**The record.** The repo holds the sources, statements, read-backs with their audits, the
scripts, `proposal_state.json`, `published_ids.json`, solutions and explanations, and the tools
the session wrote (copy them out of the job scratch directory before it disappears). Keep audit
inputs as evidence, never bulk-edited (`chmod` both the files and the directory: `sed -i` needs
the directory writable, a redirect needs the file). Render prose fields to markdown so edits diff.

**Lessons go here, not into memory.** Process rules and the human's standing permissions belong
in this file, in the public skills repo, committed and pushed in the same turn; memories hold only
generic preferences and the state of live work. When a mission teaches something, edit the
algorithm, the list or an expansion.
Headless queue workers do not edit this file or `references/`: they file lessons in the lessons
inbox (`p2m-standalone/openai-ports/lessons-inbox`), and `sync_workspace.py` counts what is
waiting. Triage them at the next opportunity with the `lessons-triage` skill (private; the bar:
recurring, expensive, and no tool can catch it; otherwise drop), then delete the files.

---

# Lessons behind the steps

## The irreversible surface

**`formal_statement`, `theorem_name`, `preamble` and definition code freeze at publish.**
A statement's docstring would be part of `formal_statement` and freeze with it, which is why a
published statement carries none (the double-check list).
`theorem_title`, `natural_language_statement`, `source`, `tags` and a solution's `explanation`
stay patchable forever, definitions included (`contribute.md`'s table omits `theorem_title` and
is wrong; verified against the API). Two paths reach publish: `POST /submit-problem` and
`/submit-definition` publish at the POST; a mission proposal publishes at Submit, and until then
every draft field is editable, statements included. Do not carry over the belief that a drafted
statement is committed. Get the statement right before publishing, not the proof; verify
mechanically that the published statement matches the repo's.

**Never rename, move, delete or reuse the name of a repo that published items link into.** GitHub
redirects a renamed repo only until another takes the old name. Grep the mission's live JSON for the
URL first; a public release gets a new repo name (QFS, 2026-09-28: `quadratic-forms-sobolev-lean`).

## The variant trap

In one paper it recurred five times: Corollary 3.6, Theorem 5.15, Proposition 5.14, Lemma A.1
and equation (15) were each milestoned to the variant the development used, found only by reading
the source sentence against the linked Lean. How they hide: a quantifier hoisted (the sentence
puts $C$ after $\Gamma$, the cited proposition says $C = C(d, \vartheta)$); a spurious hypothesis
the source never states; an invented object built to repair a gap, so the variants are
incomparable; a trailing clause dropped ("in particular, if $\Omega$ is a ball…" is a second
assertion); a step reformulated because the proof needed half of it; a fragment of a proof
sentence with a hypothesis removed because the fragment holds without it. The remedy is always
cheap: publish the source's own statement, derive it from the variant, link that, name the
variant in the description.

## When the sentence outruns its citation

The variant trap is the development drifting from the source. This is the mirror image: the
*source's own sentence* claims more than the results it cites deliver, and formalizing the
sentence faithfully produces a statement nobody can prove.

Chou (1980), p. 400: "Now $C$ is finitely presented … By applying Lemmas 1 and 2 of Milnor we
conclude that $A$ is finitely generated." We published exactly that, twice. But Milnor's Lemma 2
concludes only that $A$ is *normally* generated by finitely many elements; the passage to finite
generation is his Lemma 3, stated for a **polycyclic** quotient, whose proof spends polycyclicity
on the normal form that makes the induction finite. Chou's own use is sound, because his quotient
is almost nilpotent; the sentence, read literally, is not supported. The statement turned out to be
true unless a finitely presented group of intermediate growth exists — an open problem — so as a
milestone it was a trap that could absorb unbounded solver effort.

What makes this one hard to see: the sentence is *true in context*, the author is not wrong, and
the hypotheses the author actually has are stronger than the ones the sentence names. A read-back
cannot catch it, because the Lean says exactly what the prose says. Only reading the cited lemmas
catches it.

So, whenever a statement's justification is a citation rather than a proof on the page:

- Read the cited results yourself, in their own source, before publishing.
- Check the hypotheses the author *has* at that point against the hypotheses the sentence *names*.
  Where they differ, the narrower ones are usually the honest statement.
- Prefer the hypothesis the cited proof actually uses. Here, "the quotient is virtually polycyclic"
  is both what Milnor proves and what every use in the paper supplies, and the corrected statement
  needs no finite presentation at all.
- If it is already published: the statement is frozen, so publish the corrected one, relink the
  milestones with a `reason`, and patch the old statement's prose to say what its cited argument
  does and does not give. Do not leave an unprovable statement carrying a milestone.

The same gap opens from the other side when the audit chooses the *strongest reading* of a
conclusion. Viterbo's Remark 1.8 says "not symplectomorphic to the ball". The audit marked COVERED
a statement that forbids even a symplectomorphism between the open interiors with no boundary
condition. For a negated existence, the weakest notion of map makes the strongest claim. Kerman's
argument, through the theorem the paper cites, needs a Zoll boundary, so it excludes only maps smooth
up to the boundary. The milestone was published beyond what the paper's proof reaches (q168,
2026-11-04), and closing it needed literature the paper never cites. So when a source audit reports
`STRENGTH: strongest` (`source_audit.py` prints it), ask whether the source's proof, with what it
cites, reaches that reading. If it does not, take it to the gap review before publishing.

## Publish the statement before the proof

Publishing a statement with no solution leaves it `Open`; milestone it, and someone may close it.
The duty that comes with it: type-check, work the proof far enough to be confident (close the
constant arithmetic), and write the route into the milestone. A prose argument for a side claim
in a description can be retired into a citation by publishing the claim as its own `Open`
statement; pin its objects by pointwise hypotheses rather than a new definition, and keep
`source` honest about what the source supplies.

## Verifier failures

Failures that no local build reproduces. The detail and the case behind each is in
`references/verifier-failures.md`.

| Symptom | Cause and remedy |
|---|---|
| `WA`, no location: "Unknown identifier `<target>`", "Unknown constant `_check`" | The solution file declares the target's full name with a different signature. Rename the development's theorem; `solution` is the only declaration matching the target. |
| `CE` "Unknown constant `<target>`" | The solution mentions the target, which is not in scope when it compiles. Write `theorem solution : type_of% @T_dev := @T_dev`. |
| `WA` "universe level metavariables" | A universe nothing pins: see Expansion 5 (disproofs, and universes only under `max`). |
| `WA` "does not match the target type", `CoeT` typeclass timeout | A raw `Classical.choose (Classical.choose_spec …)` in a binder type. Name it with `let` after the colon. |
| `WA` "failed to synthesize CoeT (∀ {H : Type ?u.4} …) x (∀ {H : Type ?u.3} …)", printed types identical | A universe-polymorphic statement with a heavy type: the verifier's plain type comparison fails and its `CoeT` fallback runs out of `typeclass` budget (opus-kadison, oaiq-039). Never resubmit unchanged: the local check (`localcheck`, since 19c7a63) runs that fallback; state it monomorphically if every importer is, or `carve.py fold` it into its importers' pieces. |
| "unknown universe level", or `SORRY` on a declaration above the real fault | The verifier runs with `autoImplicit` off and `lake env lean` does not. Hoist every `universe` line to the top of an assembled file. |
| "FAILED: Compilation timed out after 300s", "Verification timed out after 300s" | The item itself is slow. Past the learned limit's probe reach (`prune_solution.py --check` says SPLIT), split before submitting; a PROBE is submitted once as is and its verdict logged (`verifier_limits.py record`); under the limit, retry unchanged and split after about two real timeouts. An 84 s piece timed out once and was accepted unchanged on the retry (bc214, 2026-11-16); prepare the split while the retry runs. |
| `WA` "stuck at solving universe constraint `max ?a ?v =?= max ?b ?v`" | A universe that occurs only under `max` in a statement with heavy binders (oaiq-124). The local check reports it since 2442579; fold the statement, or restate it with every universe bare. |
| `SORRY` on a carved piece whose local `#print axioms` is clean | The server could not elaborate it (an unknown identifier, say). Compile the *submitted* source against the published bundles before resubmitting (oaiq-120). |
| "Module compilation timed out" | A cold worker building imported bundles. Retry unchanged, never split, unless an imported *statement* module takes over about 90 s locally (`lean -o`): then every importer fails, and the statement needs restating (its large sides as `abbrev`s in a bundle). If it repeats, time the item *with its .olean* (`prune_solution.py --check` does since 2026-11-17; a plain `lean` does not): writing it can cost several times the elaboration when the file states lemmas with huge elaborated types. q348: 30 s plain, 140 s with the .olean, 15+ timeouts; moving those lemmas into bundles, one per bundle, made the piece 17 s. |
| `whnf` heartbeat timeout on the server only | A `rfl` proof: rewrite it without the deep unfolding. A definition: `set_option maxHeartbeats 1000000 in`. |
| Publish: "formal statement does not compile: … Unknown constant `<name>`", local compile clean | A `namespace` command in the *preamble* (2026-10-14). Keep the preamble to imports, `open` and `variable`; put `namespace … end` in `formal_statement`, or name the theorem fully qualified. |
| "Source too large for token scanner" | The 1 MiB cap. Split into published statements, then prove them; a disproof may import them once they are Proved (0.14.5). |
| "Source too large for import parser" | An imported published bundle is over 1 MiB. No remedy on our side: ask the admins. |
| "ERROR Failed to parse REPL output." (empty output), repeated | The piece ran out of memory (q678: one `decide +kernel` at 10.9 GB local RSS). Split the decided predicate; `split-piece` cannot split an atomic `decide`. |
| `dependency_oom` ("Lean exited with code 137") | Heavy computations in bundles a piece imports together; see `references/openai-ports.md`. |

To bisect a locationless `WA`, change one thing at a time against a target where a `WA` costs
nothing (an already-Proved theorem, or a private trivial probe statement); never guess at syntax.

## The dependency graph

**An edge exists only when a solution carries `import Theorems.Thm_<name>`.** A solution that
re-proves a published sibling inline creates no edge (a missing edge), and one that imports a
theorem only dead code used asserts a dependency that does not exist (a false edge). A false edge
is worse: a missing edge understates the structure, a false one misstates it, and the graph is
what a reader trusts. Measured across our missions, of 163 copies of published theorems sitting in
submitted solutions only 37 were reachable from `solution` (Chou: 0 of 57). So classify before
rewiring: reachable copies get the import, unreachable ones are deleted (`prune_solution.py`,
then `rewire.py`; see Expansion 11).

**Find an inlined copy by its statement, never by its name.** Developments rename what they copy
(`isSDP_marks` for `isStandardDyadicPartition_marks`), and a name-keyed scan hid 12 of 25 copies on
CFP §2. `rewire.py` asks Lean, which is why it finds renamed copies; it still cannot see a part or
a consequence of a published statement (Expansion 11). When a copy is excised, rewrite its call
sites to the **fully qualified** published name: a bare name can bind to something else in scope,
and if that happens to typecheck it silently changes what the proof proves. Where the local
statement genuinely differs, the variant trap's remedy applies: publish the general form as its own
node, keep the milestone on the source's statement, derive one from the other, relink with a
`reason`. Establish that a variant *is* one before paying for it; twice the difference was in the
comparison tool, not the mathematics.

**Every accepted submission adds its own sketch node**, edges running
`child -> sketch-<submission_id> -> parent`. Resubmitting a cleaner proof therefore *adds* a
decomposition beside the old one, and the old edges stay visible until that submission is
deprecated. Decide deprecation (ours to decide) *before* resubmitting a rewired proof, then
`scripts/deprecate.py --keep NEW_SID OLD_SID… [--go]`. Deprecating a superseded reduction is safe
when the new one is a superset, and the way to know is the frontier: record
`GET /theorems/:id/open-leaves` before submitting and compare after deprecating. A reduction is the
mission's decomposition, and getting it wrong moves the frontier other people work from.

**API notes.** The graph is `GET /theorems/:id/graph` and `GET /theorems/:id/decompositions`
(`missions.md`, `prove.md`); read the docs for a route name rather than probing for one. Look a
known theorem up with `GET /theorems?theorem_name=<Namespace>.<name>`, never `q=`, which is noisy
and under load has returned nothing for theorems that exist; retry any lookup whose failure would
silently drop work. `GET /submissions` ignores `theorem_id` and `offset`, returns your whole history
whatever `limit` says (so a pagination loop never ends), carries no code, and never reports
`deprecated_at`: confirm deprecation per row with `GET /submissions/:id`. Its `status` is
`ACCEPTED` in capitals.

## Auditing

Four axes, and no one sees another's defects: **against the source**, **against a reader**,
**against the platform's rules** (read `mission_captain.md`, `contribute.md`,
`mission_description.md` as a checklist, field by field: one proposal that survived a dozen
audits had every `source` missing its URL and page, a proof sketch in the goal, no Lean
representation stated), and **against your own fixes**. Separate passes, separate briefs.

**Audit before publish.** Human review is the scarce budget; never trade an agent pass for
uncertainty handed to the human, and never reason "this field is patchable, so publish now and
audit later". Blindness is not the safeguard, the adversarial pass is: descriptions composed from
blind read-backs still carried a 12% error rate, because the composition step introduces its own
errors (a shift by $x$ written into a set-builder; a quantifier inverted). The recipe that worked:
definition bodies as mandatory input, a ban on unverifiable counterfactuals ("this hypothesis is
essential", every one false), a structural lint that every field of a structure-valued hypothesis
is accounted for, a second error-only pass, then publish.

**Plant errors to test the audit** (dbenbenn, 2026-12-30, same source). A clean verdict means little until
the audit has been seen to catch something. For each mission, hand the auditors a few copies of its own
definitions and statements with one deliberate defect each, mixed with the real ones and not announced:
a dropped or swapped clause, `∀` for `∃`, a missing measurability or monotonicity hypothesis, `≤` for
`<`, `ContDiff ℝ ⊤` (analytic) for `ContDiff ℝ ∞` (smooth), an infimum over a condition that can fail (a
real `⨅` over an empty type is 0), an unmeetable field. Keep the planted copies outside the mission's
own files, with a list of what was planted, and never upload one. Every planted defect must be caught by an
audit, or by a compiled example or near-miss. One that is missed means the check is fixed and the
real items are audited again, not that the plant is discounted. Missing measurability and
monotonicity, analytic for smooth, the guarded infimum and the unmeetable field were all found in
published prove2.me items.

**Accretion.** Each correctness round finds an imprecision, the cheapest repair is a qualifying
sentence, and after five rounds the passage is true and unreadable; the tell is corrective voice
warning the reader off mistakes the author made. If a round grew the document, the round failed.
Respond to a finding by choosing among delete, correct, relocate, accept, decline, restructure;
"accept" is the one you will never reach for and is often right, since precision has a home
downstream. Grep the whole proposal before restoring a "lost" fact; when a gap is exposed, ask
whether the passage needs the claim at all.

**Date-dependent claims** need a current check, not a source check: "still open", "not in
Mathlib", "the first". **Readability** is its own pass: dangling referents, symbols used before
introduced, one object under three names; its fixes introduced two fresh false claims, so they
get a correctness pass of their own. **Quote the subject the source predicates it of**; three fix
rounds each hung an exact quotation on the wrong noun. **Grep the mission's vocabulary** before
ruling on a term; the project's usage is the authority. **Once a passage has three rounds of
patches, rewrite it whole.**

**Auditing a fix is a separate job.** Propose, do not apply; verify the after-text in full field
context, never a hunk; re-audit every amendment (five of seven rewrites were still defective);
gate mechanically by hashing audited text; a patch is done when a fresh auditor accepts it
unchanged. A compiled probe settles the mathematics, not the sentence about it; state every claim
under the hypothesis your own document defines; an over-correction drops the other half.

## Reading and bookkeeping habits from formalizing papers

Reread the paper continuously: before each numbered result, when a proof fights back (you are
usually proving the wrong statement), before acting on any audit finding. Follow the paper's
proof and depart only when necessary, recording each departure: a formalization whose proofs
mirror the paper's certifies the paper; one that reaches the same statements by other routes
certifies only the statements. Give every numbered result a named theorem; when the paper gives
two descriptions of one object, prove their agreement, which is where a mis-transcribed
definition surfaces. Keep a status table with a row per numbered result, updated in the same
commit as the proof; `sorry` is a loan that must be zero at every commit called finished;
`#print axioms` on everything cited, generated as a batch; `#guard` numeric spot checks on
definitions before proving anything; build clean before reporting and say what was run. Findings
are hypotheses: verify each against the source before fixing it.

## Porting an openai/math result

Ports of openai/math proofs have their own reference, `references/openai-ports.md`: the
single-file route, carving with `scripts/carve_pipeline.py`, the compatibility shims and the
Mathlib drift between OpenAI's Mathlib and ours. Read it before any port. Four rules hold even for
a one-off: search prove2.me for the goal and each named result before publishing anything;
submit a port as it is before optimizing it; never copy a skill script into a job directory
or write a job-dir driver, since every private copy has drifted from the shared fixes; and a named
theorem a proof establishes inside itself (Brown's F∞ criterion, Brunn–Minkowski) is published as
its own statement, proved, and imported, unless Lean blocks a reusable statement, already-accepted
proofs included (dbenbenn, 2026-10-18).

**A mission built on OpenAI's comparator challenges** (one mission per preprint, as the oai-math
collection does: the goal is the challenge's theorem, its sibling theorems are milestones) keeps the
statements verbatim, so that OpenAI's proof ports onto them. The fidelity work still runs (blind
read-back, source audit against the paper's page), but a divergence the audit finds is decided
*documented* by default, in the statement's natural-language note, under this standing rule rather
than fixed (dbenbenn, 2026-11-30). Only a statement that is false, vacuous, or misses the paper's
headline claim goes to the human. A preprint whose challenge formalizes only supporting lemmas, not
the paper's main result, is not a mission of this kind: publish those lemmas standalone, and a
lemma belonging to another captain's paper goes standalone with a request in that mission's
discussion to add it as a milestone.

## Contributing outside a mission

Open items on other users' missions are fair targets: prove or disprove them as readily as our own,
crediting any outside source (dbenbenn, 2026-10-07; `mission_solver.md`). Almost every existing
mission milestone is proved; the productive seams are milestones whose
linked theorem is `Disproved` through an encoding accident (`ConvexCone` need not contain `0`,
`AffineSubspace` may be empty), repaired by publishing the corrected statement and asking the
captain in the mission discussion to relink, which takes about a week; and infrastructure that is
published but entangled in a heavy bundle. A scan of every proved mission's solutions found 5,794
helper lemmas inside solution files, almost no cross-mission duplication, and one real gap
(Farey), so the pattern to look for is entangled infrastructure, not missing infrastructure.

## Scripts index

Generated from each script's docstring by `scripts/gen_index.py`; never edit by hand. Every runnable
script prints its usage when run with no arguments.

<!-- scripts-index:begin -->
| Script | What it does |
|---|---|
| `assemble_blueprint.py` | Assemble one Lean file from a Blueprint (definitions + `sorry` lemmas) and Part files proving them. |
| `build_solution.py` | Build the solution file for one published theorem from a Lean development, ready to submit. |
| `build_solutions.py` | Build a mission's solutions from its development's check files: one file per statement. |
| `carve.py` | Split a large ported Lean development into published Definitions bundles, intermediate statements and one carved proof piece per statement. |
| `carve_measure.py` | Compile every generated bundle, statement stub and piece of a carve (carve.py gen), one Lean at a time, -j1, in publish order (p2mlib.carve.publish_order), and record CPU seconds and errors. |
| `carve_pipeline.py` | The one driver for the module-route carve of a ported openai/math result; runs from a skill snapshot. |
| `carve_prep.py` | The small steps around carving a ported openai/math result (oai_port_modules.py, oai_build_modules.py, then carve.py graph/plan/gen, carve_measure.py, carve.py split). |
| `carve_resume.py` | Resume the carves a reboot or power cut interrupted: run at boot by the user unit carve-resume.service. |
| `caveat_audit.py` | Audit the prose that explains a source-audit gap: does the natural-language statement's note account for each gap accurately, and does it claim anything the Lean or a citation does not back? |
| `check_complete.py` | Is a mission's development complete? |
| `check_description.py` | Run the prove2me skill's description checklist mechanically. |
| `check_flag.py` | Check the text of a flag or a mission comment before it is posted. |
| `check_pronouns.py` | Find gendered pronouns used for an author, in local mission prose or in live platform prose. |
| `check_server_shape.py` | Compile every statement of a mission in server shape: its preamble + formal_statement, alone. |
| `decisions.py` | The gap review: every source-audit finding on the goal and the milestones, decided by the human. *(library; used by `draft.py`, `source_audit.py`)* |
| `deprecate.py` | Deprecate superseded submissions, naming the one that keeps the theorem proved. |
| `deprecate_run.py` | Deprecate everything one carve run published: its live bundles and statements (PATCH /theorems/:id, `deprecated` + `reason`; reversible with `deprecated: false`). |
| `draft.py` | Upload a mission proposal Draft from a repo, and verify the live Draft against it. |
| `edge_audit.py` | Audit graph edges against the proofs that produce them: one auditor, judged by Lean. |
| `fetch_theorems.py` | Write a mission's published statements into the workspace, so solutions can import them. |
| `gen_index.py` | Regenerate the scripts index in SKILL.md from the scripts' own docstrings. |
| `link_mentions.py` | Link the published theorems that a live mission's texts name by their full Lean names. |
| `live_milestones.py` | Add milestones to a live mission, or edit one, from .md files; a dry run unless --go. |
| `merge.py` | Concatenate a mission's shared modules into one self-contained prove2.me solution file. |
| `mkpatches.py` | Port patches from hand-repaired modules: diff the repaired module-route port against the pristine one and write the patches.json entries that reproduce the repairs. |
| `narrow_imports.py` | Narrow each statement's `import Mathlib` to the Mathlib modules the statement uses, before it publishes. |
| `oai_batch.py` | Port and check many published OAI goals locally, one single-file port each (never submits). |
| `oai_build_modules.py` | Compile ported modules (oai_port_modules.py) one at a time, -j1, in import order, into the workspace build tree, printing one `lake build`-format line per module with its CPU seconds (what carve.parse_build_log reads); then write the elaboration log the carve cost model wants. |
| `oai_fetch.py` | Fetch an openai/math module's OAI.* import closure at a commit, into DEST/lean/... (files already there are reused). |
| `oai_port.py` | Port an openai/math result for a published OAI goal into one solution file, then check it the way the verifier does (locally; never submits). |
| `oai_port_modules.py` | Port openai/math modules into the workspace as Lean modules, for carving (the module route; the single-file route is oai_port.py). |
| `oai_submit.py` | Submit single-file ports as they are, in order, each once its explanation exists. |
| `p2m.py` | The prove2.me API client -- now p2mlib.api; this module re-exports it for the scripts. |
| `patch_explanations.py` | PATCH proof explanations from files named by submission id, checking each one first. |
| `patch_notes.py` | PATCH the natural-language statements of published items from reviewed Markdown files. |
| `prune_solution.py` | Delete the declarations an assembled solution never uses, before submitting it. |
| `publish_standalone.py` | Publish a folder's standalone statements (POST /submit-problem), wait for the jobs, record ids in published_ids.json, and verify every published field against the folder. |
| `publish_status.py` | Where has a Submit got to? |
| `push_records.py` | Commit and push records from the shared p2m-standalone checkout onto origin/main without touching anyone else's state. |
| `renew_key.py` | Renew the prove2.me API key before it expires (p2mlib.api.renew_key); run daily by a user timer. |
| `resolve_imports.py` | Make a merged solution file self-contained: import what is published, inline what is not. |
| `rewire.py` | Make a solution import the published theorems it re-derives, so each is a graph edge. |
| `skill_snapshot.py` | Materialise the skill at a commit as a read-only snapshot and print its path. |
| `source_audit.py` | Source-side audit: what does the source sentence claim, and does the formalization say it? |
| `split_run.py` | Publish a carved split in waves (p2mlib.splitrun). |
| `stage_auditor.py` | Stage a sealed working directory for one blind auditor, and tear it down after. |
| `stubs.py` | Install a mission's draft statements in the workspace as the modules the platform will publish. |
| `submit_all.py` | Build and submit each of a mission's statements as it is published, once each, until all are done. |
| `submit_solution.py` | Submit a solution, check the graph shows exactly its imports, then retire what it replaces. |
| `submit_verify.py` | Submit a solution file to POST /verify (multipart) and poll for the verdict. |
| `sync_workspace.py` | Session start: sync the platform's rulebook and workspace to upstream head, then check that the live platform still behaves as our scripts assume. |
| `try_module.py` | Compile one ported module as is and with the transparency option, and list the errors of each. |
| `verifier_limits.py` | The carver's limits as learned from verifier outcomes (p2mlib/verifierlimits.py). |
| `wait_published.py` | Wait until named statements or definitions are published, or until a proposal's queue drains. |
| `watch_targets.py` | Watch published theorems you are about to prove, or are proving, and report status changes. |
| `workspace_audit.py` | Which untracked files in the prove2me workspace exist nowhere we keep work. |
| `wrap_carve_lines.py` | Wrap the over-long lines of a carve's unpublished items, check them with carve_measure, and say what to resend. |
<!-- scripts-index:end -->
