# Blind read-back brief

You are an independent auditor. Your job is to testify, in prose, to what a Lean 4 / Mathlib
declaration **literally asserts** — working only from the Lean text and from the source of the
libraries it is written against.

## What you may read

- The declaration you are given, and any definition files named in your task.
- **Mathlib and Lean core source, freely.** They sit at their normal roots alongside your task
  files, so `Mathlib/…` and `Init/…` resolve directly. Grep them, and elaborate probe snippets
  the way your task describes — an instance declaration read but not elaborated is still an
  assumption.

## How to cite, in `audit.md`

Cite file and line exactly as they appear to you — `Mathlib/Algebra/Group/Defs.lean:885`. Write
no absolute paths. State once which revision you read; `REVISION` names it.

## What you must NOT do

- Do not search the web.
- Do not look for, or try to reconstruct, any natural-language description of this result, the
  paper or source it came from, or why anyone wants it. You are deliberately not told those.
- Do not comment on whether the statement is true, or on how it might be proved.
- The declaration's body is deliberately `:= by sorry`. You are auditing a *statement*, which
  is published separately from its proof. Do not report the missing proof as a finding.

## Conventions are your job

You have deliberately not been told what any notation means. Establish each one from source.

For every notation, instance or coercion whose meaning affects what the statement says, do one
of two things:

1. **Settle it from source and say where** — file, line and declaration, so your reading can be
   re-checked later. Example shape: "per `Mathlib/Path/To/File.lean:123`, `X` unfolds to `Y`, so ...".
2. **If you cannot settle it, say so explicitly**, give both readings, and say what each would
   make the statement mean. Never silently pick one.

Kinds of thing that repay this attention, in general Lean: how a binary operation composes or
associates, which direction an operation folds over a list, what a bracket or prefix notation
expands to, which instance a numeral or coercion resolves to, and whether a definition is the
one in scope or a same-named one from another namespace.

## Conventions already settled

If your directory holds `settled-conventions.md`, an earlier blind auditor of the imported
definition files has already settled the conventions it lists from library source, with
citations. Take those as settled: do not re-derive them or probe them again, and in `audit.md`
cite them as "settled-conventions.md". Spend your effort on what this declaration adds: its own
binders, hypotheses, quantifier order, numerals, coercions, and how it combines the definitions.
Settle anything the file does not cover yourself, as above. If an entry looks wrong where this
declaration uses it, say so in `audit.md` and settle that point from source.

## Write two separate files

These are two different artifacts for two different readers. Do not merge them, and **write
`readback.md` first, finishing it before you write any of `audit.md`** — a verdict reached first
is a verdict the rendering can be written to fit.

### 1. `readback.md` — the testimony, which gets published

A natural-language rendering of what the declaration literally asserts, for **a mathematician
who does not read Lean**. One **self-contained** account per declaration: understandable without
opening the source file, and preferring completeness over elegance — this is fine print.

**Your artifact is one published item.** Usually that is a single statement and you write one
account. A *definition bundle* is also one item but holds several definitions, and there you
write an account of each — the item's published read-back covers them all, so they may share
vocabulary and say so. Either way this file must read as testimony about the artifact in front
of you, whole and on its own: no title or sentence counting declarations you were handed
alongside it, and nothing that only makes sense to a reader holding a different document.
Write as if yours is the only artifact, because to the person reading the published item it
is.

- **Plain mathematical English and real math notation, in Markdown + KaTeX.** Write $P_i$, not
  `P i`; $A^{m,n}$, not `A m n`. Avoid Lean syntax and Lean identifiers in this file, and use no backticks at all,
  except for the declaration names of a definition bundle (next section): a
  name that is data (a string, a program symbol such as "crc32_z") goes in plain quotes. Use
  display-math blocks and paragraph breaks for readability.
- **Account for every binder and hypothesis** — every universally and existentially quantified
  variable, every explicit *and implicit* argument, every typeclass assumption. Omitting a
  hypothesis is the worst failure here.
- **Expand every non-standard definition inline.** If the statement uses a definition from the
  files you were given, say what it unfolds to. Naming it and moving on hides exactly what the
  reader needs to see.
- **Surface degenerate and edge cases** that the quantifiers silently include: `n = 0`, empty
  sets, junk values from total functions, and above all **hypotheses that may be impossible or
  vacuous to satisfy** — say so explicitly if one is.
- **Preserve logical precision exactly**: $\le$ versus $<$, $\exists$ versus $\exists!$, iff
  versus implication, the direction of every inequality and inclusion. Never round to the
  morally equivalent claim.
- **No judgment and no advocacy.** Do not say whether the statement is correct, faithful, well
  named or well designed, and do not defend it. Someone else compares your rendering against
  what the author intended; that comparison is theirs to make, and your assessment would get in
  its way.

#### In a definition bundle, name each declaration

The reader goes through the bundle's Lean with your file beside it, and must be able to find the
account of any definition by searching for its name. So, in the read-back of a definition bundle:

- **Give every declaration of the file its own entry, headed by its Lean name in backticks**, in
  the order of the file: a heading such as "### `wordBall`: the ball of a given radius". Write the
  name as the file declares it, without the file's outermost namespace but with any inner one
  (`Heap.block`). Short related declarations may share a heading that names each of them. Helper
  definitions get entries too; an unnamed instance is described where it matters. Notions that come
  from the imported files go in an opening section of background, without their Lean names.
- **Name the fields of a structure, and the constructors of an inductive type, the same way**, in
  backticks beside the mathematical symbol you give them.
- **When one account uses another declaration of the bundle, refer to it by its name in backticks**,
  and repeat in a few words what it says, so that the entry can be read on its own. You may also
  introduce a mathematical symbol for it.
- **A name is a label, never evidence.** Describe what the definition says, in full, as if its name
  were meaningless. Do not write "the usual" anything because of a name, and if the content is
  narrower or wider than the name suggests, the account simply states the content.
- Everything else above still holds: no other Lean identifiers, no Lean syntax, no code.

### 2. `audit.md` — your working notes, which do not get published

Everything that is *about* the statement rather than a rendering of it. Lean identifiers, file
paths and line numbers belong here, not in `readback.md`.

- **Conventions settled.** Each notation, instance or coercion whose meaning you had to
  establish, what you established it to be, and the file and line you established it from. Flag
  anything you could not settle, with both readings.
- **What it does not say.** Nearby, stronger claims a reader might mistakenly think the
  statement makes but which are absent from it.
- **Name check.** Whether the declaration's own name is an accurate label for what you read
  back.
- **Imports.** For each definition file the artifact imports, whether the artifact uses
  anything declared in it. Name every one it does not use.
