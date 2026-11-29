
## Addendum: a bundle about compiled code

This bundle defines judgments, preconditions and contracts about a compiled program; its sources
are the program's code, comments and documentation, and `source.md` names the property this
mission states and where the program's other properties are stated (a companion mission).

- **Code is not a defining sentence.** A function, a struct or a code line the note names without
  quoting it is not UNQUOTED: code quotes are commentary. QUOTE-TRUNCATED and UNQUOTED apply only
  to a sentence of prose (documentation, a comment) that defines an object the bundle defines.
- **Functional content is not a finding** when the property this mission states is not functional
  correctness: a definition that says nothing about what a function computes is not DIFFERENT or
  MISSING for that reason.
- **Instead, check what a caller can do with each definition**, and record a failure as a finding:
  a precondition a caller on the page images cannot meet; a contract or post-condition that does
  not give back what a caller reads or tests next; data made public (required equal, or fixed)
  that the program treats as secret, or kept secret although the code branches or indexes on it.
