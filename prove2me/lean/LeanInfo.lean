import Lean

/-!
# LeanInfo: what a Lean file contains, as Lean itself sees it

usage (from the prove2me workspace):
  lake env lean --run LeanInfo.lean FILE.lean               -- elaborate, then report
  lake env lean --run LeanInfo.lean FILE.lean --parse-only  -- parse only (a file that does not
                                                             -- elaborate, or quick structure)
  lake env lean --run LeanInfo.lean FILE.lean --idents --module M --no-decls
                                                             -- the carver's reading: identifiers by
                                                             -- role, what Lean resolved them to, the
                                                             -- instances and notations each command
                                                             -- used (see "--idents when elaborating")
  lake env lean --run LeanInfo.lean FILE.lean --idents --module M --no-decls -DautoImplicit=false \
      --olean OUT.olean --ilean OUT.ilean                  -- also the build: write the module's
                                                             -- .olean/.ilean as `lean -o`/`-i` would
                                                             -- (see "Building with LeanInfo")
  lake env lean --run LeanInfo.lean FILE.lean --candidates M1,M2,...
                                                             -- also import these modules and
                                                             -- report copies of their theorems

Prints one JSON object:
* `commands`: every command in order, with `kind` (the syntax kind), `start`/`end` positions
  (`line`, `col`, `byte`), the `namespace` and `opens` in force before it, for an `open … in` its
  `inner_kind`, the `attrs` written on it, and the `name`s it declares (from syntax: available in
  both modes).
* `decls` (elaborate mode): every declaration of this file that a user wrote (auxiliary constants
  are folded away), with its full `name`, `private`, `kind`, `range` and `selection` (positions as
  above; `range` includes the doc comment and modifiers), `type` (pretty-printed), `type_hash` (the
  type's `Expr.hash`: equal for statements differing only in binder names or binder brackets;
  NOT equal when one hides its statement behind a local definition -- that needs a defeq check), and
  `uses_local` (declarations of this file it depends on, through auxiliaries) and `uses_imported`
  (constants from our own modules -- not Mathlib or core -- with their `module`); `rests_on` (the
  `Theorems.*` statements it reaches, stopping there) and `uses_sorry` (whether `sorryAx` is reachable
  without passing through one), for the completeness check. A dependency is a
  constant in the declaration's value OR one its command names in source (every constant the
  elaborator resolved there, from the info trees): `simp only [h]` with an `rfl` lemma `h` rewrites
  by `dsimp` and leaves no trace in the term, yet deleting `h` breaks the proof. A name tried in a
  failed `first` alternative counts too, so the lists can over-approximate; never under.
* `messages`: every message, with `severity`, `start`, `end` and `text`.
* Every Meta/Core call after elaboration starts its own heartbeat count: Lean's counter is
  process-wide, and with the default start of 0 a large file had used the whole budget before
  its last declarations, so every comparison failed silently (a Lodha-Moore prover's report).
  A comparison that still fails is reported (`statement_compared: false`), never read as a mismatch.
* with `--candidates`: each theorem of the file has `same_statement_as`, the candidate modules'
  theorems that state the same thing. Two statements are the same when they are equal after
  renaming universe parameters by position, unfolding this file's Prop-valued definitions (a
  local predicate such as `CommonCaret` standing for a published clause), and replacing every
  proof inside them by one constant (`get ⟨i, by omega⟩` elaborates to different proof terms in
  different files); `Expr` equality already ignores binder names and binder brackets. Deliberately
  NOT up to definitional unfolding in general: `isDefEq` would equate `2 + 2 = 4` with `4 = 2 + 2`
  and invent a dependency. The candidate modules are imported beside the file's own, so a file
  declaring a candidate's full name fails to elaborate: leave such a module out.

In parse-only mode the commands that change how later text parses (`namespace`, `section`, `end`,
`open`, `set_option`, `universe`, notation, `syntax`, `macro`) are still elaborated, so scoped
and in-file notation parse; declarations are not, and `decls` is empty.

## Building with LeanInfo

`--olean`/`--ilean` (with the build's `-Dname=value` options) write the module's outputs from the
same elaboration, so one pass both builds a ported module and gives the carver its reading
(oai_build_modules.py through p2mlib.leaninfo.build_module, 2026-10-27; before, each module was
elaborated twice: `lean -o` in the build, LeanInfo in `carve.py graph`). Nothing is written when
an error was reported. Checked against `lean -o` on CylinderCovering modules: the `.ilean` is
byte-identical; the `.olean` has the same imports and constants (names, types, values) and
differs only in the `extraModUses` entries `shake` reads (which import is used, keyed by the
`isExporting` flag of the moment: `lean` elaborates proofs asynchronously, outside the exporting
context, this tool synchronously). Linter messages are recorded into the `.olean` as `lean` does
(Linter.recordLints). `build_ms` in the JSON is the time spent importing, elaborating and
writing the outputs -- the module's compile time, without this tool's own reporting -- which the
build logs for the carve cost model.

The prove2me scripts ask this instead of matching Lean with regular expressions
(scripts/README.md, "What LeanInfo reports").
-/

open Lean Elab Frontend

namespace LeanInfo

/-- `""` for the root namespace (Lean prints it `[anonymous]`). -/
def nsStr (n : Name) : String := if n.isAnonymous then "" else toString n

def posJ (fm : FileMap) (p : String.Pos.Raw) : Json :=
  let q := fm.toPosition p
  Json.mkObj [("line", q.line), ("col", q.column), ("byte", p.byteIdx)]

def positionJ (fm : FileMap) (q : Position) : Json :=
  Json.mkObj [("line", q.line), ("col", q.column), ("byte", (fm.ofPosition q).byteIdx)]

def openJ : OpenDecl → Json
  | .simple ns ex => Json.mkObj [("namespace", toJson (nsStr ns)), ("except", toJson (ex.map toString))]
  | .explicit id d => Json.mkObj [("id", toJson (toString id)), ("decl", toJson (toString d))]

/-- Every constant the elaborator resolved in these info trees (identifiers, `simp` lemma lists,
`unfold` targets, the heads of elaborated applications). -/
def referencedConsts (trees : Array InfoTree) : NameSet :=
  trees.foldl (init := ∅) fun acc t => t.foldInfo (init := acc) fun _ i acc =>
    match i with
    | .ofTermInfo ti => match ti.expr.getAppFn with
      | .const n _ => acc.insert n
      | _ => acc
    | _ => acc

/-- A statement as compared for copies (see the module doc): universes renamed by position, this
file's predicates unfolded, proofs erased. -/
def normStatement (isLocalPred : Name → Bool) (ci : ConstantInfo) : MetaM Expr := do
  let us := (List.range ci.levelParams.length).map fun i => mkLevelParam (.mkSimple s!"u{i}")
  let ty ← Meta.deltaExpand (ci.type.instantiateLevelParams ci.levelParams us) isLocalPred
  Meta.transform ty (pre := fun e => do
    if e.isSort || e.isConst || e.isLit then return .continue
    try
      if ← Meta.isProof e then return .done (mkConst `LeanInfo.proof) else return .continue
    catch _ => return .continue)

/-- Names declared by a command, from its syntax: every `declId` (and the `in`-wrapped command's). -/
partial def declaredNames (ns : Name) (stx : Syntax) : Array String := Id.run do
  let mut out := #[]
  if stx.getKind == ``Lean.Parser.Command.declId then
    let id := stx[0].getId
    let full := if id.getRoot == `_root_ then id.replacePrefix `_root_ Name.anonymous else ns ++ id
    return #[toString full]
  for a in stx.getArgs do
    out := out ++ declaredNames ns a
  return out

/-- The source range of every `declId` of a command, in the order of `declaredNames`. -/
partial def declIdRanges (stx : Syntax) : Array Lean.Syntax.Range := Id.run do
  if stx.getKind == ``Lean.Parser.Command.declId then
    return match stx[0].getRange? with | some r => #[r] | none => #[]
  let mut out := #[]
  for a in stx.getArgs do
    out := out ++ declIdRanges a
  return out

/-- Attribute names written on a command (`@[simp, instance]`), from its syntax. -/
partial def attrNames (stx : Syntax) : Array String := Id.run do
  let mut out := #[]
  if stx.getKind == ``Lean.Parser.Term.attrInstance then
    let txt := (stx.reprint.getD "").trimAscii.toString
    return #[txt]
  for a in stx.getArgs do
    out := out ++ attrNames a
  return out

/-- For a declaration command (possibly wrapped in `open … in` / `set_option … in`, nested): the
kind of the declaration itself -- `theorem`, `definition`, `instance`, `structure`, `inductive`, …
Mathlib's `lemma` is a command of its own (Mathlib/Tactic/Lemma.lean) that elaborates as a
`theorem`, and is reported as one: without this every `lemma` looked like a non-declaration and the
pruner could never delete one (71 of them in a Moore solution, 2026-10-02). -/
partial def declKind (stx : Syntax) : Option Name :=
  if stx.getKind == ``Lean.Parser.Command.in then declKind stx[2]
  else if stx.getKind == ``Lean.Parser.Command.declaration then some stx[1].getKind
  else if stx.getKind == `lemma then some ``Lean.Parser.Command.theorem
  else none

/-- Where a declaration's value starts: its `:=`, its equations' first `|`, or its `where`. -/
partial def valueStart? (stx : Syntax) : Option String.Pos.Raw :=
  if stx.getKind == ``Lean.Parser.Command.declValSimple || stx.getKind == ``Lean.Parser.Command.declValEqns ||
     stx.getKind == ``Lean.Parser.Command.whereStructInst then stx.getPos?
  else stx.getArgs.findSome? valueStart?

def innerKind (stx : Syntax) : Option Name :=
  if stx.getKind == ``Lean.Parser.Command.in then some stx[2].getKind else none

/-! ### `--idents`: the identifiers of a command, by role (for the carver, scripts/carve.py)

Every `ident` in a command's syntax with its byte range and a role: `decl` (the name a `declId`
declares), `open` (a namespace an `open` names), `binder` (a name a bracketed binder binds),
`univ` (a universe name in `foo.{u}` or `universe u`), `dot` (`.foo`), `named` (`(x := e)`),
`hiding` (names an `open … hiding/renaming/( )` lists), `scope` (the name of a `namespace`,
`section` or `end`), `attr` (an attribute: inside `@[…]` or `attribute […]`), `option` (a `set_option` name), or `ref`
(everything else: what the command refers to). With
them: `heads`, each `open … in` / `omit … in` / `include … in` / `set_option … in` wrapper of the
command (its kind and the byte range up to the wrapped command); `binders`, for a `variable`
command, each bracketed binder group's range and the names it binds; `doc` and `private`, the
ranges of a declaration's doc comment and `private` keyword. -/

partial def identRoles (stx : Syntax) (role : String) (acc : Array (String × String × Nat × Nat)) :
    Array (String × String × Nat × Nat) :=
  match stx with
  | .ident .. => match stx.getRange? with
    | some r => acc.push (toString stx.getId, role, r.start.byteIdx, r.stop.byteIdx)
    | none => acc
  | .node _ k args =>
    let all (role : String) (acc : Array _) (xs : Array Syntax) := xs.foldl (fun a x => identRoles x role a) acc
    if k == ``Lean.Parser.Command.namespace || k == ``Lean.Parser.Command.end ||
        k == ``Lean.Parser.Command.section then all "scope" acc args
    else if k == ``Lean.Parser.Command.universe then all "univ" acc args
    else if k == ``Lean.Parser.Term.attributes || k == ``Lean.Parser.Term.attrInstance then all "attr" acc args
    else if k.toString.endsWith "set_option" && args.size > 1 then
      all role (identRoles args[1]! "option" acc) (#[args[0]!] ++ args.extract 2 args.size)
    else if k == ``Lean.Parser.Command.declId then
      all "univ" (identRoles args[0]! "decl" acc) (args.extract 1 args.size)
    else if k == ``Lean.Parser.Command.openSimple then all "open" acc args
    else if k == ``Lean.Parser.Command.openScoped then all "open" acc args
    else if k == ``Lean.Parser.Command.openOnly || k == ``Lean.Parser.Command.openHiding ||
        k == ``Lean.Parser.Command.openRenaming then
      all "hiding" (identRoles args[0]! "open" acc) (args.extract 1 args.size)
    else if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder ||
        k == ``Lean.Parser.Term.strictImplicitBinder || k == ``Lean.Parser.Term.instBinder then
      -- args[1]: the bound names (`many1 binderIdent`, or the optional `inst :`)
      all role (all "binder" acc #[args[0]!, args[1]!]) (args.extract 2 args.size)
    else if k == ``Lean.Parser.Term.dotIdent then all "dot" acc args
    else if k == ``Lean.Parser.Term.namedArgument then
      all role (identRoles args[1]! "named" acc) (args.extract 2 args.size)
    else all role acc args
  | _ => acc

/-- The `… in` wrappers of a command, outermost first: (kind of the head, start, start of what it wraps). -/
partial def inHeads (stx : Syntax) : Array (String × Nat × Nat) :=
  if stx.getKind == ``Lean.Parser.Command.in then
    match stx[0].getPos?, stx[2].getPos? with
    | some a, some b => #[(toString stx[0].getKind, a.byteIdx, b.byteIdx)] ++ inHeads stx[2]
    | _, _ => inHeads stx[2]
  else #[]

partial def unwrapIn (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Command.in then unwrapIn stx[2] else stx

partial def findKind (k : Name) (stx : Syntax) : Option Syntax :=
  if stx.getKind == k then some stx else stx.getArgs.findSome? (findKind k)

def rangeJ (stx : Syntax) : Json := match stx.getRange? with
  | some r => Json.mkObj [("start", toJson r.start.byteIdx), ("end", toJson r.stop.byteIdx)]
  | none => Json.null

def identsJ (stx : Syntax) : List (String × Json) := Id.run do
  let ids := identRoles stx "ref" #[]
  let mut out : List (String × Json) := [("idents", Json.arr <| ids.map fun (n, r, a, b) =>
    Json.mkObj [("name", toJson n), ("role", toJson r), ("start", toJson a), ("end", toJson b)])]
  out := out ++ [("heads", Json.arr <| (inHeads stx).map fun (k, a, b) =>
    Json.mkObj [("kind", toJson k), ("start", toJson a), ("end", toJson b)])]
  let core := unwrapIn stx
  if core.getKind == ``Lean.Parser.Command.variable then
    out := out ++ [("binders", Json.arr <| core[1].getArgs.map fun g =>
      let names := (identRoles g "ref" #[]).filterMap fun (n, r, _, _) => if r == "binder" then some n else none
      (rangeJ g).mergeObj (Json.mkObj [("names", toJson names)]))]
  if core[0].getKind == ``Lean.Parser.Command.declModifiers then
    if let some d := findKind ``Lean.Parser.Command.docComment core[0] then out := out ++ [("doc", rangeJ d)]
    if let some p := findKind ``Lean.Parser.Command.private core[0] then out := out ++ [("private", rangeJ p)]
  return out

def commandJ (fm : FileMap) (stx : Syntax) (scope : Name × List OpenDecl) (ctx : Json) (idents := false) : Option Json := do
  let r ← stx.getRange?
  let (ns, opens) := scope
  some <| Json.mkObj ([
    ("context", ctx),
    ("kind", toJson (toString stx.getKind)),
    ("start", posJ fm r.start), ("end", posJ fm r.stop),
    ("namespace", toJson (nsStr ns)),
    ("opens", toJson (opens.map openJ)),
    ("attrs", toJson (attrNames stx)),
    ("names", toJson (declaredNames ns stx)),
    ("ids", Json.arr <| (declIdRanges stx).map fun r => Json.mkObj [("start", posJ fm r.start), ("end", posJ fm r.stop)])] ++
    (match innerKind stx with
    | some k => [("inner_kind", toJson (toString k))]
    | none => []) ++
    (match declKind stx with
    | some k => [("decl_kind", toJson (toString k))] ++
      (match valueStart? stx with
      | some p => [("value_start", posJ fm p)]
      | none => [])
    | none => []) ++
    (if idents then identsJ stx else []))

def ourModule (m : Name) : Bool :=
  !(m.getRoot ∈ [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
                 `ImportGraph, `LeanSearchClient, `Lake, `Cli])

/-! ### `--idents` when elaborating: what Lean resolved, for the carver

With `--idents` in elaborate mode every command also reports, from its info trees:
* `resolved`: `[start, end, name]` for every term the elaborator recorded at a source range inside
  one of the command's identifier tokens (a dot-identifier's range may start at its dot): `name` is
  the head constant of the elaborated term (`""` for a local: a bound variable, a section variable,
  a hypothesis); a structure-instance field (`{ w := 0 }`, `where w := 0`) is `[start, end,
  projection, "f"]`, and a name being declared or bound there (a declId, a constructor or
  structure field of the declaration, a binder) `[start, end, name, "b"]`. `A.coord_eq` with `A : Space` gives `[A]` local, `[coord_eq]` (its field part)
  `CD.Space.coord_eq` and the whole token the same; `simp only [h]` and `rw [h]` record `h`; an
  `open`-resolved name records the constant it resolved to; a notation's `=> foo` and an
  `attribute [simp] foo` record `foo`. Only ranges the user wrote (canonical source info) count:
  what a macro or notation expansion introduces is not the user's identifier.
* `insts`: the instances its elaborated terms use (every term of the info trees, metavariables
  instantiated) that are not global instances of the libraries: this file's and our project's
  instances, and anything a `local`/`scoped` attribute or `open scoped` made an instance. An
  instance of a `Prop` class is a theorem used silently by instance search; this is where its use
  shows.
* `inst_keys`: what instance search solved there, library instances included: for every
  application of an instance in those terms, `"Class H1 H2 …"`, the class of the instance's
  conclusion at those arguments and the head constants of its arguments (`algebraRat` at a field
  `K`: `CharZero K…`'s heads). The carver's leak check asks whether an instance a carved file
  newly shows could have answered one of these problems.
* `declares_kinds`: the syntax kinds a notation (or syntax) command adds; `kinds_used`: those of
  this file's earlier commands that the command's syntax contains (the notations it is written
  with: a local notation is a dependency only of the commands that use it).
* `declares`: `[name, class, [heads]]` for the constants its declaration names bind (class `""`
  unless an instance; heads: of the instance's conclusion, generic arguments left out).
-/

/-- An instance applied to `args`: its class and the head constants of the conclusion's
arguments (`"OfNat TimeBound"`), or none. -/
def problemKey (env : Environment) (c : Name) (args : Array Expr) : Option (Name × Array Name) := do
  let ci ← env.find? c
  let mut ty := ci.type
  for x in args do
    match ty with
    | .forallE _ _ b _ => ty := b.instantiate1 x
    | _ => break
  let body := ty.getForallBody
  let cls ← body.getAppFn.constName?
  return (cls, body.getAppArgs.filterMap (·.getAppFn.constName?))

/-- The syntax kinds among `fileKinds` (those this file's notation commands added) that occur in
`stx`: the notations a command is written with. -/
partial def kindsUsed (fileKinds : NameSet) (stx : Syntax) (acc : NameSet) : NameSet :=
  match stx with
  | .node _ k args =>
    let acc := if fileKinds.contains k then acc.insert k else acc
    args.foldl (fun a x => kindsUsed fileKinds x a) acc
  | _ => acc

/-- The ranges of a command's identifier tokens, sorted by start. -/
def tokenRanges (stx : Syntax) : Array (Nat × Nat) :=
  (((identRoles stx "ref" #[]).map fun (_, _, a, b) => (a, b)).filter (fun (a, b) => a < b)).qsort
    (fun x y => x.1 < y.1)

/-- Is [a, b) inside an identifier token (a dot-identifier's info may start at its dot)? -/
def inToken (toks : Array (Nat × Nat)) (a b : Nat) : Bool := Id.run do
  -- the last token starting at or before a + 1
  let mut lo := 0
  let mut hi := toks.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if toks[mid]!.1 ≤ a + 1 then lo := mid + 1 else hi := mid
  if lo == 0 then return false
  let (s, e) := toks[lo - 1]!
  return s ≤ a + 1 && b ≤ e && a + 1 ≥ s && b > s

structure Facts where
  resolved : Array (Nat × Nat × String) := #[]
  fieldRanges : Std.HashSet (Nat × Nat) := {}
  binderRanges : Std.HashSet (Nat × Nat) := {}
  seen : Std.HashSet (Nat × Nat × String) := {}
  consts : NameSet := {}
  sigConsts : NameSet := {}     -- of the terms elaborated before the value (the statement)
  keys : Std.HashSet String := {}
  declares : NameSet := {}      -- what its declaration names bind (an anonymous instance's name too)

/-- Every constant of `e`, each subterm visited once, structurally: the info trees of a long term-mode
chain hold a fresh copy of each step's unified implicit arguments, so a pointer set never hit and every
copy was walked in full (q499: 500 s on a 190-step chain that elaborates in 8 s). -/
unsafe def constsOf (e : Expr) (acc : Std.HashSet Expr × NameSet) : Std.HashSet Expr × NameSet :=
  if acc.1.contains e then acc else
  let acc := (acc.1.insert e, acc.2)
  match e with
  | .const n _ => (acc.1, acc.2.insert n)
  | .app f a => constsOf a (constsOf f acc)
  | .lam _ t b _ | .forallE _ t b _ => constsOf b (constsOf t acc)
  | .letE _ t v b _ => constsOf b (constsOf v (constsOf t acc))
  | .mdata _ b | .proj _ _ b => constsOf b acc
  | _ => acc

/-- The instance problems of `e` (see `inst_keys`): every application of an instance, each
subterm visited once (structurally, as in `constsOf`). -/
unsafe def instKeysOf (env : Environment) (e : Expr) (acc : Std.HashSet Expr × Std.HashSet String) :
    Std.HashSet Expr × Std.HashSet String :=
  if acc.1.contains e then acc else
  let acc := (acc.1.insert e, acc.2)
  match e with
  | .app f a =>
    let acc := match e.getAppFn with
      | .const c _ =>
        if Meta.isInstanceCore env c then
          match problemKey env c e.getAppArgs with
          | some (k, hs) => (acc.1, acc.2.insert (" ".intercalate ((#[k] ++ hs).map toString).toList))
          | none => acc
        else acc
      | _ => acc
    instKeysOf env a (instKeysOf env f acc)
  | .const c _ =>
    if Meta.isInstanceCore env c then
      match problemKey env c #[] with
      | some (k, hs) => (acc.1, acc.2.insert (" ".intercalate ((#[k] ++ hs).map toString).toList))
      | none => acc
    else acc
  | .lam _ t b _ | .forallE _ t b _ => instKeysOf env b (instKeysOf env t acc)
  | .letE _ t v b _ => instKeysOf env b (instKeysOf env v (instKeysOf env t acc))
  | .mdata _ b | .proj _ _ b => instKeysOf env b acc
  | _ => acc

/-- Walk a command's info trees: identifier readings inside its tokens, and the constants of every
term elaborated inside its range. -/
unsafe def factsOf (env : Environment) (toks : Array (Nat × Nat)) (lo hi vs : Nat) (trees : Array InfoTree) : IO Facts := do
  let st ← IO.mkRef ({} : Facts)
  let vis ← IO.mkRef (({} : Std.HashSet Expr))
  let kvis ← IO.mkRef (({} : Std.HashSet Expr))
  let svis ← IO.mkRef (({} : Std.HashSet Expr))
  let rec go (ctx? : Option ContextInfo) (t : InfoTree) : IO Unit := do
    match t with
    | .context pci t => go (pci.mergeIntoOuter? ctx?) t
    | .hole _ => pure ()
    | .node i cs =>
      if let some ci := ctx? then
        match i.stx.getRange? (canonicalOnly := true) with
        | some r =>
          let a := r.start.byteIdx
          let b := r.stop.byteIdx
          if lo ≤ a && b ≤ hi then
            match i with
            | .ofTermInfo ti =>
              let e ← if ti.expr.hasMVar then
                  (try ci.runMetaM ti.lctx (instantiateMVars ti.expr) catch _ => pure ti.expr)
                else pure ti.expr
              if inToken toks a b then
                let v? := match e.getAppFn with
                  | .const n _ => some (toString n)
                  | .fvar _ => some ""
                  | _ => none
                if let some v := v? then
                  unless (← st.get).seen.contains (a, b, v) do
                    st.modify fun f => { f with resolved := f.resolved.push (a, b, v), seen := f.seen.insert (a, b, v) }
              if ti.isBinder then
                if let .const n _ := e.getAppFn then st.modify fun f => { f with declares := f.declares.insert n }
                if inToken toks a b then st.modify fun f => { f with binderRanges := f.binderRanges.insert (a, b) }
              let (p, ns) := constsOf e ((← vis.get), (← st.get).consts)
              vis.set p
              st.modify fun f => { f with consts := ns }
              unless ti.isBinder do   -- a declaration's own name answers no problem
                let (p, ks) := instKeysOf env e ((← kvis.get), (← st.get).keys)
                kvis.set p
                st.modify fun f => { f with keys := ks }
              if a < vs then
                let (p, ns) := constsOf e ((← svis.get), (← st.get).sigConsts)
                svis.set p
                st.modify fun f => { f with sigConsts := ns }
            | .ofFieldInfo fi =>
              if inToken toks a b then
                let v := toString fi.projName
                st.modify fun f => { f with fieldRanges := f.fieldRanges.insert (a, b) }
                unless (← st.get).seen.contains (a, b, v) do
                  st.modify fun f => { f with resolved := f.resolved.push (a, b, v), seen := f.seen.insert (a, b, v) }
            | _ => pure ()
        | none => pure ()
      for c in cs do go ctx? c
  for t in trees do go none t
  st.get

/-- The `resolved`, `insts`, `inst_keys` and `declares` fields of a command (see above). -/
unsafe def factsJ (env headerEnv : Environment) (stx : Syntax) (trees : Array InfoTree) : IO (List (String × Json)) := do
  let some r := stx.getRange? | return []
  let vs := ((valueStart? stx).map (·.byteIdx)).getD r.stop.byteIdx
  let f ← factsOf env (tokenRanges stx) r.start.byteIdx r.stop.byteIdx vs trees
  -- and the constants of what it declared: a tactic proof's instance arguments are assigned after
  -- the info trees' terms were recorded (Problem340: `exact AddCircle.liftIco_zero_coe_apply ht`
  -- used the module's `local instance : Fact ((0 : ℝ) < 100)` only in the final proof term). Read
  -- here, the names agree with the info trees' (a generated instance name can differ from the
  -- compiled port's when sibling modules declare the same one)
  let mut f := f
  for c in f.declares.toList do
    if let some ci := env.find? c then
      f := { f with consts := ci.type.getUsedConstants.foldl (·.insert ·) f.consts,
                    sigConsts := ci.type.getUsedConstants.foldl (·.insert ·) f.sigConsts }
      if let some v := ci.value? (allowOpaque := true) then
        f := { f with consts := v.getUsedConstants.foldl (·.insert ·) f.consts }
  let local? (c : Name) : Bool := Meta.isInstanceCore env c &&
    ((match env.getModuleIdxFor? c with
      | none => true
      | some idx => ourModule env.header.moduleNames[idx.toNat]!) || !Meta.isInstanceCore headerEnv c)
  let names (s : NameSet) : Json := toJson ((s.toList.map toString).toArray.qsort (· < ·))
  -- every constant of ours whose type is a class (an instance, or a proof Lean shared with one:
  -- Problem340's theorems name a sibling module's equal `Fact ((0 : ℝ) < 100)` constant, not the
  -- local instance instance search found), as "Class Head …"
  let ours (c : Name) : Bool := match env.getModuleIdxFor? c with
    | none => true
    | some idx => ourModule env.header.moduleNames[idx.toNat]!
  let classKey (c : Name) : Option String := do
    let (k, hs) ← problemKey env c #[]
    guard (isClass env k)
    return " ".intercalate ((#[k] ++ hs).map toString).toList
  let keysOf (s : NameSet) : Json := toJson ((s.toList.filter (fun c => ours c && !f.declares.contains c) |>.filterMap classKey |>.toArray).qsort (· < ·) |>.toList.eraseDups.toArray)
  let insts := f.consts.toList.filter local?
  let sigInsts := f.sigConsts.toList.filter local?
  let res := f.resolved.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 < y.2.1)
  let decl := f.declares.toList.map fun c =>
    match (if Meta.isInstanceCore env c then problemKey env c #[] else none) with
    | some (k, hs) => Json.arr #[toJson (toString c), toJson (toString k), toJson (hs.map toString)]
    | none => Json.arr #[toJson (toString c), toJson "", toJson (#[] : Array String)]
  return [("resolved", Json.arr <| res.map fun (a, b, v) =>
            Json.arr (#[toJson a, toJson b, toJson v] ++
              (if f.fieldRanges.contains (a, b) then #[toJson "f"]
               else if f.binderRanges.contains (a, b) then #[toJson "b"] else #[]))),
          ("insts", names (insts.foldl (·.insert ·) {})),
          ("sig_insts", names (sigInsts.foldl (·.insert ·) {})),
          ("inst_keys", toJson (f.keys.toArray.qsort (· < ·))),
          ("used_keys", keysOf f.consts), ("sig_used_keys", keysOf f.sigConsts),
          ("declares", Json.arr decl.toArray)]

/-- Commands that set context for the rest of their scope and end with it -- what a command moved
elsewhere must carry. `open scoped X` adds no `OpenDecl`, so the commands themselves are recorded,
not `Scope.openDecls`. -/
def contextKind (k : Name) : Bool :=
  k ∈ [``Lean.Parser.Command.open, ``Lean.Parser.Command.variable, ``Lean.Parser.Command.universe,
       ``Lean.Parser.Command.include, ``Lean.Parser.Command.omit, ``Lean.Parser.Command.set_option]

/-- A context command: one of the kinds above, or an `attribute [local …]` command (`attribute
[local instance] polishSpace_P1` lasts to the end of its scope, like an `open`; a block moved out of
that scope lost the instance, Lodha–Moore 2026-10-02). A global `attribute` is a permanent change,
not context. -/
def isContextCmd (stx : Syntax) : Bool :=
  contextKind stx.getKind ||
  (stx.getKind == ``Lean.Parser.Command.attribute &&
    ((stx.reprint.getD "").splitOn "[local ").length > 1)

/-- Commands elaborated even in parse-only mode: they change how later text parses (notation,
syntax, scoped opens) or which namespace and options are in force. Declarations are not. -/
def shapesParsing (k : Name) : Bool :=
  k ∈ [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section, `Lean.Parser.Command.end,
       `Lean.Parser.Command.open, `Lean.Parser.Command.set_option, `Lean.Parser.Command.universe,
       `Lean.Parser.Command.noncomputableSection, `Lean.Parser.Command.notation,
       `Lean.Parser.Command.mixfix, `Lean.Parser.Command.macro, `Lean.Parser.Command.syntax,
       `Lean.Parser.Command.macro_rules, `Lean.Parser.Command.syntaxAbbrev,
       `Lean.Parser.Command.syntaxCat,
       -- Mathlib's `scoped[NS] notation …`: unread, every later use of the notation truncated its
       -- command at the notation (Erdős 3 v2: `f ○ 𝟭_[s] = … /ℚ …` ended at `f`)
       `Mathlib.Tactic.scopedNS] ||
  (k.toString.endsWith "notation3")

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if isStructure env n then "structure" else "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- What a declaration rests on, stopping at statements: the `Theorems.*` constants (published
statements or draft stubs) reached through this file and our own other modules, and whether
`sorryAx` is reachable WITHOUT passing through one. A milestone's proof is complete when it is
`sorry`-free in this sense; the statements it rests on are its graph edges. Mathlib and core are
not entered. -/
partial def restsOn (env : Environment) (todo : List Name) (seen stmts : NameSet) (hasSorry : Bool) :
    NameSet × Bool :=
  match todo with
  | [] => (stmts, hasSorry)
  | c :: rest =>
    if seen.contains c then restsOn env rest seen stmts hasSorry else
    let seen := seen.insert c
    if c == ``sorryAx then restsOn env rest seen stmts true else
    let next := ((env.find? c).map (·.getUsedConstantsAsSet.toList)).getD []
    match env.getModuleIdxFor? c with
    | none => restsOn env (next ++ rest) seen stmts hasSorry
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `Theorems then restsOn env rest seen (stmts.insert c) hasSorry
      else if ourModule m then restsOn env (next ++ rest) seen stmts hasSorry
      else restsOn env rest seen stmts hasSorry

unsafe def main (args : List String) : IO UInt32 := do
  let some path := args.head? | IO.eprintln "usage: LeanInfo FILE.lean [--parse-only]"; return 2
  let parseOnly := args.contains "--parse-only"
  let idents := args.contains "--idents"
  let noDecls := args.contains "--no-decls"
  let mainModule : Name := match args.dropWhile (· != "--module") with
    | _ :: m :: _ => m.toName
    | _ => .anonymous
  let candidates : Array Name := match args.dropWhile (· != "--candidates") with
    | _ :: ms :: _ => (ms.splitOn ",").filter (· ≠ "") |>.map String.toName |>.toArray
    | _ => #[]
  let argAfter (flag : String) : Option String := match args.dropWhile (· != flag) with
    | _ :: v :: _ => some v
    | _ => none
  let oleanOut? := argAfter "--olean"
  let ileanOut? := argAfter "--ilean"
  -- `-Dname=value` as `lean` takes it (the build passes -DautoImplicit=false)
  let mut dOpts : Options := {}
  for a in args do
    if a.startsWith "-D" then
      match ((a.drop 2).toString).splitOn "=" with
      | [k, v] =>
        let dv : DataValue := if v == "true" then .ofBool true else if v == "false" then .ofBool false
          else match v.toNat? with | some k => .ofNat k | none => .ofString v
        dOpts := dOpts.insert (String.toName k) dv
      | _ => pure ()
  -- build time: importing, elaborating and writing outputs, not the reporting
  let buildNs ← IO.mkRef (0 : Nat)
  let t0 ← IO.monoNanosNow
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let fm := inputCtx.fileMap
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- synchronous elaboration: every declaration's value is in the environment when we read it
  let opts : Options := Elab.async.set dOpts false
  let (env, messages) ← processHeaderCore (HeaderSyntax.startPos header)
    (HeaderSyntax.imports header ++ candidates.map fun m => ({ module := m } : Import))
    (HeaderSyntax.isModule header)
    opts messages inputCtx (headerStx? := header) (mainModule := mainModule)
  let headerEnv := env
  buildNs.modify (· + ((← IO.monoNanosNow) - t0))
  let factsRef ← IO.mkRef (#[] : Array (List (String × Json)))
  -- for --olean/--ilean: each command's messages (its lints) and info trees
  let lintsRef ← IO.mkRef (#[] : Array (Option Syntax × MessageLog))
  let treesRef ← IO.mkRef (#[] : Array InfoTree)
  let kindsRef ← IO.mkRef ({} : NameSet)
  -- one loop for both modes, like Frontend.processCommand but keeping every message (elaboration
  -- resets the command state's log per command -- Elab/Command.lean, elabCommandTopLevel -- and
  -- each parse starts from a fresh log so its syntax errors survive too). In parse-only mode only
  -- the commands that change how later text parses or which namespace is open are elaborated
  -- (`open scoped ENNReal` makes `ℝ≥0∞` parse); declarations never are.
  -- the scope mirror: for each open scope, the command that opened it (none for the file's root),
  -- how many of Lean's scope levels it opened (`namespace A.B` opens two), and the context
  -- commands elaborated in it; every command records the mirror as it was before it
  let rec loop (acc : Array (Name × List OpenDecl)) (got : Array Message) (refs : Array NameSet)
      (stack : Array (Option Nat × Nat × Array Nat)) (ctxs : Array (Array (Option Nat × Array Nat))) :
      FrontendM (Array (Name × List OpenDecl) × Array Message × Array NameSet × Array (Array (Option Nat × Array Nat))) := do
    updateCmdPos
    let i := (← get).commands.size
    let ctxs := ctxs.push (stack.map fun (o, _, cs) => (o, cs))
    let cmdState ← getCommandState
    let scope := cmdState.scopes.head!
    let acc := acc.push (scope.currNamespace, scope.openDecls)
    let pmctx : Parser.ParserModuleContext :=
      { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, ps, pmsgs) := Parser.parseCommand (← getInputContext) pmctx (← getParserState) {}
    modify fun st => { st with commands := st.commands.push cmd }
    setParserState ps
    let mut emsgs : Array Message := #[]
    let mut cmdRefs : NameSet := ∅
    let mut facts : List (String × Json) := []
    if !parseOnly || shapesParsing cmd.getKind then
      let te ← IO.monoNanosNow
      elabCommandAtFrontend cmd
      buildNs.modify (· + ((← IO.monoNanosNow) - te))
      emsgs := (← getCommandState).messages.reportedPlusUnreported.toArray
      unless parseOnly do
        -- the info state, like the message log, is per command (elabCommandTopLevel resets both),
        -- so every tree in it is this command's; fill their holes before reading them
        let info ← IO.wait (← getCommandState).infoState.substituteLazy
        let trees := info.trees.toArray.map (·.substitute info.assignment)
        cmdRefs := referencedConsts trees
        if ileanOut?.isSome then treesRef.modify (· ++ trees)
        if oleanOut?.isSome then lintsRef.modify (·.push (some cmd, (← getCommandState).messages))
        if idents then
          facts ← factsJ (← getCommandState).env headerEnv cmd trees
          -- the syntax kinds a notation (or syntax) command adds, and the ones of this file a
          -- command's syntax uses: which notation a declaration actually uses
          let mut newK : Array Name := #[]
          if shapesParsing cmd.getKind then
            let before := (Parser.parserExtension.getState cmdState.env).kinds
            let after := (Parser.parserExtension.getState (← getCommandState).env).kinds
            newK := after.foldl (fun acc k _ => if before.contains k then acc else acc.push k) #[]
          kindsRef.modify fun ks => newK.foldl (·.insert ·) ks
          let used := kindsUsed (← kindsRef.get) cmd {}
          facts := facts ++ [("declares_kinds", toJson (newK.map toString)),
                             ("kinds_used", toJson ((used.toList.map toString).toArray.qsort (· < ·)))]
    factsRef.modify (·.push facts)
    let got := got ++ pmsgs.toArray ++ emsgs
    let refs := refs.push cmdRefs
    let d1 := (← getCommandState).scopes.length
    let d0 := stack.foldl (fun a (_, k, _) => a + k) 0
    let mut stack := stack
    if d1 > d0 then
      stack := stack.push (some i, d1 - d0, #[])
    else if d1 < d0 then
      let mut d := d0
      while d > d1 && stack.size > 1 do
        d := d - stack.back!.2.1
        stack := stack.pop
    else if isContextCmd cmd then
      stack := stack.modify (stack.size - 1) fun (o, k, cs) => (o, k, cs.push i)
    if Parser.isTerminalCommand cmd then return (acc, got, refs, ctxs) else loop acc got refs stack ctxs
  let ((scopes, got, cmdRefs, ctxs), s) ← (loop #[] #[] #[] #[(none, 1, #[])] #[]).run { inputCtx } |>.run
    { commandState := Command.mkState env {} opts, parserState, cmdPos := parserState.pos }
  -- commands without a source range are not reported, so context indices are renumbered
  let mut jidx : Array (Option Nat) := #[]
  let mut nJ := 0
  for stx in s.commands do
    if stx.getRange?.isSome then
      jidx := jidx.push (some nJ); nJ := nJ + 1
    else
      jidx := jidx.push none
  let ctxJ (c : Array (Option Nat × Array Nat)) : Json := Json.arr <| c.map fun (o, cs) =>
    Json.mkObj [("opener", match o.bind (jidx[·]?.join) with | some j => toJson j | none => Json.null),
                ("cmds", toJson (cs.filterMap (jidx[·]?.join)))]
  let cmds := s.commands.zip (scopes.zip (ctxs.map ctxJ))
  let msgArr := messages.reportedPlusUnreported.toArray ++ got
  let finalEnv := s.commandState.env
  let env := finalEnv
  let factsArr ← factsRef.get
  let commandsJ := (cmds.zip factsArr).filterMap fun ((stx, sc, cx), fx) =>
    (commandJ fm stx sc cx idents).map (·.mergeObj (Json.mkObj fx))
  -- declarations: user-facing constants of this file (they have declaration ranges)
  let mine := env.constants.toList.filter fun (n, _) => (env.getModuleIdxFor? n).isNone
  let mut ranges : Std.HashMap Name DeclarationRanges := {}
  for (n, _) in (if noDecls then [] else mine) do
    if let .ok (some rg) ← ((findDeclarationRanges? n : CoreM _).run' { fileName := path, fileMap := fm, initHeartbeats := (← IO.getNumHeartbeats) } { env }).toBaseIO then
      ranges := ranges.insert n rg
  let userFacing (n : Name) : Bool :=
    ranges.contains n && !(n.isInternal && (privateToUserName? n).isNone)
  -- dependencies, folded through auxiliary constants of this file
  let rec deps (fuel : Nat) (n : Name) (seen : NameSet) : NameSet × NameSet := Id.run do
    let some ci := env.find? n | return (∅, seen)
    let mut out : NameSet := ∅
    let mut seen := seen
    if fuel = 0 then return (out, seen)
    for c in ci.getUsedConstantsAsSet.toList do
      if seen.contains c || c == n then continue
      seen := seen.insert c
      if (env.getModuleIdxFor? c).isSome || userFacing c then
        out := out.insert c
      else
        let (o, s') := deps (fuel - 1) c seen
        out := out.union o; seen := s'
    return (out, seen)
  -- the command each declaration came from: the last one starting at or before its range
  let cmdStarts : Array Nat := s.commands.map fun stx => (stx.getPos?.getD 0).byteIdx
  let refsOf (rg : DeclarationRanges) : NameSet := Id.run do
    let b := (fm.ofPosition rg.range.pos).byteIdx
    let mut out : NameSet := ∅
    for i in [0:cmdStarts.size] do
      if cmdStarts[i]! ≤ b then out := cmdRefs.getD i ∅
    return out
  -- copies (--candidates): the candidate modules' theorems, indexed by normalised statement
  let candSet : NameSet := candidates.foldl (·.insert ·) ∅
  let isLocalPred (c : Name) : Bool := (env.getModuleIdxFor? c).isNone &&
    match env.find? c with
    | some (.defnInfo d) => d.type.getForallBody.isProp
    | _ => false
  let runMeta {α : Type} (x : MetaM α) : IO (Option α) := do
    match ← ((Meta.MetaM.run' x).run' { fileName := path, fileMap := fm, initHeartbeats := (← IO.getNumHeartbeats) } { env }).toBaseIO with
    | .ok a => pure (some a)
    | .error _ => pure none
  let mut index : Std.HashMap UInt64 (Array (Name × Expr)) := {}
  if !parseOnly && !candidates.isEmpty then
    for (n, ci) in env.constants.toList do
      let some idx := env.getModuleIdxFor? n | continue
      unless candSet.contains env.header.moduleNames[idx.toNat]! do continue
      unless (match ci with | .thmInfo _ => true | _ => false) && !n.isInternal do continue
      if let some e ← runMeta (normStatement isLocalPred ci) then
        index := index.insert e.hash ((index.getD e.hash #[]).push (n, e))
  let mut declsJ : Array Json := #[]
  -- parse-only mode reports commands, not declarations (the few it elaborates -- notation --
  -- would make a partial, misleading list)
  for (n, ci) in (if parseOnly || noDecls then [] else mine) do
    unless userFacing n do continue
    let some rg := ranges.get? n | continue
    let (used, _) := deps 64 n ∅
    -- plus what the source names: an imported or user-facing name as is, an auxiliary folded
    let mut used := used
    for c in (refsOf rg).toList do
      if c == n || used.contains c then continue
      if (env.getModuleIdxFor? c).isSome || userFacing c then used := used.insert c
      else if (env.find? c).isSome then used := used.union (deps 64 c ∅).1
    let usesLocal := used.toList.filter (fun c => (env.getModuleIdxFor? c).isNone)
    let usesImported := used.toList.filterMap fun c => do
      let idx ← env.getModuleIdxFor? c
      let m := env.header.moduleNames[idx.toNat]!
      if ourModule m then some (Json.mkObj [("name", toJson (toString c)), ("module", toJson (toString m))]) else none
    let ty ← match ← ((Meta.MetaM.run' (PrettyPrinter.ppExpr ci.type)).run' { fileName := path, fileMap := fm, initHeartbeats := (← IO.getNumHeartbeats) } { env }).toBaseIO with
      | .ok f => pure (toString f)
      | .error _ => pure ""
    let user := (privateToUserName? n).getD n
    let mut same : Array String := #[]
    let mut compared := true
    if !candidates.isEmpty && (match ci with | .thmInfo _ => true | _ => false) then
      match ← runMeta (normStatement isLocalPred ci) with
      | some e =>
        same := (index.getD e.hash #[]).filterMap fun (m, e') =>
          if m != n && e' == e then some (toString m) else none
      | none => compared := false
    declsJ := declsJ.push <| Json.mkObj [
      ("name", toJson (toString user)), ("private", toJson (privateToUserName? n).isSome),
      ("kind", toJson (kindOf env n ci)),
      ("range", Json.mkObj [("start", positionJ fm rg.range.pos), ("end", positionJ fm rg.range.endPos)]),
      ("selection", Json.mkObj [("start", positionJ fm rg.selectionRange.pos), ("end", positionJ fm rg.selectionRange.endPos)]),
      ("type", toJson ty), ("type_hash", toJson ci.type.hash.toNat),
      ("uses_local", toJson ((usesLocal.map fun c => toString ((privateToUserName? c).getD c)).toArray.qsort (· < ·))),
      ("uses_imported", toJson usesImported.toArray),
      ("rests_on", toJson (((restsOn env [n] {} {} false).1.toList.map toString).toArray.qsort (· < ·))),
      ("uses_sorry", toJson (restsOn env [n] {} {} false).2)] |>.mergeObj
      (if candidates.isEmpty then Json.mkObj [] else
        Json.mkObj [("same_statement_as", toJson same), ("statement_compared", toJson compared)])
  let declsSorted := declsJ.qsort fun a b =>
    (a.getObjValD "range" |>.getObjValD "start" |>.getObjValD "byte" |>.getNat?.toOption.getD 0) <
    (b.getObjValD "range" |>.getObjValD "start" |>.getObjValD "byte" |>.getNat?.toOption.getD 0)
  let mut msgsJ : Array Json := #[]
  for m in msgArr do
    let sev := match m.severity with | .error => "error" | .warning => "warning" | .information => "information"
    msgsJ := msgsJ.push <| Json.mkObj [
      ("severity", toJson sev), ("start", positionJ fm m.pos), ("end", positionJ fm (m.endPos.getD m.pos)),
      ("text", toJson (← m.data.toString))]
  -- the build's outputs, as `lean -o`/`-i` writes them (Frontend.runFrontend), when nothing failed
  let failed := msgArr.any (·.severity == .error)
  let tw ← IO.monoNanosNow
  if let some o := oleanOut? then
    unless failed || parseOnly do
      let env ← Linter.recordLints fm finalEnv (← lintsRef.get)
      writeModule (writeIR := !Compiler.compiler.postponeCompile.get opts) env o
  if let some il := ileanOut? then
    unless failed || parseOnly do
      let references := Lean.Server.findModuleRefs fm (← treesRef.get) (localVars := false)
      let (moduleRefs, decls) ← references.toLspModuleRefs
      let ilean : Lean.Server.Ilean := {
        module := mainModule, directImports := Server.collectImports header,
        references := moduleRefs, decls }
      IO.FS.writeFile il <| Json.compress <| toJson ilean
  buildNs.modify (· + ((← IO.monoNanosNow) - tw))
  IO.println <| Json.compress <| Json.mkObj [
    ("file", toJson path), ("mode", toJson (if parseOnly then "parse" else "elaborate")),
    ("commands", toJson commandsJ), ("decls", toJson declsSorted), ("messages", toJson msgsJ),
    ("build_ms", toJson ((← buildNs.get) / 1000000))]
  return 0

end LeanInfo

unsafe def main (args : List String) : IO UInt32 := LeanInfo.main args
