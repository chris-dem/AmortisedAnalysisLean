import ProofWidgets.Presentation.Expr
import ProofWidgets.Component.Panel.SelectionPanel
import ProofWidgets.Component.Panel.GoalTypePanel
import DsaAnalysis.Visualise.Basic

/-! # Drawing states inside proofs

Expression presenters that draw the states of a data structure in the infoview while you prove
things about them. To turn them on in a file that imports a structure's `Visualise` module:

```
show_panel_widgets [local ProofWidgets.GoalTypePanel, local ProofWidgets.SelectionPanel]
```

`GoalTypePanel` draws the main goal as you move through a proof. `SelectionPanel` draws whatever
you shift-click in the goal or the hypotheses.

**Steps.** Each step in the goal, written `D.tr s op` or `D.cost op s`, is drawn as one card per
case: the case's condition and the step's cost in that case, then the state before and the state
after, with the change marked (green: added, orange: copied or moved, red outline: removed). While
`op` is still a variable there is a set of cards per operation. A case that a hypothesis rules out
(as after `split_ifs`) is left out.

**States.** Other states in the goal are drawn on their own.

States in proofs are mostly symbolic. A count whose value is known is drawn as that many cells;
other counts are drawn as `■ ■ ⋯ ■` with the count's expression underneath. A count is known if
it is a numeral, a term without variables (which is run), or fixed by a hypothesis such as
`s.out_stack = 0` or `(s.out_stack == 0) = true`. The pictures use the hypotheses in scope, so
the same state can look different in different cases.

To draw a new structure, register a presenter built with `statePresenter` and a `GoalDrawing`.
-/

open Lean (Expr Name mkNot)
open Lean.Meta
open ProofWidgets (Html ExprPresenter InteractiveCode)

namespace Visualise

/-! ### Terms and hypotheses -/

/-- `e` as hoverable code, as in the goal display. -/
def exprCode (e : Expr) : MetaM Html := do
  return Html.ofComponent InteractiveCode ⟨← Lean.Widget.ppExprTagged e⟩ #[]

/-- Whether `e` can be run: it has no free variables, metavariables or `sorry`. -/
def isClosedTerm (e : Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasSorry

unsafe def evalNatClosedUnsafe (e : Expr) : MetaM ℕ := evalExpr' ℕ ``Nat e
unsafe def evalBoolClosedUnsafe (e : Expr) : MetaM Bool := evalExpr' Bool ``Bool e

/-- Runs the closed term `e : ℕ`. -/
@[implemented_by evalNatClosedUnsafe] opaque evalNatClosed (e : Expr) : MetaM ℕ
/-- Runs the closed term `e : Bool`. -/
@[implemented_by evalBoolClosedUnsafe] opaque evalBoolClosed (e : Expr) : MetaM Bool

/-- `a` and `b` are the same term, up to reducible unfolding. -/
def sameTerm (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducible <| isDefEq a b

/-- Whether a hypothesis states `p`. -/
def hypothesis (p : Expr) : MetaM Bool := do
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    if ← sameTerm (← Lean.instantiateMVars d.type) p then return true
  return false

/-- The value of `e : ℕ`, if it is a numeral, a closed term that runs, or fixed by a hypothesis
`e = n`, `n = e` or `(e == n) = true`. -/
def natValue? (e : Expr) : MetaM (Option ℕ) := do
  if let some n ← (evalNat e).run then return some n
  if isClosedTerm e then
    try return some (← evalNatClosed e) catch _ => pure ()
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    let some (_, lhs, rhs) := t.eq? | continue
    for (x, n) in [(lhs, rhs), (rhs, lhs)] do
      if let some v ← (evalNat n).run then
        if ← sameTerm x e then return some v
    if rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``BEq.beq 4 then
      if let some v ← (evalNat lhs.appArg!).run then
        if ← sameTerm lhs.appFn!.appArg! e then return some v
  return none

/-! ### Fields -/

/-- A field of a state as it appears in a goal. -/
structure Field where
  expr : Expr
  /-- The field's value, when it is known (see `natValue?`). -/
  value? : Option ℕ
  /-- The field's expression, as hoverable code. -/
  code : Html

/-- A field for `e`. A term without variables is shown as its value. -/
def Field.ofExpr (e : Expr) : MetaM Field := do
  let e ← Lean.instantiateMVars e
  let value? ← natValue? e
  let shown := match value? with
    | some n => if isClosedTerm e then Lean.mkNatLit n else e
    | none => e
  return { expr := e, value?, code := ← exprCode shown }

/-- `a - b`. -/
def Field.sub (a b : Field) : MetaM Field := do
  let e ← mkAppM ``HSub.hSub #[a.expr, b.expr]
  match a.value?, b.value? with
  | some x, some y => return { expr := e, value? := some (x - y), code := ← exprCode (Lean.mkNatLit (x - y)) }
  | _, some 0 => return a
  | _, _ => Field.ofExpr e

/-- How `after` relates to `before`: `some k` when `after` is `before + k`, and `some (-k)` when
it is `before - k`. -/
def offset? (after before : Field) : MetaM (Option Int) := do
  if let (some a, some b) := (after.value?, before.value?) then return some ((a : Int) - b)
  if ← sameTerm after.expr before.expr then return some 0
  match after.expr.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, k]) =>
    if let some k ← (evalNat k).run then
      if ← sameTerm x before.expr then return some k
  | (``HSub.hSub, #[_, _, _, _, x, k]) =>
    if let some k ← (evalNat k).run then
      if ← sameTerm x before.expr then return some (-(k : Int))
  | _ => pure ()
  return none

/-- Whether `a ≤ b` is known, from the values or from a hypothesis. -/
def knownLe (a b : Field) : MetaM Bool := do
  if let (some x, some y) := (a.value?, b.value?) then return x ≤ y
  if ← sameTerm a.expr b.expr then return true
  if ← hypothesis (← mkAppM ``LE.le #[a.expr, b.expr]) then return true
  hypothesis (← mkAppM ``GE.ge #[b.expr, a.expr])

/-! ### Pictures of counts -/

/-- `f` cells of kind `c`: the cells themselves when `f`'s value is known and at most 16, and
otherwise `■ ■ ⋯ ■` with `f`'s expression underneath. Nothing for a known `0`. -/
def run (f : Field) (c : Cell) : Array Html :=
  match f.value? with
  | some n => if n ≤ 16 then (Array.replicate n c).map (·.toHtml) else #[symbolic]
  | none => #[symbolic]
where
  symbolic : Html :=
    el "div" (json% {display: "inline-flex", flexDirection: "column", alignItems: "center",
      gap: "2px"})
      #[el "div" (json% {display: "flex", alignItems: "center", gap: "2px"})
          #[c.toHtml, c.toHtml,
            el "span" (json% {color: $(mutedInk), fontSize: "11px", lineHeight: "16px"})
              #[.text "⋯"],
            c.toHtml],
        el "div" (json% {fontSize: "11px", color: $(mutedInk), whiteSpace: "nowrap"})
          #[f.code]]

/-- Pieces of a picture side by side, lined up at the top. -/
def cells (parts : Array Html) : Html :=
  el "div" (json% {display: "flex", alignItems: "flex-start", gap: "2px", flexWrap: "wrap"})
    parts

/-- A caption key whose label contains code. -/
def keyWith (c : Cell) (label : Array Html) : Html :=
  el "span" (json% {display: "inline-flex", alignItems: "center", gap: "4px"})
    (#[c.toHtml 10] ++ label)

/-- Labelled code for a caption, e.g. `capacity c`. -/
def labelled (label : String) (f : Field) : Html :=
  el "span" (json% {}) #[.text s!"{label} ", f.code]

/-- How to draw a structure's states in goals. Both functions get a state's non-proof fields, in
order, and run in the context of the case being drawn, so they can use its hypotheses. -/
structure GoalDrawing where
  /-- A picture of a state. -/
  draw : Array Field → MetaM Html
  /-- A picture of the state after a step, marking the change from `before`. -/
  drawStep : (before after : Array Field) → MetaM Html

/-! ### Reading states out of terms -/

/-- `whnf`, but leaving `if`s folded so that each branch can be drawn on its own. -/
def whnfKeepIfs (e : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun cfg info =>
    if info.name == ``ite || info.name == ``dite || info.name == ``cond then pure false
    else canUnfoldDefault cfg info) (whnf e)

/-- Whether `e` has type `structName`. -/
def isStateOf (structName : Name) (e : Expr) : MetaM Bool := do
  try return (← whnfR (← inferType e)).isConstOf structName
  catch _ => return false

/-- The non-proof fields of the state `e`: the arguments if `e` is a constructor application,
and otherwise the projections `e.field`. -/
def fieldsOf (structName : Name) (e : Expr) : MetaM (Array Field) := do
  let env ← Lean.getEnv
  let ctor := Lean.getStructureCtor env structName
  let fields ← if e.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then
      pure (e.getAppArgs.extract ctor.numParams (ctor.numParams + ctor.numFields))
    else
      (Lean.getStructureFields env structName).mapM (mkProjection e)
  (← fields.filterM fun f => return !(← isProof f)).mapM Field.ofExpr

/-- `some true` if a hypothesis proves `c`, `some false` if one proves `¬c`, and otherwise the
answer of the `Decidable` instance `inst`, when it can be run or reduces to one. -/
def decideCond (c inst : Expr) : MetaM (Option Bool) := do
  if ← hypothesis c then return some true
  if ← hypothesis (mkNot c) then return some false
  let decide := Lean.mkApp2 (Lean.mkConst ``Decidable.decide) c inst
  if isClosedTerm decide then
    try return some (← evalBoolClosed decide) catch _ => pure ()
  try
    let inst ← whnf inst
    if inst.isAppOf ``Decidable.isTrue then return some true
    if inst.isAppOf ``Decidable.isFalse then return some false
  catch _ => pure ()
  return none

/-- The negation of `c`, written the way a reader would: `a < b` for `¬ b ≤ a`, and `b = false`
for `¬ b = true`. -/
def negation (c : Expr) : MetaM Expr := do
  if let some (_, a, b) := c.le? then
    if let some e ← Lean.observing? (mkAppM ``LT.lt #[b, a]) then return e
  if c.isAppOfArity ``GE.ge 4 then
    if let some e ← Lean.observing? (mkAppM ``LT.lt #[c.appFn!.appArg!, c.appArg!]) then return e
  if let some (ty, b, rhs) := c.eq? then
    if ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true then
      return ← mkEq b (Lean.mkConst ``Bool.false)
  return mkNot c

/-- The cases of the term `e`: one per way through its `if`s that the hypotheses allow, each with
the conditions along the way, as code, and the result of `leaf`. `leaf` gets the term the case
leads to, and runs with the case's conditions as hypotheses. A term that does not reduce to a
constructor, a variable or an `if` is passed to `leaf` as it is written. -/
partial def cases {α : Type} (leaf : Expr → MetaM α) (e : Expr) (fuel : ℕ := 4) :
    MetaM (Array (Array Html × α)) := do
  let written := e
  let e ← whnfKeepIfs e
  let atLeaf : MetaM (Array (Array Html × α)) := do
    return #[(#[], ← leaf (if e.isFVar || (← isConstructorApp e) then e else written))]
  if fuel = 0 then return ← atLeaf
  let split (c inst : Expr) (yes no : Expr → MetaM (Array (Array Html × α))) := do
    let yes' := withLocalDeclD `h c yes
    let no' := withLocalDeclD `h (mkNot c) no
    match ← decideCond c inst with
    | some true => yes'
    | some false => no'
    | none =>
      let cc ← exprCode c
      let nc ← exprCode (← negation c)
      return (← yes').map (fun (cs, x) => (#[cc] ++ cs, x)) ++
        (← no').map (fun (cs, x) => (#[nc] ++ cs, x))
  match e.getAppFnArgs with
  | (``ite, #[_, c, inst, t, f]) =>
    split c inst (fun _ => cases leaf t (fuel - 1)) (fun _ => cases leaf f (fuel - 1))
  | (``dite, #[_, c, inst, t, f]) =>
    split c inst (fun h => cases leaf (t.beta #[h]) (fuel - 1))
      (fun h => cases leaf (f.beta #[h]) (fuel - 1))
  | _ => atLeaf

/-- `e` with the `if`s that the hypotheses decide taken. An undecided `if` is left as it is, and
a term without variables is replaced by its value. -/
partial def resolveIfs (e : Expr) (fuel : ℕ := 8) : MetaM Expr := do
  if fuel = 0 then return e
  if isClosedTerm e then
    try return Lean.mkNatLit (← evalNatClosed e) catch _ => pure ()
  let r ← whnfKeepIfs e
  match r.getAppFnArgs with
  | (``ite, #[_, c, inst, t, f]) =>
    match ← decideCond c inst with
    | some true => resolveIfs t (fuel - 1)
    | some false => resolveIfs f (fuel - 1)
    | none => return r
  | _ =>
    if let some n ← (evalNat r).run then return Lean.mkNatLit n
    return e

/-- When `op` is not yet known, but its type is an enumeration (constructors without fields,
at most 8 of them), its possible values. -/
def enumCases? (op : Expr) : MetaM (Option (Array Expr)) := do
  if ← isConstructorApp (← whnf op) then return none
  let ty ← whnf (← inferType op)
  let .const n us := ty | return none
  let env ← Lean.getEnv
  let some (.inductInfo info) := env.find? n | return none
  if info.numParams != 0 || info.numIndices != 0 || 8 < info.ctors.length then return none
  for c in info.ctors do
    let some (.ctorInfo ci) := env.find? c | return none
    if ci.numFields != 0 then return none
  return some (info.ctors.map (Lean.mkConst · us)).toArray

/-! ### Steps -/

/-- A step of the data structure `D` from `s` by `op`. -/
structure StepTerm where
  D : Expr
  s : Expr
  op : Expr

/-- `D.tr s op`. -/
def StepTerm.tr (t : StepTerm) : MetaM Expr := do
  let flts ← mkAppM ``Cslib.Automata.DA.toFLTS #[← mkAppM ``DataStructure.toDA #[t.D]]
  mkAppM ``Cslib.FLTS.tr #[flts, t.s, t.op]

/-- `D.cost op s`. -/
def StepTerm.cost (t : StepTerm) : MetaM Expr := mkAppM ``DataStructure.cost #[t.D, t.op, t.s]

/-- `e` as a step, if it is `D.tr s op` or `D.cost op s`. -/
def stepTerm? (e : Expr) : Option StepTerm :=
  if e.isAppOfArity ``Cslib.FLTS.tr 5 then
    let flts := e.getArg! 2
    if flts.isAppOfArity ``Cslib.Automata.DA.toFLTS 3 &&
        flts.appArg!.isAppOfArity ``DataStructure.toDA 3 then
      some ⟨flts.appArg!.appArg!, e.getArg! 3, e.getArg! 4⟩
    else none
  else if e.isAppOfArity ``DataStructure.cost 5 then
    some ⟨e.getArg! 2, e.getArg! 4, e.getArg! 3⟩
  else none

/-! ### Layout -/

/-- Small muted text. -/
def small (parts : Array Html) : Html :=
  el "div" (json% {color: $(mutedInk), fontSize: "11px"}) parts

/-- Rows of a short label and a picture. -/
def rows (items : Array (String × Html)) : Html :=
  el "div" (json% {display: "grid", gridTemplateColumns: "auto 1fr", columnGap: "10px",
    rowGap: "6px", alignItems: "start"}) <| items.flatMap fun (l, p) =>
      #[small #[.text l], p]

/-- A card: a label line, then the body, set off by a rule on the left. -/
def card (label : Array Html) (body : Html) : Html :=
  el "div" (json% {display: "flex", flexDirection: "column", gap: "6px", paddingLeft: "10px",
    borderLeft: $(s!"2px solid {ruleInk}")}) #[small label, body]

/-- `cs` joined into "if c₁, c₂". -/
def conditions (cs : Array Html) : Array Html :=
  if cs.isEmpty then #[] else #[.text "if "] ++ (cs.toList.intersperse (.text ", ")).toArray

/-- A heading of code and text. -/
def heading (parts : Array Html) : Html := el "div" (json% {fontWeight: 600}) parts

/-! ### Presenting -/

/-- A step drawn as one card per case (and per operation, when `op` is a variable). -/
def drawStepTerm (structName : Name) (g : GoalDrawing) (t : StepTerm) : MetaM Html := do
  let ops? ← enumCases? t.op
  let mut cards : Array Html := #[]
  for o in ops?.getD #[t.op] do
    let t' := { t with op := o }
    let cs ← cases (fun after => do
        let before ← fieldsOf structName t'.s
        let after ← fieldsOf structName after
        let cost ← resolveIfs (← t'.cost)
        return (← exprCode cost, rows #[("before", ← g.draw before),
          ("after", ← g.drawStep before after)])) (← t'.tr)
    let opCode ← exprCode o
    for (conds, cost, body) in cs.map fun (c, x) => (c, x.1, x.2) do
      let opPart := if ops?.isSome then #[opCode, .text "  "] else #[]
      let condPart := if conds.isEmpty then #[] else conditions conds ++ #[.text "  "]
      cards := cards.push <| card (opPart ++ condPart ++ #[.text "cost ", cost]) body
  return el "div" (json% {display: "flex", flexDirection: "column", gap: "8px"}) <|
    #[heading #[.text "step ", ← exprCode t.op, .text " from ", ← exprCode t.s]] ++ cards

/-- A state drawn on its own, one picture per case if it is an `if`. -/
def drawState (structName : Name) (g : GoalDrawing) (e : Expr) : MetaM Html := do
  let cs ← cases (fun e => do g.draw (← fieldsOf structName e)) e
  let body ← if cs.size = 1 ∧ cs[0]!.1.isEmpty then pure cs[0]!.2 else
    pure <| el "div" (json% {display: "flex", flexDirection: "column", gap: "8px"}) <|
      cs.map fun (conds, p) => card (conditions conds) p
  return el "div" (json% {display: "flex", flexDirection: "column", gap: "6px"})
    #[heading #[← exprCode e], body]

/-- The steps and other states of `structName` in `e`, in order, without repeats. Terms under
binders are skipped. -/
partial def stepsAndStates (structName : Name) (e : Expr) :
    MetaM (Array StepTerm × Array Expr) := do
  let rec visit (e : Expr) (acc : Array StepTerm × Array Expr) :
      MetaM (Array StepTerm × Array Expr) := do
    let (steps, states) := acc
    let acc ← if e.hasLooseBVars then pure acc else
      match stepTerm? e with
      | some t =>
        if (← isStateOf structName t.s) && !steps.any (fun u => u.s == t.s && u.op == t.op) then
          pure (steps.push t, states) else pure acc
      | none =>
        if !states.contains e && (← isStateOf structName e) then pure (steps, states.push e)
        else pure acc
    match e with
    | .app f a => visit a (← visit f acc)
    | .mdata _ b => visit b acc
    | .proj _ _ b => visit b acc
    | _ => return acc
  visit (← Lean.instantiateMVars e) (#[], #[])

/-- Draws `e`: a step, a state, or every step and state in a statement (or the statement of a
proof). A state that is the start of a step is drawn only as part of the step. -/
def presentStates (structName : Name) (g : GoalDrawing) (e : Expr) : MetaM Html := do
  let e ← Lean.instantiateMVars e
  let e ← if ← isProof e then inferType e else pure e
  if let some t := stepTerm? e then
    if ← isStateOf structName t.s then return ← drawStepTerm structName g t
  if ← isStateOf structName e then return ← drawState structName g e
  unless ← isProp e do throwError "not a step, state or statement"
  let (steps, states) ← stepsAndStates structName e
  let states := states.filter fun s => !steps.any (·.s == s)
  if steps.isEmpty && states.isEmpty then throwError "no steps or states"
  let items := (← steps.mapM (drawStepTerm structName g)) ++
    (← states.mapM (drawState structName g))
  return el "div" (json% {display: "flex", flexDirection: "column", gap: "16px",
    padding: "4px 0"}) items

/-- A presenter for the states of the structure `structName`. Register it with
`@[expr_presenter]`. -/
def statePresenter (userName : String) (structName : Name) (g : GoalDrawing) :
    ExprPresenter where
  userName := userName
  layoutKind := .block
  present := presentStates structName g

end Visualise
