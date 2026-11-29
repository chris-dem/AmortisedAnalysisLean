import DsaAnalysis.Visualise.Basic
import DsaAnalysis.Visualise.Goal
import DsaAnalysis.TwoStackQueue.Basic

/-! # Pictures of the two-stack queue

The queue is drawn front to back, left to right: the out-stack with its top on the left, then
the in-stack with its top on the right. `push` adds on the right and `pop` removes on the left.
When the out-stack is empty, `pop` first moves the whole in-stack across; the moved elements
are marked. In this layout the move keeps the elements in queue order, so only the divider
between the stacks jumps.

Put the cursor on a `#html` command to see its picture. `TSQueueBanker.lean` has a picture of
the banker's argument.

In a proof, `twoStackQueuePresenter` draws the queues in the goal (see `Visualise/Goal.lean`).
-/

open Visualise
open ProofWidgets (Html)

instance : ToString QueueOps where
  toString
    | .push => "push"
    | .pop => "pop"

/-- A stack segment: a muted label over `content`, or over "empty" when there is none. -/
private def segment (label : String) (content : Option Html) : Html :=
  el "div" (json% {display: "flex", flexDirection: "column", gap: "2px"})
    #[el "span" (json% {fontSize: "10px", color: $(mutedInk)}) #[.text label],
      content.getD <|
        el "span" (json% {fontSize: "11px", lineHeight: "16px", color: $(mutedInk)})
          #[.text "empty"]]

/-- An arrow at one end of the queue, level with the cells. -/
private def arrow (s : String) : Html :=
  el "div" (json% {display: "flex", flexDirection: "column", gap: "2px"})
    #[el "span" (json% {fontSize: "10px", visibility: "hidden"}) #[.text "·"],
      el "span" (json% {fontSize: "11px", color: $(mutedInk), lineHeight: "16px",
        whiteSpace: "nowrap"}) #[.text s]]

/-- The queue front to back: the out-stack, top on the left, then the in-stack, top on the right.
`none` is an empty stack. -/
private def queuePicture (outPart inPart : Option Html) : Html :=
  el "div" (json% {display: "flex", alignItems: "flex-start", gap: "8px"})
    #[arrow "pop ←", segment "out-stack" outPart,
      el "div" (json% {width: "2px", alignSelf: "stretch", background: $(ruleInk)}),
      segment "in-stack" inPart, arrow "← push"]

instance : Drawable TwoStackQueue where
  drawStep b a :=
    let moved := b.out_stack = 0 ∧ 0 < b.in_stack ∧ a.in_stack = 0
    let popped := a.in_stack + a.out_stack < b.in_stack + b.out_stack
    let pushed := b.in_stack + b.out_stack < a.in_stack + a.out_stack
    let outCells : Array Cell := (if popped then #[.removed] else #[]) ++
      Array.replicate a.out_stack (if moved then .moved else .full)
    let inCells : Array Cell := (Array.range a.in_stack).map fun i =>
      if pushed ∧ i + 1 = a.in_stack then .added else .full
    let notes : Array Html :=
      (if moved then #[key .moved s!"moved {b.in_stack} from in-stack to out-stack"] else #[]) ++
      (if popped then #[key .removed "popped the front"] else #[]) ++
      (if pushed then #[key .added "pushed on the back"] else #[])
    let part (cs : Array Cell) : Option Html := if cs.isEmpty then none else some (row cs)
    el "div" (json% {}) #[queuePicture (part outCells) (part inCells),
      caption (#[.text s!"in {a.in_stack}, out {a.out_stack}"] ++ notes)]

/-- A stack of `f` elements of kind `c` in a goal picture; `none` when it is known to be empty. -/
private def stack (f : Field) (c : Cell) : Option Html :=
  if f.value? == some 0 then none else some (cells (run f c))

/-- Draws queues in goals. A step is recognised from how the counts change: `push` adds one
element to the in-stack, `pop` removes one from the out-stack, and a `pop` that finds the
out-stack empty moves the in-stack across first. -/
@[expr_presenter]
def twoStackQueuePresenter : ProofWidgets.ExprPresenter :=
  statePresenter "Two-stack queue" ``TwoStackQueue {
    draw := fun fs => do
      let #[i, o] := fs | throwError "expected the fields in_stack and out_stack"
      return queuePicture (stack o .full) (stack i .full)
    drawStep := fun b a => do
      let #[i0, o0] := b | throwError "expected the fields in_stack and out_stack"
      let #[i1, o1] := a | throwError "expected the fields in_stack and out_stack"
      let di ← offset? i1 i0
      let dout ← offset? o1 o0
      let picture (outPart inPart : Option Html) (notes : Array Html) : Html :=
        el "div" (json% {}) #[queuePicture outPart inPart, caption notes]
      if di == some 1 && dout == some 0 then
        return picture (stack o0 .full) (some (cells (run i0 .full ++ #[Cell.added.toHtml])))
          #[key .added "pushed on the back"]
      if dout == some (-1) && di == some 0 then
        return picture (some (cells (#[Cell.removed.toHtml] ++ run o1 .full))) (stack i0 .full)
          #[key .removed "popped the front"]
      if i1.value? == some 0 && (← offset? o1 i0) == some (-1) then
        return picture (some (cells (#[Cell.removed.toHtml] ++ run o1 .moved))) none
          #[keyWith .moved #[.text "moved ", i0.code, .text " from the in-stack"],
            key .removed "popped the front"]
      if di == some 0 && dout == some 0 then
        return picture (stack o1 .full) (stack i1 .full) #[.text "unchanged"]
      return queuePicture (stack o1 .full) (stack i1 .full) }

-- A run of pushes and pops: each `pop` on an empty out-stack moves the whole in-stack across.
#html TSQueue.visualise
  [.push, .push, .push, .pop, .push, .pop, .pop, .pop, .push, .push, .pop, .pop, .pop]
