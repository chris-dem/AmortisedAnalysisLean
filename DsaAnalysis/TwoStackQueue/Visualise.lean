import DsaAnalysis.Visualise.Basic
import DsaAnalysis.TwoStackQueue.Basic
import DsaAnalysis.TwoStackQueue.TSQueueBanker

/-! # Pictures of the two-stack queue

The queue is drawn front to back, left to right: the out-stack with its top on the left, then
the in-stack with its top on the right. `push` adds on the right and `pop` removes on the left.
When the out-stack is empty, `pop` first moves the whole in-stack across; the moved elements
are marked. In this layout the move keeps the elements in queue order, so only the divider
between the stacks jumps.

Put the cursor on a `#html` command to see its picture.
-/

open Visualise
open ProofWidgets (Html)

instance : ToString QueueOps where
  toString
    | .push => "push"
    | .pop => "pop"

/-- A stack segment: a muted label over its cells, or over "empty". -/
private def segment (label : String) (cs : Array Cell) : Html :=
  el "div" (json% {display: "flex", flexDirection: "column", gap: "2px"})
    #[el "span" (json% {fontSize: "10px", color: $(mutedInk)}) #[.text label],
      if cs.isEmpty then
        el "span" (json% {fontSize: "11px", lineHeight: "16px", color: $(mutedInk)})
          #[.text "empty"]
      else row cs]

/-- An arrow at one end of the queue, level with the cells. -/
private def arrow (s : String) : Html :=
  el "span" (json% {fontSize: "11px", color: $(mutedInk), alignSelf: "flex-end",
    lineHeight: "16px"}) #[.text s]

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
    el "div" (json% {})
      #[el "div" (json% {display: "flex", alignItems: "flex-end", gap: "8px"})
        #[arrow "pop ←", segment "out-stack" outCells,
          el "div" (json% {width: "2px", alignSelf: "stretch", background: $(ruleInk)}),
          segment "in-stack" inCells, arrow "← push"],
        caption (#[.text s!"in {a.in_stack}, out {a.out_stack}"] ++ notes)]

-- The banker's argument: each element pays 1 into the in-stack's credit when it is pushed,
-- and that credit pays for moving it to the out-stack later.
#html banker_of_amortised_two_stack.visualise
  [.push, .push, .push, .pop, .push, .pop, .pop, .pop, .push, .push, .pop, .pop, .pop]
