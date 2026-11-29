import DsaAnalysis.Visualise.Basic
import DsaAnalysis.Visualise.Goal
import DsaAnalysis.DynamicArray.Basic

/-! # Pictures of the dynamic array

The array is drawn as a row of `capacity` cells, the first `size` of them full. A step that
resizes marks the copied elements; `add` marks the new element and `delete` the removed one.

Put the cursor on a `#html` command to see its picture. `PotentialDynArray.lean` has a picture
of the potential argument.

In a proof, `dynamicArrayPresenter` draws the arrays in the goal (see `Visualise/Goal.lean`).
-/

open Visualise
open ProofWidgets (Html)
open Lean.Meta (MetaM)

instance : ToString ArrayOps where
  toString
    | .add => "add"
    | .delete => "delete"
    | .other => "other"

instance : Drawable DynamicArray where
  drawStep b a :=
    let resized := b.capacity < a.capacity
    let cell (i : ℕ) : Cell :=
      if i < a.size then
        if b.size ≤ i then .added else if resized then .moved else .full
      else if i < b.size then .removed
      else .empty
    let notes : Array Html :=
      (if resized then
        #[key .moved s!"copied {b.size} into a new array of capacity {a.capacity}"] else #[]) ++
      (if b.size < a.size then #[key .added s!"added at index {b.size}"] else #[]) ++
      (if a.size < b.size then #[key .removed s!"removed from index {a.size}"] else #[])
    el "div" (json% {}) #[row ((Array.range a.capacity).map cell),
      caption (#[.text s!"size {a.size}, capacity {a.capacity}"] ++ notes)]

/-- An array in a goal picture: the full part, then the free part unless the array is known
to be full. -/
private def drawArray (size cap : Field) : MetaM Html := do
  let full ← knownLe cap size
  let free ← cap.sub size
  return el "div" (json% {})
    #[cells (run size .full ++ if full then #[] else run free .empty),
      caption (#[labelled "capacity" cap] ++ if full then #[.text "full"] else #[])]

/-- Draws arrays in goals. A step is recognised from how the fields change: `add` makes `size`
one bigger, and resizes if `capacity` changes too; `delete` makes it one smaller. -/
@[expr_presenter]
def dynamicArrayPresenter : ProofWidgets.ExprPresenter :=
  statePresenter "Dynamic array" ``DynamicArray {
    draw := fun fs => do
      let #[size, cap] := fs | throwError "expected the fields size and capacity"
      drawArray size cap
    drawStep := fun b a => do
      let #[s0, c0] := b | throwError "expected the fields size and capacity"
      let #[s1, c1] := a | throwError "expected the fields size and capacity"
      let resized := (← offset? c1 c0) != some 0
      match ← offset? s1 s0 with
      | some 1 =>
        let free ← c1.sub s1
        return el "div" (json% {})
          #[cells (run s0 (if resized then .moved else .full) ++ #[Cell.added.toHtml] ++
              run free .empty),
            caption (#[labelled "capacity" c1] ++
              (if resized then
                #[keyWith .moved #[.text "copied ", s0.code, .text " into a new array"]]
              else #[]) ++ #[key .added "added at the end"])]
      | some (-1) =>
        let free ← c1.sub s0
        return el "div" (json% {})
          #[cells (run s1 .full ++ #[Cell.removed.toHtml] ++ run free .empty),
            caption #[labelled "capacity" c1, key .removed "removed the last element"]]
      | some 0 =>
        if resized then drawArray s1 c1 else
          return el "div" (json% {}) #[← drawArray s1 c1, caption #[.text "unchanged"]]
      | _ => drawArray s1 c1 }

-- Nine appends to an array of capacity 1. It resizes at sizes 1, 2, 4 and 8, and each resize
-- costs more than the last.
#html (DynArray 1).visualise (List.replicate 9 .add)
