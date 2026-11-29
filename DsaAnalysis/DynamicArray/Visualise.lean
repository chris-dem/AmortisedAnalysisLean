import DsaAnalysis.Visualise.Basic
import DsaAnalysis.DynamicArray.Basic
import DsaAnalysis.DynamicArray.PotentialDynArray

/-! # Pictures of the dynamic array

The array is drawn as a row of `capacity` cells, the first `size` of them full. A step that
resizes marks the copied elements; `add` marks the new element and `delete` the removed one.

Put the cursor on a `#html` command to see its picture.
-/

open Visualise
open ProofWidgets (Html)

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

-- Nine appends to an array of capacity 1. It resizes at sizes 1, 2, 4 and 8, and each resize
-- costs more than the last.
#html (DynArray 1).visualise (List.replicate 9 .add)

-- The potential `3 * (2 * size - capacity)` on a mixed run. The potential builds up between
-- resizes and pays for each one, so the total amortised cost stays above the total cost.
#html (potential_of_amortised 1).visualise
  [.add, .add, .add, .add, .delete, .add, .add, .other, .add, .add, .add, .add, .add, .add]
