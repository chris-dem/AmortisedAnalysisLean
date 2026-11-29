import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic
import DsaAnalysis.AmortisedComplexity.Basic
import DsaAnalysis.AmortisedComplexity.PotentialMethod
import DsaAnalysis.DynamicArray.Basic
import DsaAnalysis.DynamicArray.Visualise

open DataStructure PotentialMethod ArrayOps
open Cslib.Algorithms.Lean (TimeM)

-- Draw the arrays in each goal in the infoview; shift-click a subterm to draw it.
show_panel_widgets [local ProofWidgets.GoalTypePanel, local ProofWidgets.SelectionPanel]

/-- Potential `3 * (2 * size - capacity)`. The factor `3` matches the resize cost
`3 * capacity + 1`: a resize happens when `size = capacity`, so the potential is then
`3 * capacity`, and it drops to `6` afterwards, which pays for the copy. A non-resizing `add`
raises the potential by at most `6`, so every `add` has amortised cost `7`. -/
def potential_of_amortised (c : ℕ) [NeZero c] : PotentialMethod (DynArray c) where
  φ arr := 3 * (2 * arr.size - arr.capacity)
  φ_null := by simp [DynArray]
  amort op _ := match op with
    | .add => 7
    | .delete => 1
    | .other => 1
  amort_cons := by
    intro arr op _
    have := arr.valid
    cases op <;> simp only [DynArray] <;> (try split_ifs) <;> (try dsimp only) <;> omega



/-- What the `AmortisedAnalysisMethod` instance gives you once the fields are filled in. -/
example (c : ℕ) [NeZero c] : ∃ k, ∀ ops, (DynArray c).totalCost ops ≤
    k * aggregateRun (DynArray c) (potential_of_amortised c).amort (DynArray c).start ops 0 :=
  AmortisedAnalysisMethod.rt_bound (potential_of_amortised c)

-- The potential `3 * (2 * size - capacity)` on a mixed run. The potential builds up between
-- resizes and pays for each one, so the total amortised cost stays above the total cost.
#html (potential_of_amortised 1).visualise
  [.add, .add, .add, .add, .delete, .add, .add, .other, .add, .add, .add, .add, .add, .add]
