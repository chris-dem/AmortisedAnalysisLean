import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import DsaAnalysis.Basic
import Cslib.Algorithms.Lean.TimeM

open DataStructure
open Cslib
open Cslib.Algorithms.Lean (TimeM)

variable {σ Op:Type*} (D: DataStructure σ Op)

/-- Need to consider how to deal with current structure -/

@[grind, simp] def aggregateRun (amort : Op → ℕ → ℕ): σ  → List Op → ℕ → ℕ 
    | _, [], acc => acc
    | s, (h :: t), acc => aggregateRun amort (D.tr s h) t (acc + amort h (D.size s))

@[simp, grind =]  theorem aggregate_bound_nil (bound: Op →  ℕ → ℕ) (acc: ℕ) (s: σ): 
  aggregateRun D bound s [] acc = acc := by rfl


/-- Aggregate: any run from `start` costs `O(Σ amort op_i (size_i))`.
May want to look if I want to include c or not but I think for now it should be fine
-/
class AmortisedAnalysisMethod {σ Op : Type*} (T : Type*) (D : outParam (DataStructure σ Op)) where
  /-- The amortised cost per operation that a witness `t : T` certifies. -/
  bound : T → Op → ℕ → ℕ
  rt_bound : ∀ t : T, ∃ c, ∀ ops, D.totalCost ops ≤ c * aggregateRun D (bound t) D.start ops 0

