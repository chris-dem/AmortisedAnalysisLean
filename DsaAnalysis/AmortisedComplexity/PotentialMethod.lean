import DsaAnalysis.AmortisedComplexity.Basic

open DataStructure
open Cslib
open Cslib.Algorithms.Lean (TimeM)

/-! # The potential method

Amortised analysis with a potential function `φ` on the states of a `DataStructure`.

The sources define the amortised cost of a step with `=`, as `actual + Φ(after) − Φ(before)`,
and then prove a bound `≤` on it. `PotentialMethod.amort_cons` states that bound directly,
rearranged so that nothing is subtracted in `ℕ`.

## References

* CMU 15-451 (Spring 2025), *Lecture 7: Amortized Analysis*,
  <https://www.cs.cmu.edu/~15451-s25/notes/lecture07.pdf>
  - §3 "The Potential Method", p. 6: definition `aᵢ = cᵢ + Φ(Sᵢ) − Φ(Sᵢ₋₁)`, and the theorem
    "if Φ(S₀) ≤ Φ(Sₘ) then Σ cᵢ ≤ Σ aᵢ".
  - §4 "Lists Revisited", pp. 7–8: the doubling array, with `Φ = 2(n − c/2)` and amortised
    cost 3 per append. The potential is scaled by 2, which plays the role of a constant `c`.
* J. Erickson, *Algorithms*, Lecture 14: Amortized Analysis (Illinois CS 473, Fall 2013),
  <https://courses.grainger.illinois.edu/cs473/fa2013/notes/14-amortize.pdf>
  - §14.2.4 "Potential", p. 4: definition `aᵢ = cᵢ + Φᵢ − Φᵢ₋₁`; Φ is valid if `Φᵢ − Φ₀ ≥ 0`.
  - §14.3, p. 5: double-binary counter, stated as the bound `aᵢ ≤ 2`.
* Wikipedia, *Potential method*, §"Definition of amortized time",
  <https://en.wikipedia.org/wiki/Potential_method#Definition_of_amortized_time>
  - Amortised time `T_actual + C·(Φ(after) − Φ(before))`, with `C` a non-negative constant
    that stays fixed for the whole analysis.
-/

/-! ### Facts about `aggregateRun` -/

section aggregateRun
variable {σ Op : Type*} (D : DataStructure σ Op) (amort : Op → ℕ → ℕ)

/-- The accumulator just adds on: `aggregateRun` from `acc` is `acc` plus the run from `0`. -/
theorem aggregateRun_acc (s : σ) (ops : List Op) (acc : ℕ) :
    aggregateRun D amort s ops acc = acc + aggregateRun D amort s ops 0 := by
  induction ops generalizing s acc with
  | nil => rfl
  | cons op ops ih =>
    simp only [aggregateRun]
    rw [ih _ (acc + _), ih _ (0 + _)]
    omega

end aggregateRun

structure PotentialMethod {σ Op : Type*} (D : DataStructure σ Op) where
  φ : σ → ℕ
  amort : Op → ℕ → ℕ
  φ_null : φ D.start = 0
  amort_cons : ∀ {s : σ} (op : Op), D.ReachableState s →
    D.cost op s + φ (D.tr s op) ≤ amort op (D.size s) + φ s

variable {σ Op : Type*} {D : DataStructure σ Op} (P : PotentialMethod D)

namespace PotentialMethod

/-- From any reachable state: actual cost + final potential ≤ amortised cost + initial potential. -/
theorem potenial_method_bound_help {s : σ} (hs : D.ReachableState s) (ops : List Op) :
    (D.runM' ops s).time + P.φ (D.runM' ops s).ret ≤ aggregateRun D P.amort s ops 0 + P.φ s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    have := ih (reachable_tr D hs op)
    have := P.amort_cons op hs
    simp only [runM', stepM, TimeM.time_bind, TimeM.ret_bind, aggregateRun]
    rw [aggregateRun_acc]
    omega

theorem potenial_method_bound (ops : List Op) :
    D.totalCost ops ≤ aggregateRun D P.amort D.start ops 0 := by
  have := P.potenial_method_bound_help (s := D.start) ⟨[], rfl⟩ ops
  rw [P.φ_null] at this
  simp only [totalCost, runM]
  omega

instance : AmortisedAnalysisMethod (PotentialMethod D) D where
  bound P := P.amort
  rt_bound P := ⟨1, fun ops => by simpa using P.potenial_method_bound ops⟩

end PotentialMethod
