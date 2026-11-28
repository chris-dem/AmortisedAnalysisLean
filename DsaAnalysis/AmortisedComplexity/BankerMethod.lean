import DsaAnalysis.AmortisedComplexity.PotentialMethod

open DataStructure
open Cslib
open Cslib.Algorithms.Lean (TimeM)

/-! # The banker's method

Amortised analysis by storing credit in a `DataStructure`. Each operation is charged a fixed
amount, `charge`. That charge, plus the credit already stored, must pay for the step (`enough`).
Whatever is left over stays stored for later steps (`stored`). Credit can never go negative,
because it is a natural number.

The stored credit is a potential function, so a `BankerMethod` turns into a `PotentialMethod`
(`toPotentialMethod`), and the bound comes from the potential method.

The subtraction in `stored` is safe: `enough` says the amount subtracted is never more than
`credit s + charge`, so nothing is rounded down in `ℕ`.

## References

* CMU 15-451 (Spring 2025), *Lecture 7: Amortized Analysis*,
  <https://www.cs.cmu.edu/~15451-s25/notes/lecture07.pdf>
  - §2 "The Bankers Method", pp. 4–5: an operation may pay extra credit to store in the data
    structure, and a later operation may use it; "we must never spend credit that doesn't exist".
    The doubling array is charged 3 per append.
  - §3 "The Potential Method", p. 6: paying credit corresponds to raising the potential, so
    "the potential method is indeed a generalization of the bankers method".
* J. Erickson, *Algorithms*, Lecture 14: Amortized Analysis (Illinois CS 473, Fall 2013),
  <https://courses.grainger.illinois.edu/cs473/fa2013/notes/14-amortize.pdf>
  - §14.2.2 "Taxation", p. 2: the accounting (taxation) method; part of each tax "is stored
    away as credit", and "we always have enough credit saved up to pay for the next INCREMENT".
-/

structure BankerMethod {σ Op : Type*} (D : DataStructure σ Op) where
  /-- Credit stored in the data structure. -/
  credit : σ → ℕ
  /-- The amount each operation is charged (its amortised cost). -/
  amort : Op → ℕ → ℕ
  credit_null : credit D.start = 0
  /-- The amort plus the stored credit pays for the step. -/
  enough : ∀ {s : σ} (op : Op), D.ReachableState s →
    D.cost op s ≤ credit s + amort op (D.size s)
  /-- At most what is left over stays stored. -/
  stored : ∀ {s : σ} (op : Op), D.ReachableState s →
    credit (D.tr s op) ≤ credit s + amort op (D.size s) - D.cost op s

variable {σ Op : Type*} {D : DataStructure σ Op} (B : BankerMethod D)

namespace BankerMethod

/-- A banker's argument is a potential argument, with the stored credit as the potential. -/
def toPotentialMethod : PotentialMethod D where
  φ := B.credit
  amort := B.amort
  φ_null := B.credit_null
  amort_cons op hs := by
    have := B.enough op hs
    have := B.stored op hs
    omega

theorem banker_method_bound (ops : List Op) :
    D.totalCost ops ≤ aggregateRun D B.amort D.start ops 0 :=
  B.toPotentialMethod.potenial_method_bound ops

instance : AmortisedAnalysisMethod (BankerMethod D) D where
  bound B := B.amort
  rt_bound B := ⟨1, fun ops => by simpa using B.banker_method_bound ops⟩

end BankerMethod
