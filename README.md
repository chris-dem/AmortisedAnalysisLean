# dsa-analysis

Data structures and their amortised analysis in Lean 4, on top of cslib's `TimeM`
(`.ret` = result, `.time` = cost, `TimeM.tick c` adds cost `c`).

**Idea:** aggregate, potential and banker's (coins) are all instances of one
`BoundingMethod`: each produces an `AmortisedBound`, meaning real cost ≤ sum of amortised costs.

**Design:** `DataStructure` is a class, because a type has one set of operations. The analyses
(`Aggregate`, `Potential`, `Coins`) are structures, because one data structure can have many
analyses. `BoundingMethod` is a class over those certificate types.

Below is the skeleton. It compiles; everything marked `sorry` is left to prove.

**Setup:** add the modules to `DsaAnalysis.lean`, then run `lake build`. To silence the
non-module warning, add `allowNonModules = true` under `[[lean_lib]]` in `lakefile.toml`.

## `DsaAnalysis/AmortisedComplexity/Basic.lean`

```lean
import Cslib.Algorithms.Lean.TimeM

open Cslib.Algorithms.Lean (TimeM)

/-- States `σ`, operations `Op`; a step returns the new state and its cost. -/
class DataStructure (σ : Type*) (Op : outParam Type*) where
  step : Op → σ → TimeM ℕ σ

namespace DataStructure

variable {σ Op : Type*} [DataStructure σ Op]

def run : List Op → σ → TimeM ℕ σ
  | [], s => pure s
  | op :: ops, s => do
    let s' ← step op s
    run ops s'

def cost (ops : List Op) (s : σ) : ℕ := (run ops s).time

@[simp] theorem ret_run_nil (s : σ) : (run ([] : List Op) s).ret = s := rfl
@[simp] theorem time_run_nil (s : σ) : (run ([] : List Op) s).time = 0 := rfl
@[simp] theorem ret_run_cons (op : Op) (ops : List Op) (s : σ) :
    (run (op :: ops) s).ret = (run ops (step op s).ret).ret := rfl
@[simp] theorem time_run_cons (op : Op) (ops : List Op) (s : σ) :
    (run (op :: ops) s).time = (step op s).time + (run ops (step op s).ret).time := rfl

end DataStructure

open DataStructure

/-- Valid amortised costs: from any `Start` state, real cost ≤ sum of amortised costs. -/
structure AmortisedBound (σ Op : Type*) [DataStructure σ Op] where
  Start : σ → Prop
  amort : Op → ℕ
  sound : ∀ s, Start s → ∀ ops : List Op, cost ops s ≤ (ops.map amort).sum

/-- A kind of certificate `M` that yields an amortised bound. -/
class BoundingMethod (M : Type*) (σ Op : outParam Type*) [DataStructure σ Op] where
  toBound : M → AmortisedBound σ Op

theorem BoundingMethod.cost_le_mul {M σ Op : Type*} [DataStructure σ Op] [BoundingMethod M σ Op]
    (m : M) {k : ℕ} (hk : ∀ op, (BoundingMethod.toBound m).amort op ≤ k) {s : σ}
    (hs : (BoundingMethod.toBound m).Start s) (ops : List Op) :
    cost ops s ≤ k * ops.length := sorry

/-! ## Method 1: aggregate -/

structure Aggregate (σ Op : Type*) [DataStructure σ Op] where
  Start : σ → Prop
  k : ℕ
  total_le : ∀ s, Start s → ∀ ops : List Op, cost ops s ≤ k * ops.length

instance {σ Op : Type*} [DataStructure σ Op] : BoundingMethod (Aggregate σ Op) σ Op where
  toBound A := { Start := A.Start, amort := fun _ => A.k, sound := sorry }

/-! ## Method 2: potential -/

structure Potential (σ Op : Type*) [DataStructure σ Op] where
  Inv : σ → Prop := fun _ => True
  inv_step : ∀ op s, Inv s → Inv (step op s).ret := by intros; trivial
  Φ : σ → ℕ
  amort : Op → ℕ
  step_le : ∀ op s, Inv s → (step op s).time + Φ (step op s).ret ≤ amort op + Φ s

/-- Telescoping (useful for `sound` below). -/
theorem Potential.run_le {σ Op : Type*} [DataStructure σ Op] (P : Potential σ Op)
    (ops : List Op) (s : σ) (hs : P.Inv s) :
    (run ops s).time + P.Φ (run ops s).ret ≤ (ops.map P.amort).sum + P.Φ s := sorry

instance {σ Op : Type*} [DataStructure σ Op] : BoundingMethod (Potential σ Op) σ Op where
  toBound P := { Start := fun s => P.Inv s ∧ P.Φ s = 0, amort := P.amort, sound := sorry }

/-! ## Method 3: banker's (coins) -/

structure Coins (σ Op : Type*) [DataStructure σ Op] where
  Inv : σ → Prop := fun _ => True
  inv_step : ∀ op s, Inv s → Inv (step op s).ret := by intros; trivial
  coins : σ → ℕ
  charge : Op → ℕ
  enough : ∀ op s, Inv s → (step op s).time ≤ coins s + charge op
  stored : ∀ op s, Inv s → coins (step op s).ret ≤ coins s + charge op - (step op s).time

def Coins.toPotential {σ Op : Type*} [DataStructure σ Op] (B : Coins σ Op) : Potential σ Op where
  Inv := B.Inv
  inv_step := B.inv_step
  Φ := B.coins
  amort := B.charge
  step_le := sorry

instance {σ Op : Type*} [DataStructure σ Op] : BoundingMethod (Coins σ Op) σ Op where
  toBound B := BoundingMethod.toBound B.toPotential
```

## `DsaAnalysis/DynamicArray/Amortised.lean`

```lean
import DsaAnalysis.AmortisedComplexity.Basic

open Cslib.Algorithms.Lean (TimeM)
open DataStructure

structure DynArray where
  capacity : ℕ
  size : ℕ
  size_le : size ≤ capacity
  cap_pos : 0 < capacity

inductive ArrOp
  | push

def DynArray.empty (c : ℕ) : DynArray := ⟨c + 1, 0, by omega, by omega⟩

/-- Costs `1`, or `3 * capacity + 1` when full (then the capacity doubles). -/
def DynArray.push (a : DynArray) : TimeM ℕ DynArray :=
  have := a.size_le
  have := a.cap_pos
  if h : a.capacity ≤ a.size then do
    TimeM.tick (3 * a.capacity + 1)
    return ⟨2 * a.capacity, a.size + 1, by omega, by omega⟩
  else do
    TimeM.tick 1
    return ⟨a.capacity, a.size + 1, by omega, a.cap_pos⟩

instance : DataStructure DynArray ArrOp where
  step _ a := a.push

def DynArray.aggregate : Aggregate DynArray ArrOp where
  Start := sorry
  k := sorry
  total_le := sorry

def DynArray.potential : Potential DynArray ArrOp where
  Φ := sorry
  amort := sorry
  step_le := sorry

def DynArray.coins : Coins DynArray ArrOp where
  coins := sorry
  charge := sorry
  enough := sorry
  stored := sorry

/-- Goal: any method certifying `≤ 7` per push gives `7n` for `n` pushes. -/
theorem DynArray.cost_le_of_method {M : Type*} [BoundingMethod M DynArray ArrOp] (m : M)
    (h7 : ∀ op, (BoundingMethod.toBound m).amort op ≤ 7)
    (hstart : ∀ c, (BoundingMethod.toBound m).Start (DynArray.empty c)) (c n : ℕ) :
    cost (List.replicate n ArrOp.push) (DynArray.empty c) ≤ 7 * n := sorry
```

## Tips

- `simp [DynArray.push, h]` computes a push once you know whether it's full (`h`).
- `omega` handles the ℕ arithmetic, including truncated subtraction.
- `amort` is a fixed number per operation. Bounds like `O(log n)` would need `amort : Op → σ → ℕ`.

# Nice to have

**Build on cslib: a state-only view plus a time view, with an initial state.** Base the data
structure on cslib's deterministic automaton `Automata.DA`, which is `FLTS` (`tr`) plus `start`,
and add a cost per step. The state-only view *is* cslib's, so `mtr`, its lemmas and `toLTS`
(traces, simulation, bisimulation) apply directly. The `TimeM` view is derived, and `runM_ret`
ties the two together. Keep time out of the state: otherwise states differing only in elapsed
time would count as different states, and traces/simulation would compare clocks, not data.

With a fixed `start`, the analyses can drop their `Start` predicate and just require
`Φ D.start = 0` (or `coins D.start = 0`). Type-checked.

```lean
import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM

open Cslib
open Cslib.Algorithms.Lean (TimeM)

/-- A data structure: cslib's deterministic automaton (`tr` + `start`), plus a cost per step. -/
structure DataStructure (σ Op : Type*) extends Automata.DA σ Op where
  cost : σ → Op → ℕ

namespace DataStructure
variable {σ Op : Type*} (D : DataStructure σ Op)

/-- Time-wise view of one step. -/
def stepM (op : Op) (s : σ) : TimeM ℕ σ := ⟨D.tr s op, D.cost s op⟩

/-- Time-wise view of a run. -/
def runM : List Op → σ → TimeM ℕ σ
  | [], s => pure s
  | op :: ops, s => do
    let s' ← D.stepM op s
    runM ops s'

/-- Total cost of `ops`, starting from the initial state. -/
def totalCost (ops : List Op) : ℕ := (D.runM ops D.start).time

/-- The two views agree: the time-wise run ends where the state-only run ends. -/
theorem runM_ret (ops : List Op) (s : σ) : (D.runM ops s).ret = D.mtr s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih (D.tr s op)

/-- The relational view: cslib's LTS theorems apply. -/
example (ops : List Op) : D.toLTS.MTr D.start ops (D.mtr D.start ops) := FLTS.toLTS_mtr.mpr rfl

end DataStructure

/-! Example: the dynamic array, starting with capacity `c + 1`. -/

structure DynArray where
  capacity : ℕ
  size : ℕ

inductive ArrOp | push

def dynArray (c : ℕ) : DataStructure DynArray ArrOp where
  start := ⟨c + 1, 0⟩
  tr a _ := if a.capacity ≤ a.size then ⟨2 * a.capacity, a.size + 1⟩ else ⟨a.capacity, a.size + 1⟩
  cost a _ := if a.capacity ≤ a.size then 3 * a.capacity + 1 else 1

#eval (dynArray 0).totalCost (List.replicate 9 .push)   -- 54
```

This `DynArray` has no `size ≤ capacity` proof fields. That fact becomes an `Inv` you prove
from `start` instead.
# AmortisedAnalysisLean
