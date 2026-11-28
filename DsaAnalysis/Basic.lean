import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM

open Cslib
open Cslib.Algorithms.Lean (TimeM)


/-- A datastructure: states `s`, a start state, and operations `Op`, each
of which transforms the state state and is charnde a cost through `TimeM`. -/
structure DataStructure (σ Op: Type*) extends Automata.DA σ Op where
  cost : Op → σ → ℕ
  size : σ → ℕ

namespace DataStructure

variable {Op σ: Type*}  (D: DataStructure σ Op)

/-- Time-wise view of one step -/
def stepM (op: Op) (s : σ) : TimeM ℕ σ  := ⟨D.tr s op, D.cost op s⟩

/-- Perform a sequence of operations, adding up their costs -/
@[grind, simp] def runM' : List Op → σ → TimeM ℕ σ
  | [], s => pure s 
  | op :: ops, s => do
      let s' ←  D.stepM op s
      runM' ops s'


@[grind, simp] def runM  (ops: List Op) : TimeM ℕ σ := runM' D ops D.start

/-- Total cost of `ops`, starting from the initial state. -/
def totalCost (ops : List Op) : ℕ := (D.runM ops).time

/-- The two views agree: the time-wise run ends where the state-only run ends. -/
theorem runM'_ret (ops : List Op) (s : σ) : (D.runM' ops s).ret = D.mtr s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih (D.tr s op)


theorem runM'_cons_ret (ops : List Op) (s : σ) (op : Op): (D.runM' ops (D.tr s op)).ret = 
  (D.runM' (op::ops) s).ret := by
    simp [stepM, runM'_ret] 

theorem runM'_cons_time (ops : List Op) (s : σ) (op : Op): 
    (D.runM' ops (D.tr s op)).time + (D.stepM op s).time = (D.runM' (op::ops) s).time := by
      simp [stepM] 
      ring_nf

def ReachableState (s : σ): Prop := ∃ ops, D.mtr D.start ops = s
def ReachableStates := {s // ReachableState (D := D) s}
theorem reachable_tr (D : DataStructure σ Op) {s : σ} (h : D.ReachableState s) (op : Op) :
    D.ReachableState (D.tr s op) := by
      unfold ReachableState at *
      obtain ⟨ops, hp⟩ :=h
      refine ⟨ops ++ [op], ?_⟩ 
      rw [FLTS.mtr_concat_eq, hp]

theorem reachable_mtr (D : DataStructure σ Op) {s : σ} (h : D.ReachableState s) 
    (ops : List Op) :
    D.ReachableState (D.mtr s ops) := by
      unfold ReachableState at *
      obtain ⟨opq, hp⟩ :=h
      refine ⟨opq ++ ops, ?_⟩ 
      rw [FLTS.mtr_append_eq, hp]


end DataStructure

