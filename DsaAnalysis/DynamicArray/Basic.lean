import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic
import DsaAnalysis.AmortisedComplexity.Basic

open DataStructure
open Cslib
open Cslib.Algorithms.Lean (TimeM)


inductive ArrayOps where
  | add 
  | delete 
  | other 

structure DynamicArray where
  size: ℕ
  capacity: ℕ
  valid: capacity > 0 ∧ size ≤ capacity 

def DynArray (c: ℕ) [NeZero c]: DataStructure DynamicArray ArrayOps where
  start := ⟨0,c , by have := NeZero.ne c; omega⟩ 
  size := DynamicArray.size
  cost ops arr := match ops with
    | .add => if arr.size ≥ arr.capacity then 3 * arr.capacity + 1 else 1
    | .other => 1
    | .delete => 1

  tr arr ops := match ops with
    | .add => if h: arr.size ≥ arr.capacity then 
        ⟨arr.size + 1,  2 * arr.capacity, by have := arr.valid; omega⟩ 
      else 
        ⟨arr.size + 1,  arr.capacity, by have := arr.valid; omega⟩ 
    | .delete => 
        ⟨arr.size - 1, arr.capacity, by have := arr.valid; omega⟩ 
    | .other => arr
        
