import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic
import DsaAnalysis.AmortisedComplexity.Basic

open DataStructure

inductive QueueOps where
  | push 
  | pop 

structure TwoStackQueue where
  in_stack: ℕ
  out_stack: ℕ

def TSQueue: DataStructure TwoStackQueue QueueOps where
  start := ⟨0, 0⟩ 
  size q :=  q.in_stack + q.out_stack
  cost ops arr := match ops with
    | .push => 1
    | .pop => if arr.out_stack == 0 then
        arr.in_stack + 1
      else 
        1

  tr arr ops := match ops with
    | .push => ⟨arr.in_stack + 1, arr.out_stack⟩ 
    | .pop => if arr.out_stack == 0 then
        ⟨0, arr.in_stack -1⟩ 
      else 
        ⟨arr.in_stack, arr.out_stack -1⟩ 
