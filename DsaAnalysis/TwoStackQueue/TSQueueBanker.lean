import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic
import DsaAnalysis.TwoStackQueue.Basic
import DsaAnalysis.AmortisedComplexity.Basic
import DsaAnalysis.AmortisedComplexity.BankerMethod

open DataStructure TSQueue
open DataStructure BankerMethod QueueOps
open Cslib
open Cslib.Algorithms.Lean (TimeM)


def banker_of_amortised_two_stack: BankerMethod (TSQueue) where
  credit arr := arr.in_stack
  credit_null := by rfl
  amort ops _ :=  match ops with
    | .push => 2
    | .pop => 1
  enough op hr := by
    rename_i s
    cases op with
      | push => 
        simp only [TSQueue]
        omega
      | pop =>
        simp only [TSQueue]
        split_ifs  <;> simp
  stored op hr :=  by
    rename_i s
    cases op with
      | push => 
        simp only [TSQueue]
        omega
      | pop =>
        simp only [TSQueue]
        split_ifs  <;> simp

/-- What the `AmortisedAnalysisMethod` instance gives you once the fields are filled in. -/
example : ∃ k, ∀ ops, TSQueue.totalCost ops ≤
    k * aggregateRun TSQueue (banker_of_amortised_two_stack).amort TSQueue.start ops 0 :=
  AmortisedAnalysisMethod.rt_bound (banker_of_amortised_two_stack)

