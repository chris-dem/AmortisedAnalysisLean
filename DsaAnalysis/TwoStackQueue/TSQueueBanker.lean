import Cslib.Computability.Automata.DA.Basic
import Cslib.Foundations.Semantics.FLTS.Basic
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Algorithms.Lean.TimeM
import DsaAnalysis.Basic
import DsaAnalysis.TwoStackQueue.Basic
import DsaAnalysis.TwoStackQueue.Visualise
import DsaAnalysis.AmortisedComplexity.Basic
import DsaAnalysis.AmortisedComplexity.BankerMethod

open DataStructure TSQueue
open DataStructure BankerMethod QueueOps
open Cslib
open Cslib.Algorithms.Lean (TimeM)

-- Draw the queues in each goal in the infoview; shift-click a subterm to draw it.
show_panel_widgets [local ProofWidgets.GoalTypePanel, local ProofWidgets.SelectionPanel]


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

-- The banker's argument: each element pays 1 into the in-stack's credit when it is pushed,
-- and that credit pays for moving it to the out-stack later.
#html banker_of_amortised_two_stack.visualise
  [.push, .push, .push, .pop, .push, .pop, .pop, .pop, .push, .push, .pop, .pop, .pop]
