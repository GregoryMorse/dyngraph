module
public import PaperCertificatePeakRecord

@[expose] public section

/-! D4: every node write in the actual grouped recording and resumed
search is covered. Recording only grows presence; its peak is at return.
No final tree, visit budget or bound on the number of events is assumed. -/
namespace DynamicLexBFS.PaperCertificatePeakGrow
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic

theorem pop (state : CertificateMachine.State Nat) (source v time : Nat) (bound : CertificateRecord.StoreBound state.certificate) :
    Growth (observe state.certificate) (observe (CertificateMachinePop.pop state source v time).1.certificate) ∧
      Below (PaperCertificatePeakProgram.pop state source v time) (observe (CertificateMachinePop.pop state source v time).1.certificate) := by
  let target:=(state.cellNode source).getD 0
  let flag:=IndexedCells.emptyCell (IndexedFront.pop state.partition).2.1.members source
  change Growth (observe state.certificate) (observe (CertificatePop.record state.certificate target source v time flag).1) ∧
    Below (PaperCertificatePeakProgram.pop state source v time) (observe (CertificatePop.record state.certificate target source v time flag).1)
  cases found : flag with
  | false =>
    simpa only [PaperCertificatePeakProgram.pop,CertificatePop.record,found,flag,target,Bool.false_eq_true,ite_false] using
      PaperCertificatePeakRecord.fork_growth state.certificate target (.pop v) time (.done v time) (.cell source) bound
  | true =>
    simpa only [PaperCertificatePeakProgram.pop,CertificatePop.record,found,flag,target,ite_true,CertificateRecord.finishLeaf] using
      PaperCertificatePeakRecord.replace_growth state.certificate target (.done v time) bound

theorem split (state : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat)
    (bound : CertificateRecord.StoreBound state.certificate) :
    Growth (observe state.certificate) (observe (CertificateMachine.split state source hits pivot time).1.certificate) ∧
      Below (PaperCertificatePeakProgram.split state source pivot time) (observe (CertificateMachine.split state source hits pivot time).1.certificate) := by
  exact PaperCertificatePeakRecord.fork_growth state.certificate ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source) bound

theorem groups (rows : List (Nat × List Nat)) (pivot time : Nat) (state : CertificateMachine.State Nat)
    (bound : CertificateRecord.StoreBound state.certificate) :
    Growth (observe state.certificate) (observe (CertificateSweep.loop rows pivot time state).1.certificate) ∧
      Below (PaperCertificatePeakProgram.groups rows pivot time state) (observe (CertificateSweep.loop rows pivot time state).1.certificate) := by
  induction rows generalizing state with
  | nil => exact ⟨growth_refl _ bound,below_single _ bound⟩
  | cons row rest ih =>
    rcases row with ⟨source,hits⟩
    let next:=(CertificateMachine.split state source hits pivot time).1
    have first:=split state source hits pivot time bound
    have tail:=ih next first.1.bounded
    refine ⟨growth_trans _ _ _ first.1 tail.1,?_⟩
    exact below_append _ _ _ (below_extend _ _ _ first.2 tail.1) tail.2

theorem refine (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat)
    (bound : CertificateRecord.StoreBound state.certificate) :
    Growth (observe state.certificate) (observe (CertificateSweep.refine state neighbors pivot time).1.certificate) ∧
      Below (PaperCertificatePeakProgram.refine state neighbors pivot time) (observe (CertificateSweep.refine state neighbors pivot time).1.certificate) := by
  exact groups (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state bound

theorem advance (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat)
    (bound : CertificateRecord.StoreBound state.base.certificate) :
    Growth (observe state.base.certificate) (observe (LeafMachine.advance succ state source v time).1.base.certificate) ∧
      Below (PaperCertificatePeakProgram.advance succ state source v time) (observe (LeafMachine.advance succ state source v time).1.base.certificate) := by
  have first:=pop state.base source v time bound
  have tail:=refine (CertificateMachinePop.pop state.base source v time).1 (succ v) v time first.1.bounded
  exact ⟨growth_trans _ _ _ first.1 tail.1,below_append _ _ _ (below_extend _ _ _ first.2 tail.1) tail.2⟩

theorem finish (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat)
    (bound : CertificateRecord.StoreBound state.base.certificate) :
    Growth (observe state.base.certificate) (observe (LeafCompletion.finish succ pred r fuel time state).state.base.certificate) ∧
      Below (PaperCertificatePeakProgram.finish succ pred r fuel time state)
        (observe (LeafCompletion.finish succ pred r fuel time state).state.base.certificate) := by
  induction fuel generalizing time state with
  | zero => exact ⟨growth_refl _ bound,below_single _ bound⟩
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simpa only [LeafCompletion.finish,PaperCertificatePeakProgram.finish,front] using
        And.intro (growth_refl (observe state.base.certificate) bound) (below_single (observe state.base.certificate) bound)
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases reached : (IndexedReach.test pred r state.visited v).1=true
      · have first:=advance succ state source v time bound
        have tail:=ih (time+1) (LeafMachine.advance succ state source v time).1 first.1.bounded
        simp only [LeafCompletion.finish,PaperCertificatePeakProgram.finish,front,ite_eq_left reached]
        exact ⟨growth_trans _ _ _ first.1 tail.1,below_append _ _ _ (below_extend _ _ _ first.2 tail.1) tail.2⟩
      · simpa only [LeafCompletion.finish,PaperCertificatePeakProgram.finish,front,ite_eq_right reached] using
          And.intro (growth_refl (observe state.base.certificate) bound) (below_single (observe state.base.certificate) bound)

end DynamicLexBFS.PaperCertificatePeakGrow
