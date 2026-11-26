module
public import PaperStoredSearchWord

@[expose] public section

set_option maxRecDepth 2048

/-! Full stored continuation correctness and retained-seed expectation for
the SAME execution. Incoming materialization, the failed final test and all
four returned banks are included. Graph invariants derive the work budget. -/
namespace DynamicLexBFS.PaperStoredSearchMean
open History Completion IndexedCost PaperBankProgram PaperStoredSearchRead PaperStoredSearchWork

def envelope (graph : PaperGraphIndex.State Nat) (V seen : List Nat) :=
  (remaining V seen).length+
    mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V seen)+
    mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (remaining V seen)+1

theorem correct_mean {width : Nat} (bits r fuel time : Nat) (E : Nat → Nat → Bool)
    (V seen : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (ready : Ready E r V seen h) (logical : LeafMachine.Model state seen h) (hg : PaperGraphIndex.Model E graph)
    (closed : Closed E V) (enough : (remaining V seen).length≤fuel)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors) (hm : Post bits records state graph)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+envelope graph V seen<2^bits)
    (hn : state.base.certificate.next+2*envelope graph V seen+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+envelope graph V seen+1))
    (room : Room width records (8192*envelope graph V seen)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := LeafCompletion.finish succ pred r fuel time state
    let program := PaperStoredSearchWord.finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
    let view := meaning program records cursors
    Execution.Valid E r seen time source.suffix h ∧
    Ready E r V (seen++source.suffix) (History.run E time source.suffix h) ∧
    Terminal E r (seen++source.suffix) (History.run E time source.suffix h) ∧
    (∀ v,Reachable E r v ↔ v∈seen++source.suffix) ∧
    LeafMachine.Model source.state (seen++source.suffix) (History.run E time source.suffix h) ∧
    Post bits view.records source.state graph ∧
    (∀ seed,Models seed (run seed program (old seed)).value.2 view.records view.cursors ∧
      (run seed program (old seed)).value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
    (∀ bank,(view.records bank).length≤(records bank).length+8192*envelope graph V seen) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed program (old seed)))≤
      4294967296*envelope graph V seen*PaperAffineHash.samples width := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let source := LeafCompletion.finish succ pred r fuel time state
  let program := PaperStoredSearchWord.finish width bits r (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
  let view := meaning program records cursors
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨outRows,outModel,_⟩ := hg.1
  obtain ⟨inRows,inModel,_⟩ := hg.2
  have budget : work succ pred r fuel time state≤envelope graph V seen := by
    have b := PaperStoredSearchWork.bound E succ pred r V seen fuel time h state inputs.1 inputs.2.1 inputs.2.2 ready logical
    rw [PaperStoredSearchWork.mass_formula] at b
    change work succ pred r fuel time state≤(remaining V seen).length+
      mass (fun v => (succ v).length) (remaining V seen)+
      mass (fun v => (pred v).length) (remaining V seen)+1
    omega
  have timeRoom : time+work succ pred r fuel time state<2^bits := by omega
  have nodeRoom : state.base.certificate.next+2*work succ pred r fuel time state+4<2^bits := by omega
  have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+work succ pred r fuel time state+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) hs
  have words := PaperStoredSearchWord.finish_correct bits r fuel time records cursors state graph outRows inRows hm hout hin outModel inModel
    hw hsize labels timeRoom nodeRoom slotRoom
  have execution := PaperBankProgram.correct_mean (by omega : 2≤width) program old records cursors hold (by
    intro bank
    have b:=room bank
    have c : view.calls≤8192*work succ pred r fuel time state := words.2.2.2
    change (records bank).length+view.calls<_
    omega)
  have sourceCorrect := LeafCompletion.finish_correct_cost E succ pred r V seen time fuel h state
    inputs.1 inputs.2.1 inputs.2.2 closed ready logical enough
  refine ⟨sourceCorrect.1,sourceCorrect.2.1,sourceCorrect.2.2.1,sourceCorrect.2.2.2.1,sourceCorrect.2.2.2.2.1,
    words.1,?_,?_,?_⟩
  · intro seed
    exact ⟨(execution.1 seed).1,(execution.1 seed).2.trans words.2.1⟩
  · intro bank
    have a : (view.records bank).length≤(records bank).length+view.calls := execution.2.1 bank
    have c : view.calls≤8192*work succ pred r fuel time state := words.2.2.2
    change (view.records bank).length≤(records bank).length+8192*envelope graph V seen
    omega
  · have positive := PaperStoredSearchWork.positive succ pred r fuel time state
    have allowance : view.words+262144*(view.calls+1)≤4294967296*envelope graph V seen := by
      have a : view.words≤16777216*work succ pred r fuel time state := words.2.2.1
      have b : view.calls≤8192*work succ pred r fuel time state := words.2.2.2
      omega
    exact Nat.le_trans execution.2.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) allowance)

end DynamicLexBFS.PaperStoredSearchMean
