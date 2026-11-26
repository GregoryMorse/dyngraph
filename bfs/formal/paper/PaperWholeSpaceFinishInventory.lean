module
public import PaperWholeSpaceStoredFinishWord
public import PaperWholeSpaceStoredInventory

@[expose] public section

set_option maxRecDepth 2048

/-! S04.space / LEX:complexity:certificate_space. Carry the canonical
member fields through the actual stored suffix. The certificate columns
are charged to the returned allocation and the registered universe. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History CertificateHeap PaperBankProgram PaperStoredSearchRead PaperStoredSearchWork
open PaperWholeSpaceStoredStep PaperWholeSpaceMemberInventory

def CertificateInventory (bits : Nat) (V : List Nat) (records : Records) (state : LeafMachine.State Nat) : Prop :=
  Canonical bits V (records .certificate) ∧
    (((records .certificate).map Prod.fst).filter (fun q => @decide
      (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
      (Classical.propDecidable _))).length ≤
    12 * (CertificateFootprint.allocated state.base.certificate).length + 3 * V.length + 2

theorem finish_inventory {width : Nat} (bits r fuel time : Nat) (V : List Nat) (records : Records)
    (cursors : Cursors) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (E : Nat → Nat → Bool) (order seen : List Nat) (history : Tree Nat)
    (rep : StoredRep bits records state graph order) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (wf : ∀ b,PaperHashHistory.WellFormed width (records b))
    (hg : PaperGraphIndex.Model E graph) (hout : PaperRowWordModel.Closed bits graph.outgoing)
    (hin : PaperRowWordModel.Closed bits graph.incoming) (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work<2^bits)
    (hn : state.base.certificate.next+2*(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let view := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel time state.base.certificate.next state.base.nextSlot) records cursors
    CertificateInventory bits V view.records result.state := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  change time+(source succ pred r fuel time state).work<2^bits at ht
  change state.base.certificate.next+2*(source succ pred r fuel time state).work+4<2^bits at hn
  change PaperMemberWordModel.Cell bits (state.base.nextSlot+(source succ pred r fuel time state).work+1) at hs
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨inRows,inModel,_⟩ := hg.2
  induction fuel generalizing time state records cursors order seen history with
  | zero => exact inventory
  | succ fuel ih =>
    let a := meaning (peek width bits) records cursors
    have front := peek_correct (width:=width) bits records cursors state graph rep.word (by omega) size
    have aRecords : a.records=records := front.2.1
    have repA : StoredRep bits a.records state graph order := by rw [aRecords]; exact rep
    cases found : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simp only [finish,meaning_charge,meaning_bind,front.1,found,meaning,source]
      show CertificateInventory bits V a.records state
      rw [aRecords]
      exact inventory
    | some pair =>
      obtain ⟨cell,v⟩ := pair
      have domains := front.2.2.2.2 cell v (front.1.trans found)
      have vb := PaperMemberWordModel.vertex_bound bits v domains.2
      let b := meaning (reach width bits r v (PaperRowWordModel.native graph.incoming)) a.records a.cursors
      have reached := reach_correct (width:=width) bits r v a.records a.cursors state graph inRows repA.word
        hin inModel (by omega) vb
      have bRecords : b.records=records := reached.2.1.trans aRecords
      have repB : StoredRep bits b.records state graph order := by rw [bRecords]; exact rep
      have reachReply := reached.1
      dsimp only [a,b] at reachReply
      by_cases enabled : (IndexedReach.test pred r state.visited v).1=true
      · have enabledRaw : (IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        let next := advanced succ state cell v time
        let restWork := (source succ pred r fuel (time+1) next).work
        have splitWork : (source succ pred r (fuel+1) time state).work=weight succ pred v+restWork := by
          simp only [source,found,ite_eq_left enabled] <;> rfl
        have nodeRoom : state.base.certificate.next+2*(succ v).length+4<2^bits := by
          rw [splitWork] at hn
          dsimp only [weight] at hn
          omega
        have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+(succ v).length+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork]; dsimp only [weight]; omega) hs
        obtain ⟨cells,shapeOrder,shape,cert,eqTree,_⟩ := logical.2
        have aligned := PartitionIdentity.rep_unique state.base.partition.outer 0 shapeOrder order cert.partition.outer repB.live
        rw [aligned] at cert
        have regCert : History.vertices (interpret cells shape) ⊆ V :=
          fun _ h => registered (eqTree.vertices.mem_iff.mp h)
        have can : Canonical bits V (b.records .certificate) := by rw [bRecords]; exact inventory.1
        have wfB : ∀ bank,PaperHashHistory.WellFormed width (b.records bank) := by rw [bRecords]; exact wf
        let program := advance width bits state.base.certificate.next state.base.nextSlot cell v time
          (PaperRowWordModel.native graph.outgoing)
        let c := meaning program b.records b.cursors
        obtain ⟨outOrder,_,nextRep,_,_,returned,_,_⟩ := advance_correct
          (width:=width) bits cell v time b.records b.cursors state graph E cells order shape repB
          cert found hout hg hw size domains.1 vb (by omega) (labels v) nodeRoom slotRoom
        have nextInv : CertificateInventory bits V c.records next :=
          advance_inventory bits cell v time V b.records b.cursors state graph E cells order shape repB
            cert found regCert can wfB hout hg hw size domains.1 vb (by omega) (labels v) nodeRoom slotRoom
        have nextLogical := advanced_model E succ state seen history cell v time logical found (inputs.1 v) (inputs.2.1 v)
        have nextReg : History.vertices (History.step E v time history) ⊆ V :=
          fun _ h => registered ((History.step_vertices E v time history).mem_iff.mp h)
        have nextWf := banks_wellFormed program b.records b.cursors wfB
        have growth := advance_counters succ state cell v time
        change next.base.certificate.next≤state.base.certificate.next+2*((succ v).length+1) ∧
          next.base.nextSlot≤state.base.nextSlot+(succ v).length at growth
        have nextTime : time+1+restWork<2^bits := by rw [splitWork] at ht; dsimp only [weight] at ht; omega
        have nextNode : next.base.certificate.next+2*restWork+4<2^bits := by
          rw [splitWork] at hn
          dsimp only [weight] at hn
          omega
        have nextSlot : PaperMemberWordModel.Cell bits (next.base.nextSlot+restWork+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork]; dsimp only [weight]; omega) hs
        have tail := ih (time:=time+1) (records:=c.records) (cursors:=c.cursors) (state:=next) (order:=outOrder)
          (seen:=seen++[v]) (history:=History.step E v time history) nextRep nextLogical nextReg nextInv nextWf
          nextTime nextNode nextSlot
        have regs : c.answer=(next.base.certificate.next,next.base.nextSlot) := returned
        dsimp only [a,b,c,program] at regs
        simp only [finish,meaning_charge,meaning_bind,front.1,found,reachReply,ite_eq_left enabledRaw,source]
        rw [regs]
        exact tail
      · have disabledRaw : ¬(IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        simp only [finish,meaning_charge,meaning_bind,front.1,found,reachReply,ite_eq_right disabledRaw,meaning,source]
        show CertificateInventory bits V b.records state
        rw [bRecords]
        exact inventory

end DynamicLexBFS.PaperWholeSpaceStoredFinish
