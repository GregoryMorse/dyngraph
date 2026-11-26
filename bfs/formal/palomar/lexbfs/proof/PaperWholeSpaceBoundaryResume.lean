module
public import PaperWholeSpaceBoundaryProgram
public import PaperWholeSpaceStoredFinishMean
public import PaperWholeSpaceFinishInventory
public import PaperWholeSpaceCacheHeadroom

public import PaperWholeSpaceRowFrame

@[expose] public section

set_option maxHeartbeats 1000000

/-! LEX:thm:correct and the active part of LEX:thm:complexity.
This lemma consumes the actual boundary-correction returns. The
post-correction model and inventory are obligations of its caller. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

theorem resume_from_returns_with_domains {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (E : Nat → Nat → Bool) (V kept order : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores) (correctionBudget : Nat)
    (ready : Ready E r V kept history) (logical : LeafMachine.Model state kept history)
    (hg : PaperGraphIndex.Model E graph) (closed : Closed E V) (fuel_ok : (remaining V kept).length≤fuel)
    (rep : StoredRep bits records state graph order)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : T+1+PaperStoredSearchMean.envelope graph V kept<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V kept+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V kept))
    (returns : ∀ seed,
      let corrected := correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
      let banks := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed banks records cursors ∧
        corrected.value.nextNode=state.base.certificate.next ∧ corrected.value.nextSlot=state.base.nextSlot)
    (correction : PaperAffineHash.mean (fun seed => units
      (correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩))≤
      correctionBudget*PaperAffineHash.samples width) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := source succ pred r fuel (T+1) state
    let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel (T+1) state.base.certificate.next state.base.nextSlot
    let view := meaning p records cursors
    Execution.Valid E r kept (T+1) source.suffix history ∧
      Terminal E r (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∀ v,Reachable E r v ↔ v∈kept++source.suffix) ∧
      LeafMachine.Model source.state (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∃ live, StoredRep bits view.records source.state graph live) ∧
      CertificateInventory bits V view.records source.state ∧ (view.records .done).length≤V.length ∧
      (∀ seed,
        let call := resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (old seed)
        Models seed call.value.2 view.records view.cursors ∧
        call.value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        (correctionBudget+4294967296*PaperStoredSearchMean.envelope graph V kept+128)*PaperAffineHash.samples width ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
      (view.records .certificate).length≤(records .certificate).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      source.state.base.nextSlot≤state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept ∧
      source.suffix.length+1≤PaperStoredSearchMean.envelope graph V kept ∧
      OnlyDone bits (view.records .done) ∧
      (view.records .done).length≤(records .done).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      (view.records .outgoing).length≤(records .outgoing).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      PaperWholeSpaceRowFrame.Agree view.records records ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let result := source succ pred r fuel (T+1) state
  let limit := PaperStoredSearchMean.envelope graph V kept
  let phase := fun seed => correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
  let banks := fun seed => PaperStoredResumeMean.install (old seed) (phase seed).value.banks.certificate (phase seed).value.banks.done
  let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    fuel (T+1) state.base.certificate.next state.base.nextSlot
  let view := meaning p records cursors
  have modeled : ∀ seed,Models seed (banks seed) records cursors := fun seed => (returns seed).1
  obtain ⟨valid,_,terminal,covers,final,repOut,returnedOnly,done,actual,growth,_,mean,keepsScratch,keepsCertificate⟩ :=
    finish_expected_with_domains (width:=width) bits r fuel (T+1) E V kept order history state graph ready logical hg
      closed fuel_ok records cursors banks modeled rep only hout hin hw size labels ht hn hs room
  have inputs := PaperGraphRead.row_inputs graph E hg
  have budget := (source_correct E succ pred r V kept (T+1) fuel history state inputs.1 inputs.2.1 inputs.2.2
    closed ready logical fuel_ok).2.2.2.2.2
  rw [PaperStoredSearchWork.mass_formula] at budget
  have work : result.work≤limit := by
    change result.work≤ IndexedCost.mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V kept)+
      IndexedCost.mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (remaining V kept)+
      (remaining V kept).length+1 at budget
    unfold limit PaperStoredSearchMean.envelope
    omega
  have timeRoom : T+1+result.work<2^bits := by change T+1+limit<2^bits at ht;omega
  have nodeRoom : state.base.certificate.next+2*result.work+4<2^bits := by
    change state.base.certificate.next+2*limit+4<2^bits at hn
    omega
  have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+result.work+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by change _≤state.base.nextSlot+limit+1;omega) hs
  let sample := PaperAffineHash.sample width 0 0
  have invOut : CertificateInventory bits V view.records result.state :=
    finish_inventory (width:=width) bits r fuel (T+1) V records cursors state graph E order kept history
      rep logical registered inventory (fun bank => ((modeled sample bank).1).words) hg hout hin hw size
      labels timeRoom nodeRoom slotRoom
  have execute (seed : PaperAffineHash.Seed width) :
      resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) seed (old seed)=
      ⟨(run seed p (banks seed)).value,units (phase seed)+units (run seed p (banks seed))+128,0⟩ := by
    unfold resume
    change (let finished := run seed (finish width bits r (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) fuel (T+1) (phase seed).value.nextNode (phase seed).value.nextSlot) (banks seed)
      ; (⟨finished.value,units (phase seed)+units finished+128,0⟩ : Result _))=_
    rw [(returns seed).2.1,(returns seed).2.2]

  have slots := source_slots succ pred r fuel (T+1) state
  have suffix := source_suffix succ pred r fuel (T+1) state
  have slotBound : result.state.base.nextSlot≤state.base.nextSlot+limit := by
    change result.state.base.nextSlot≤state.base.nextSlot+result.work at slots
    omega
  have suffixBound : result.suffix.length+1≤limit := Nat.le_trans suffix work
  have stable := PaperWholeSpaceRowFrame.finish width bits r (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fuel (T+1) state.base.certificate.next state.base.nextSlot
  have rows : PaperWholeSpaceRowFrame.Agree view.records records :=
    ⟨stable records cursors .outgoing (Or.inl rfl),stable records cursors .incoming (Or.inr rfl)⟩
  refine ⟨valid,terminal,covers,final,repOut,invOut,done,?_,?_,keepsScratch,growth .certificate,slotBound,suffixBound,
    returnedOnly,growth .done,growth .outgoing,rows,keepsCertificate⟩
  · intro seed
    rw [execute seed]
    exact actual seed
  · have cost : (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))=
        (fun seed => units (phase seed)+units (run seed p (banks seed))+128) := by
      funext seed
      exact (congrArg units (execute seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    change PaperAffineHash.mean (fun seed => units (phase seed))≤correctionBudget*PaperAffineHash.samples width at correction
    change PaperAffineHash.mean (fun seed => units (run seed p (banks seed)))≤
      4294967296*limit*PaperAffineHash.samples width at mean
    change _≤(correctionBudget+4294967296*limit+128)*PaperAffineHash.samples width
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm 128 (PaperAffineHash.samples width)]
    omega

theorem resume_from_returns_with_done {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (E : Nat → Nat → Bool) (V kept order : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores) (correctionBudget : Nat)
    (ready : Ready E r V kept history) (logical : LeafMachine.Model state kept history)
    (hg : PaperGraphIndex.Model E graph) (closed : Closed E V) (fuel_ok : (remaining V kept).length≤fuel)
    (rep : StoredRep bits records state graph order)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : T+1+PaperStoredSearchMean.envelope graph V kept<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V kept+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V kept))
    (returns : ∀ seed,
      let corrected := correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
      let banks := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed banks records cursors ∧
        corrected.value.nextNode=state.base.certificate.next ∧ corrected.value.nextSlot=state.base.nextSlot)
    (correction : PaperAffineHash.mean (fun seed => units
      (correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩))≤
      correctionBudget*PaperAffineHash.samples width) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := source succ pred r fuel (T+1) state
    let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel (T+1) state.base.certificate.next state.base.nextSlot
    let view := meaning p records cursors
    Execution.Valid E r kept (T+1) source.suffix history ∧
      Terminal E r (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∀ v,Reachable E r v ↔ v∈kept++source.suffix) ∧
      LeafMachine.Model source.state (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∃ live, StoredRep bits view.records source.state graph live) ∧
      CertificateInventory bits V view.records source.state ∧ (view.records .done).length≤V.length ∧
      (∀ seed,
        let call := resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (old seed)
        Models seed call.value.2 view.records view.cursors ∧
        call.value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        (correctionBudget+4294967296*PaperStoredSearchMean.envelope graph V kept+128)*PaperAffineHash.samples width ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
      (view.records .certificate).length≤(records .certificate).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      source.state.base.nextSlot≤state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept ∧
      source.suffix.length+1≤PaperStoredSearchMean.envelope graph V kept ∧
      OnlyDone bits (view.records .done) ∧
      (view.records .done).length≤(records .done).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      (view.records .outgoing).length≤(records .outgoing).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      PaperWholeSpaceRowFrame.Agree view.records records := by
  obtain ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch,certGrowth,slots,suffix,
    only,doneGrowth,outGrowth,rows,_⟩ := resume_from_returns_with_domains (width:=width)
      bits T next slot r pivot y fuel ins input E V kept order history state graph records cursors old correctionBudget
      ready logical hg closed fuel_ok rep registered inventory only hout hin hw size labels ht hn hs room returns correction
  exact ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch,certGrowth,slots,suffix,
    only,doneGrowth,outGrowth,rows⟩

theorem resume_from_returns_with_growth {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (E : Nat → Nat → Bool) (V kept order : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores) (correctionBudget : Nat)
    (ready : Ready E r V kept history) (logical : LeafMachine.Model state kept history)
    (hg : PaperGraphIndex.Model E graph) (closed : Closed E V) (fuel_ok : (remaining V kept).length≤fuel)
    (rep : StoredRep bits records state graph order)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : T+1+PaperStoredSearchMean.envelope graph V kept<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V kept+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V kept))
    (returns : ∀ seed,
      let corrected := correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
      let banks := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed banks records cursors ∧
        corrected.value.nextNode=state.base.certificate.next ∧ corrected.value.nextSlot=state.base.nextSlot)
    (correction : PaperAffineHash.mean (fun seed => units
      (correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩))≤
      correctionBudget*PaperAffineHash.samples width) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := source succ pred r fuel (T+1) state
    let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel (T+1) state.base.certificate.next state.base.nextSlot
    let view := meaning p records cursors
    Execution.Valid E r kept (T+1) source.suffix history ∧
      Terminal E r (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∀ v,Reachable E r v ↔ v∈kept++source.suffix) ∧
      LeafMachine.Model source.state (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∃ live, StoredRep bits view.records source.state graph live) ∧
      CertificateInventory bits V view.records source.state ∧ (view.records .done).length≤V.length ∧
      (∀ seed,
        let call := resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (old seed)
        Models seed call.value.2 view.records view.cursors ∧
        call.value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        (correctionBudget+4294967296*PaperStoredSearchMean.envelope graph V kept+128)*PaperAffineHash.samples width ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
      (view.records .certificate).length≤(records .certificate).length+1152*PaperStoredSearchMean.envelope graph V kept ∧
      source.state.base.nextSlot≤state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept ∧
      source.suffix.length+1≤PaperStoredSearchMean.envelope graph V kept := by
  obtain ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch,growth,slots,suffix,_,_,_,_⟩ :=
    resume_from_returns_with_done (width:=width) bits T next slot r pivot y fuel ins input
      E V kept order history state graph records cursors old correctionBudget ready logical hg closed fuel_ok rep
      registered inventory only hout hin hw size labels ht hn hs room returns correction
  exact ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch,growth,slots,suffix⟩

theorem resume_from_returns_with_scratch {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (E : Nat → Nat → Bool) (V kept order : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores) (correctionBudget : Nat)
    (ready : Ready E r V kept history) (logical : LeafMachine.Model state kept history)
    (hg : PaperGraphIndex.Model E graph) (closed : Closed E V) (fuel_ok : (remaining V kept).length≤fuel)
    (rep : StoredRep bits records state graph order)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : T+1+PaperStoredSearchMean.envelope graph V kept<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V kept+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V kept))
    (returns : ∀ seed,
      let corrected := correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
      let banks := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed banks records cursors ∧
        corrected.value.nextNode=state.base.certificate.next ∧ corrected.value.nextSlot=state.base.nextSlot)
    (correction : PaperAffineHash.mean (fun seed => units
      (correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩))≤
      correctionBudget*PaperAffineHash.samples width) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := source succ pred r fuel (T+1) state
    let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel (T+1) state.base.certificate.next state.base.nextSlot
    let view := meaning p records cursors
    Execution.Valid E r kept (T+1) source.suffix history ∧
      Terminal E r (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∀ v,Reachable E r v ↔ v∈kept++source.suffix) ∧
      LeafMachine.Model source.state (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∃ live, StoredRep bits view.records source.state graph live) ∧
      CertificateInventory bits V view.records source.state ∧ (view.records .done).length≤V.length ∧
      (∀ seed,
        let call := resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (old seed)
        Models seed call.value.2 view.records view.cursors ∧
        call.value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        (correctionBudget+4294967296*PaperStoredSearchMean.envelope graph V kept+128)*PaperAffineHash.samples width ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) := by
  obtain ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch,_,_,_⟩ :=
    resume_from_returns_with_growth (width:=width) bits T next slot r pivot y fuel ins input
      E V kept order history state graph records cursors old correctionBudget ready logical hg closed fuel_ok rep
      registered inventory only hout hin hw size labels ht hn hs room returns correction
  exact ⟨valid,terminal,covers,final,repOut,invOut,done,actual,mean,scratch⟩

theorem resume_from_returns {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (E : Nat → Nat → Bool) (V kept order : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores) (correctionBudget : Nat)
    (ready : Ready E r V kept history) (logical : LeafMachine.Model state kept history)
    (hg : PaperGraphIndex.Model E graph) (closed : Closed E V) (fuel_ok : (remaining V kept).length≤fuel)
    (rep : StoredRep bits records state graph order)
    (registered : History.vertices history ⊆ V) (inventory : CertificateInventory bits V records state)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : T+1+PaperStoredSearchMean.envelope graph V kept<2^bits)
    (hn : state.base.certificate.next+2*PaperStoredSearchMean.envelope graph V kept+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+PaperStoredSearchMean.envelope graph V kept+1))
    (room : Room width records (1152*PaperStoredSearchMean.envelope graph V kept))
    (returns : ∀ seed,
      let corrected := correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩
      let banks := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed banks records cursors ∧
        corrected.value.nextNode=state.base.certificate.next ∧ corrected.value.nextSlot=state.base.nextSlot)
    (correction : PaperAffineHash.mean (fun seed => units
      (correct bits T next slot input ins pivot y seed ⟨old seed .certificate,old seed .done⟩))≤
      correctionBudget*PaperAffineHash.samples width) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := source succ pred r fuel (T+1) state
    let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel (T+1) state.base.certificate.next state.base.nextSlot
    let view := meaning p records cursors
    Execution.Valid E r kept (T+1) source.suffix history ∧
      Terminal E r (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∀ v,Reachable E r v ↔ v∈kept++source.suffix) ∧
      LeafMachine.Model source.state (kept++source.suffix) (History.run E (T+1) source.suffix history) ∧
      (∃ live, StoredRep bits view.records source.state graph live) ∧
      CertificateInventory bits V view.records source.state ∧ (view.records .done).length≤V.length ∧
      (∀ seed,
        let call := resume bits T next slot r pivot y fuel ins input (PaperRowWordModel.native graph.outgoing)
          (PaperRowWordModel.native graph.incoming) seed (old seed)
        Models seed call.value.2 view.records view.cursors ∧
        call.value.1=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (resume bits T next slot r pivot y fuel ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        (correctionBudget+4294967296*PaperStoredSearchMean.envelope graph V kept+128)*PaperAffineHash.samples width := by
  obtain ⟨valid,terminal,covers,logicalOut,repOut,inventoryOut,done,actual,mean,_⟩ :=
    resume_from_returns_with_scratch (width:=width) bits T next slot r pivot y fuel ins input
      E V kept order history state graph records cursors old correctionBudget ready logical hg closed fuel_ok rep
      registered inventory only hout hin hw size labels ht hn hs room returns correction
  exact ⟨valid,terminal,covers,logicalOut,repOut,inventoryOut,done,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
