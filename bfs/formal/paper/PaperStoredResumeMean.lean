module
public import PaperStoredResumeSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Complete stored correction/search composition for D2. The accepted
boundary procedure's actual returned banks and registers enter the search.
Old replay proves source readiness and done-index visitation. No corrected
bank family, emitted suffix, next invariant or desired total cost is supplied. -/
namespace DynamicLexBFS.PaperStoredResumeMean
open History Completion CertificateHeap PaperBankProgram PaperStoredSearchRead

def install {α : Type} (old : Bank → α) (certificate done : α) : Bank → α
  | .certificate => certificate
  | .done => done
  | .outgoing => old .outgoing
  | .incoming => old .incoming

theorem install_models {width : Nat} (seed : PaperAffineHash.Seed width) (old : Stores)
    (records : Records) (cursors : Cursors) (hm : Models seed old records cursors)
    (banks : PaperLeafFringeMean.Banks) (cr dr : List PaperHashBuckets.Entry) (cc dc : PaperLinearCursor.Cursor)
    (hb : PaperLeafFringeMean.Models seed cr dr cc dc banks) :
    Models seed (install old banks.certificate banks.done) (install records cr dr) (install cursors cc dc) := by
  intro bank
  cases bank with
  | certificate => exact ⟨hb.certificate,hb.certificate_cursor⟩
  | done => exact ⟨hb.done,hb.done_cursor⟩
  | outgoing => exact hm .outgoing
  | incoming => exact hm .incoming

def execute {width : Nat} (bits T next slot r pivot y fuel : Nat) (ins : Bool) (input : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (seed : PaperAffineHash.Seed width) (old : Stores) :
    PaperVerifierMeter.Result ((List Nat × (Nat × Nat)) × Stores) :=
  let corrected := PaperBoundaryCorrectMean.correct bits T next slot input ins pivot y seed ⟨old .certificate,old .done⟩
  let ready := install old corrected.value.banks.certificate corrected.value.banks.done
  let finished := run seed (PaperStoredSearchWord.finish width bits r outgoing incoming fuel (T+1)
    corrected.value.nextNode corrected.value.nextSlot) ready
  ⟨finished.value,PaperVerifierMeter.units corrected+PaperVerifierMeter.units finished+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let supported : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.update state done T supported input ins pivot y r position
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let budget := PaperStoredSearchMean.envelope graph V kept+input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr nc,
      RootedOrder (Dynamic.update ins E pivot y) r V (kept++source.suffix) ∧
      Terminal (Dynamic.update ins E pivot y) r (kept++source.suffix)
        (History.run (Dynamic.update ins E pivot y) (T+1) source.suffix history) ∧
      LeafMachine.Model source.state (kept++source.suffix)
        (History.run (Dynamic.update ins E pivot y) (T+1) source.suffix history) ∧
      Post bits nr source.state graph ∧
      (∀ seed,Models seed (execute bits T state.certificate.next state.nextSlot r pivot y V.length ins input
          (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)).value.2 nr nc ∧
        (execute bits T state.certificate.next state.nextSlot r pivot y V.length ins input
          (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)).value.1=
          (source.suffix,source.state.base.certificate.next,source.state.base.nextSlot)) ∧
      (∀ bank,(nr bank).length≤(records bank).length+16384*budget) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (execute bits T state.certificate.next state.nextSlot r pivot y V.length ins input
          (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))≤
        35184372088832*budget*PaperAffineHash.samples width := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let supported : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let corrected := StoredExecutable.correct state done T supported input ins pivot y
  let start := StoredUpdate.start corrected position T
  let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
  let ce := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  let se := PaperStoredSearchMean.envelope graph V kept
  let budget := se+input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have budgetSplit : budget=se+ce := by dsimp only [budget,ce];omega
  change pre.length+2+se<2^bits at ht
  change state.certificate.next+2*se+6<2^bits at hnext
  change PaperMemberWordModel.Cell bits (state.nextSlot+input.length+se+4) at hslot
  have oldRoom : Room width records (65536*budget) := by
    intro bank
    have given := room bank
    dsimp only [budget,se,ce,T,kept] at given ⊢
    omega
  let oldBanks := fun seed => (⟨old seed .certificate,old seed .done⟩ : PaperLeafFringeMean.Banks)
  have oldModels : ∀ seed,PaperLeafFringeMean.Models seed (records .certificate) (records .done)
      (cursors .certificate) (cursors .done) (oldBanks seed) := by
    intro seed
    exact ⟨(hold seed .certificate).1,(hold seed .certificate).2,(hold seed .done).1,(hold seed .done).2⟩
  have cePositive : 1≤ce := by dsimp only [ce];omega
  have sePositive : 1≤se := by dsimp only [se,PaperStoredSearchMean.envelope];omega
  have ceBudget : ce≤budget := Nat.le_trans (Nat.le_add_left ce se) (Nat.le_of_eq budgetSplit.symm)
  have correctionAllowance : 8192*ce≤65536*budget :=
    Nat.le_trans (Nat.mul_le_mul_left 8192 ceBudget)
      (Nat.mul_le_mul_right budget (by decide : 8192≤65536))
  have correctionRoom : (records .certificate).length+8192*ce<2^(width-2) := by
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left correctionAllowance _) (oldRoom .certificate)
  have doneAllowance : 32≤65536*budget := Nat.le_trans (by decide : 32≤65536)
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 65536 (Nat.le_trans cePositive ceBudget))
  have doneRoom : (records .done).length+32<2^(width-2) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left doneAllowance _) (oldRoom .done)
  have correctedMean := PaperBoundaryCorrectMean.correct_mean (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape hm hd
    hr hn hy hkeep ha ho he hi (records .certificate) (records .done) (cursors .certificate) (cursors .done) oldBanks oldModels
    hrep hc hdone doneClosed hmem hw hsize (by omega) hpivot hx hinput (by omega)
    (PaperMachineWordLoop.cell_mono bits _ _ (by omega) hslot) correctionRoom doneRoom
  obtain ⟨cr,dr,cc,dc,newCells,newShape,newOrder,postC,repC,closedC,doneC,doneClosedC,modelC,mapC,historyC,replayC,rowsC,growthC,growthD,meanC⟩ := correctedMean
  change cr.length≤(records .certificate).length+4096*ce at growthC
  change dr.length≤(records .done).length at growthD
  let phase := fun seed => PaperBoundaryCorrectMean.correct bits T state.certificate.next state.nextSlot input ins pivot y seed (oldBanks seed)
  let readyStores := fun seed => install (old seed) (phase seed).value.banks.certificate (phase seed).value.banks.done
  let readyRecords := install records cr dr
  let readyCursors := install cursors cc dc
  have readyModels : ∀ seed,Models seed (readyStores seed) readyRecords readyCursors := by
    intro seed;exact install_models seed (old seed) records cursors (hold seed) (phase seed).value.banks cr dr cc dc (postC seed).1
  have entry := PaperStoredResumeSource.start_entry ins E r pivot y V pre suffix input state done supported position cells shape
    hr hn ho hp newCells newOrder newShape modelC mapC historyC replayC rowsC
  have readyPost : Post bits readyRecords start graph := ⟨repC,closedC,doneC,doneClosedC,entry.2.2,hout,hin⟩
  have oldValid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have oldReplay : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  obtain ⟨cutCells,cutShape,cutResult⟩ := CutPending.prepare_correct_cost E r V kept suffix input state done cells order shape
    hm hd hr hn oldValid oldReplay hi
  have preparationEq : CutPending.prepare state done shape T hm.certificate hm.footprint input=
      StoredExecutable.prepare state done T supported input := by rfl
  have cut : CutPending.Result (interpret cells shape) T input (StoredExecutable.prepare state done T supported input) cutCells cutShape := by
    have keptLength : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
    rw [keptLength,preparationEq] at cutResult
    exact cutResult
  have counters := PaperStoredResumeSource.correct_counters state done T supported input ins pivot y (interpret cells shape) cutCells cutShape cut
  have nextRoom : start.base.certificate.next+2*se+4<2^bits := by
    have bound : start.base.certificate.next≤state.certificate.next+2 := counters.1
    omega
  have slotRoom : PaperMemberWordModel.Cell bits (start.base.nextSlot+se+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by have bound : start.base.nextSlot≤state.nextSlot+input.length+2 := counters.2;omega) hslot
  have allRoom : Room width readyRecords (8192*se) := by
    intro bank
    have h:=oldRoom bank
    cases bank <;> change _+8192*se<_ <;> dsimp only [readyRecords,install] <;> omega
  have inputs := PaperGraphRead.row_inputs graph (Dynamic.update ins E pivot y) hg
  have finished := PaperStoredSearchMean.correct_mean (width:=width) bits r V.length (T+1) (Dynamic.update ins E pivot y) V kept history start graph
    entry.2.1 entry.1 hg closed (List.length_filter_le _ V) readyRecords readyCursors readyStores readyModels readyPost
    outClosed inClosed hw hsize labels (by change T+1+se<2^bits;dsimp only [T];omega) nextRoom slotRoom allRoom
  let program := PaperStoredSearchWord.finish width bits r (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) V.length (T+1) start.base.certificate.next start.base.nextSlot
  let view := meaning program readyRecords readyCursors
  have original := StoredUpdate.update_correct_cost ins E r pivot y V pre suffix input state done cells order shape position
    (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) hm hd hr hn hy hkeep ha ho he hi hp
    inputs.1 inputs.2.1 inputs.2.2 closed
  have execution : ∀ seed,execute bits T state.certificate.next state.nextSlot r pivot y V.length ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)=
      ⟨(run seed program (readyStores seed)).value,
        PaperVerifierMeter.units (phase seed)+PaperVerifierMeter.units (run seed program (readyStores seed))+128,0⟩ := by
    intro seed
    let actualProgram := PaperStoredSearchWord.finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) V.length (T+1) (phase seed).value.nextNode (phase seed).value.nextSlot
    let actual := run seed actualProgram (readyStores seed)
    change (⟨actual.value,PaperVerifierMeter.units (phase seed)+PaperVerifierMeter.units actual+128,0⟩ :
      PaperVerifierMeter.Result ((List Nat×(Nat×Nat))×Stores))=_
    have nextEq : (phase seed).value.nextNode=start.base.certificate.next := (postC seed).2.1
    have slotEq : (phase seed).value.nextSlot=start.base.nextSlot := (postC seed).2.2
    have sameProgram : actualProgram=program := by
      dsimp only [actualProgram]
      rw [nextEq,slotEq] <;> rfl
    dsimp only [actual]
    rw [sameProgram] <;> rfl
  refine ⟨view.records,view.cursors,original.1,original.2.1,original.2.2.1,finished.2.2.2.2.2.1,?_,?_,?_⟩
  · intro seed
    rw [execution seed]
    exact finished.2.2.2.2.2.2.1 seed
  · intro bank
    have postGrowth := finished.2.2.2.2.2.2.2.1 bank
    change (view.records bank).length≤(records bank).length+16384*budget
    change (view.records bank).length≤(readyRecords bank).length+8192*se at postGrowth
    cases bank <;> dsimp only [readyRecords,install] at postGrowth <;> omega
  · have cost : (fun seed => PaperVerifierMeter.units (execute bits T state.certificate.next state.nextSlot r pivot y V.length ins input
          (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (phase seed)+PaperVerifierMeter.units (run seed program (readyStores seed))+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    have meanS := finished.2.2.2.2.2.2.2.2
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add meanC meanS) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    change 17592186044416*ce+4294967296*se+128≤35184372088832*budget
    rw [budgetSplit];omega

end DynamicLexBFS.PaperStoredResumeMean
