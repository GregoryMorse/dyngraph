module
public import PaperWholeSpaceFinishInventory
public import PaperWholeSpaceScratch
public import PaperCacheJoinPhases
public import PaperWholeSpaceInstalledDomain

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

/-! LEX:extra:cache and S04.space. Normalize the terminating search's
rightmost leaf. The actual returned certificate is a valid cache entry,
preserves the live partition and scratch state, and has bounded inventory. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheMaintenance
open History CertificateHeap PaperHashBuckets PaperWordKeys PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceMemberInventory PaperWholeSpaceFieldSupport PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperIndexedWordFrame

theorem normalize_with_domain {width : Nat} (bits tip : Nat) (V seen live : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V) (canonical : Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧ PaperCacheWalk.Ending shape tip)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : (records .certificate).length+16<2^(width-2)) :
    let final := PaperCacheNormalize.normalize state tip
    let client := PaperCacheNormWord.program width bits state.base.nextSlot tip
    let run := fun seed => PaperRequestProgram.run seed client (old seed .certificate)
    let view := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
    let finalRecords := put records .certificate view.records
    let finalCursors := put cursors .certificate view.cursor
    LeafMachine.Model final.state seen history ∧ PaperStoredRegistration.Cache final.state final.tip ∧
      StoredRep bits finalRecords final.state graph live ∧ CertificateInventory bits V finalRecords final.state ∧
      PaperWholeSpaceScratch.Empty bits view.records ∧ view.calls≤16 ∧
      (∀ seed, Models seed (put (old seed) .certificate (run seed).value.2) finalRecords finalCursors ∧
        (run seed).value.1=(final.state.base.nextSlot,final.tip)) ∧
      (∀ seed point,point∈PaperWholeSpaceDictionary.programPoints seed client (old seed .certificate) →
        point≤128*((records .certificate).length+17)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤8388608*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) view.records := by
  let final := PaperCacheNormalize.normalize state tip
  let client := PaperCacheNormWord.program width bits state.base.nextSlot tip
  let view := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
  let finalRecords := put records .certificate view.records
  let finalCursors := put cursors .certificate view.cursor
  obtain ⟨cells,order,shape,model,historyEq,leaves,tail⟩ := ending
  have checked := PaperCacheJoinPhases.normalize bits tip (records .certificate) state (cursors .certificate)
    (fun seed => old seed .certificate) (fun seed => (models seed .certificate).1) (fun seed => (models seed .certificate).2)
    stored.word.certificate stored.word.closed model.certificate.allocated (by omega) size htip slot room
  obtain ⟨semantics,cache,_⟩ := PaperCacheNormalize.normalize_correct state seen history cells order shape tip
    logical model historyEq leaves tail
  have keep : Keeps (OffFields bits) (records .certificate) view.records := checked.1.frame
  have retained := PaperCacheNormSource.normalize_frames state tip model.certificate.allocated
  have liveOut : IndexedLinks.Rep final.state.base.partition.outer 0 live := by
    rw [retained.1]
    exact stored.live
  have ownedOut := PaperWholeSpaceOuterCallers.support_frame bits (0::live) (records .certificate) view.records stored.owned
    (outer_of_off_fields bits (records .certificate) view.records size keep)
  have legalOut := keep_off_fields bits (records .certificate) view.records stored.legal keep
  have canonicalOut := frame_canonical bits V (records .certificate) view.records (by
    rintro q ⟨back,address,h,rfl⟩
    exact keep _ (PaperWholeSpaceSplitMember.member_off_fields bits size back address h)) canonical
  have emptyOut := PaperWholeSpaceScratch.transport bits (records .certificate) view.records scratch
    (fun q h => keep q (PaperWholeSpaceScratch.off_fields bits q size h))
  have word : PaperStoredSearchRead.Post bits finalRecords final.state graph := by
    have done : PaperPositionWordModel.Rep bits (records .done) final.state.done := by rw [retained.2.2.1];exact stored.word.done
    have closedDone : PaperFringeMean.Closed bits final.state.done := by rw [retained.2.2.1];exact stored.word.done_closed
    have visited : final.state.visited=(fun v => (final.state.done v).isSome) := by
      rw [retained.2.1,retained.2.2.1]
      exact stored.word.visited
    refine ⟨?_,checked.1.closed,?_,closedDone,visited,?_,?_⟩
    · simpa only [finalRecords,put,ite_true] using checked.1.represented
    · simpa only [finalRecords,put,ite_eq_right (show Bank.done≠Bank.certificate by decide)] using done
    · simpa only [finalRecords,put,ite_eq_right (show Bank.outgoing≠Bank.certificate by decide)] using stored.word.outgoing
    · simpa only [finalRecords,put,ite_eq_right (show Bank.incoming≠Bank.certificate by decide)] using stored.word.incoming
  have finalRep : StoredRep bits finalRecords final.state graph live :=
    ⟨word,liveOut,by simpa only [finalRecords,put,ite_true] using ownedOut,
      by simpa only [finalRecords,put,ite_true] using legalOut⟩
  obtain ⟨newCells,newOrder,newShape,newModel,newHistory,_⟩ := semantics.2
  have orders := PartitionIdentity.rep_unique final.state.base.partition.outer 0 newOrder live newModel.partition.outer liveOut
  rw [orders] at newModel
  have inV : History.vertices (interpret newCells newShape) ⊆ V := fun _ h => registered (newHistory.vertices.mem_iff.mp h)
  let seed := PaperAffineHash.sample width 0 0
  have wf := PaperRequestProgram.meaning_wellFormed client (cursors .certificate) (records .certificate)
    ((models seed .certificate).1).words
  have count := PaperWholeSpaceSweep.union_inventory bits V view.records final.state.base newCells live newShape
    newModel checked.1.represented wf legalOut ownedOut inV canonicalOut
  refine ⟨semantics,cache,finalRep,?_,emptyOut,checked.1.calls,?_,?_,checked.2.2.2,
    PaperWholeSpaceEntry.off_fields_domain bits (records .certificate) view.records size keep⟩
  · change Canonical bits V view.records ∧ _
    exact ⟨canonicalOut,count⟩
  · intro seed
    have out := checked.2.1 seed
    refine ⟨?_,out.2.2⟩
    intro bank
    cases bank with
    | certificate => exact ⟨out.1,out.2.1⟩
    | done => exact models seed .done
    | incoming => exact models seed .incoming
    | outgoing => exact models seed .outgoing
  · intro seed point inside
    have room' : (records .certificate).length+
        (PaperRequestProgram.meaning client (old seed .certificate).cursor (records .certificate)).calls<2^(width-2) := by
      rw [(models seed .certificate).2]
      have calls : view.calls≤16 := checked.1.calls
      change (records .certificate).length+view.calls<2^(width-2)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left calls _) room
    have bounded := PaperWholeSpaceDictionaryProgram.program_bound (by omega) seed client (old seed .certificate)
      (records .certificate) (models seed .certificate).1 room' point inside
    rw [(models seed .certificate).2] at bounded
    exact Nat.le_trans bounded (Nat.mul_le_mul_left _ (by have h : view.calls≤16 := checked.1.calls;change _+view.calls+1≤_;omega))

theorem normalize_returns {width : Nat} (bits tip : Nat) (V seen live : List Nat) (history : Tree Nat)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (models : ∀ seed,Models seed (old seed) records cursors)
    (stored : StoredRep bits records state graph live) (logical : LeafMachine.Model state seen history)
    (registered : History.vertices history ⊆ V) (canonical : Canonical bits V (records .certificate))
    (scratch : PaperWholeSpaceScratch.Empty bits (records .certificate))
    (ending : ∃ cells order shape, CertificateMachine.Model state.base cells order shape ∧
      Equiv (interpret cells shape) history ∧ CertificateLeafMap.Rep state.done shape ∧ PaperCacheWalk.Ending shape tip)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (htip : tip<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : (records .certificate).length+16<2^(width-2)) :
    let final := PaperCacheNormalize.normalize state tip
    let client := PaperCacheNormWord.program width bits state.base.nextSlot tip
    let run := fun seed => PaperRequestProgram.run seed client (old seed .certificate)
    let view := PaperRequestProgram.meaning client (cursors .certificate) (records .certificate)
    let finalRecords := put records .certificate view.records
    let finalCursors := put cursors .certificate view.cursor
    LeafMachine.Model final.state seen history ∧ PaperStoredRegistration.Cache final.state final.tip ∧
      StoredRep bits finalRecords final.state graph live ∧ CertificateInventory bits V finalRecords final.state ∧
      PaperWholeSpaceScratch.Empty bits view.records ∧ view.calls≤16 ∧
      (∀ seed, Models seed (put (old seed) .certificate (run seed).value.2) finalRecords finalCursors ∧
        (run seed).value.1=(final.state.base.nextSlot,final.tip)) ∧
      (∀ seed point,point∈PaperWholeSpaceDictionary.programPoints seed client (old seed .certificate) →
        point≤128*((records .certificate).length+17)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤8388608*PaperAffineHash.samples width := by
  obtain ⟨logical',cache,representation,inventory,empty,calls,returned,peak,mean,_⟩ :=
    normalize_with_domain (width:=width) bits tip V seen live history state graph records cursors old models
      stored logical registered canonical scratch ending hw size htip slot room
  exact ⟨logical',cache,representation,inventory,empty,calls,returned,peak,mean⟩

end DynamicLexBFS.PaperWholeSpaceCacheMaintenance
