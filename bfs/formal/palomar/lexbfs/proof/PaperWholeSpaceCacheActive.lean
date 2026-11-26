module
public import PaperWholeSpaceCachePaid
public import PaperWholeSpaceCacheHeadroom

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! D4.2 / LEX:extra:cache, LEX:thm:correct and LEX:thm:complexity.
The active caller carries the saved anchor across correction and search,
then installs the normalized cache from the returned certificate bank. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open PaperBankProgram PaperVerifierMeter
open History Completion CertificateHeap PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

def resume_cached {width : Nat} (bits T next slot r pivot y fuel oldTip : Nat)
    (ins : Bool) (input : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (old : Stores) : Result ((List Nat × Nat × Nat × Nat) × Stores) :=
  let before := PaperWholeSpaceCacheMaintenance.ascent bits T (fuel+3) oldTip seed old
  let after := resume bits T next slot r pivot y fuel ins input outgoing incoming seed before.value.2
  let final := PaperWholeSpaceCacheMaintenance.normalize_read bits (fuel+3) before.value.1
    after.value.1.2.2 seed after.value.2
  ⟨((after.value.1.1,after.value.1.2.1,final.value.1.1,final.value.1.2),final.value.2),
    units before+units after+units final+128,0⟩

theorem resume_cached_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1))))
    (tip : Nat) (oldTip : PaperStoredRegistration.Tip shape tip) (tipFits : tip<2^bits)
    (oldClosed : Closed E V) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_cached bits T state.certificate.next state.nextSlot r pivot y V.length tip
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (selected : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧
      (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      (∀ seed, Models seed (call seed).value.2 outRecords outCursors ∧
        (call seed).value.1=(selected,final.base.certificate.next,final.base.nextSlot,finalTip)) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+8389248)*PaperAffineHash.samples width := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let E' := Dynamic.update ins E pivot y
  let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
  let fuel := V.length+3
  let upClient := PaperCacheWordWalk.up width bits T fuel tip
  let upView := PaperRequestProgram.meaning upClient (cursors .certificate) (records .certificate)
  let up := fun seed => PaperWholeSpaceCacheMaintenance.ascent bits T fuel tip seed (old seed)
  let banks := fun seed => (up seed).value.2
  let nextCursors := put cursors .certificate upView.cursor
  have timeFits : T<2^bits := by dsimp only [T]; omega
  have upCounts : upView.calls≤7*(suffix.length+2) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,calls,_,_,_,_⟩ :=
      active_search_cache_walks (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
        position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
        owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
        hnext hslot room tip oldTip tipFits oldClosed
    exact calls
  have upRoom : (records .certificate).length+7*(suffix.length+2)<2^(width-2) := by
    have oldSize := room .certificate
    have contains : suffix.length≤input.length := by rw [hi,List.length_append]; omega
    omega
  have upPaid := PaperWholeSpaceCacheMaintenance.ascent_returns (width:=width) bits T fuel tip (suffix.length+2)
    state.certificate.heap records cursors old hold hrep.certificate hc.certificate hw (Nat.le_of_lt size)
    tipFits timeFits upRoom upCounts
  have afterUp : ∀ seed,Models seed (banks seed) records nextCursors := fun seed => (upPaid.1 seed).1
  obtain ⟨next,rr,rc,valid,terminal,covers,logical,represented,inventory,doneCount,actual,repairMean,scratch,
    rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,nextSlot,nextRoom,ending⟩ :=
    active_search_cache_walks_with_room (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records nextCursors banks afterUp hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room tip oldTip tipFits oldClosed
  let shifted := PaperRequestProgram.meaning upClient (nextCursors .certificate) (records .certificate)
  have sameAnchor : shifted.answer=upView.answer := by
    have before := PaperCacheWordWalk.up_meaning (width:=width) bits T fuel tip (records .certificate)
      state.certificate.heap (cursors .certificate) hrep.certificate hc.certificate (by omega)
      (Nat.le_of_lt size) tipFits timeFits
    have after := PaperCacheWordWalk.up_meaning (width:=width) bits T fuel tip (records .certificate)
      state.certificate.heap (nextCursors .certificate) hrep.certificate hc.certificate (by omega)
      (Nat.le_of_lt size) tipFits timeFits
    exact after.1.trans before.1.symm
  have shiftedFits : shifted.answer<2^bits := by rw [sameAnchor]; exact upPaid.2.1
  have upReply (seed) : (up seed).value.1=shifted.answer := (upPaid.1 seed).2.trans sameAnchor.symm
  let repaired := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
    (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (banks seed)
  let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel shifted.answer)
    (rc .certificate) (rr .certificate)
  let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
  let h := History.run E' (T+1) next.suffix history
  have registered : History.vertices h ⊆ V :=
    (replay.vertices.trans ((History.run_vertices E' 1 (kept++next.suffix) (Size.initial r V)).trans
      (Size.initial_vertices r V hr))).subset
  obtain ⟨live,stored⟩ := represented
  have normalized := PaperWholeSpaceCacheMaintenance.normalize_read_returns (width:=width) bits fuel shifted.answer
    (next.suffix.length+2) V (kept++next.suffix) live h next.state graph rr rc
    (fun seed => (repaired seed).value.2) (fun seed => (actual seed).1) stored logical registered
    inventory.1 scratch hw size shiftedFits nextSlot nextRoom downCalls ending
  obtain ⟨finalModel,cache,finalRep,finalInventory,empty,finalReply,normMean⟩ := normalized
  let final := PaperCacheNormalize.normalize next.state down.answer
  let normal := fun seed => PaperWholeSpaceCacheMaintenance.normalize_read bits fuel shifted.answer
    next.state.base.nextSlot seed (repaired seed).value.2
  let view := PaperRequestProgram.meaning (PaperCacheNormWord.program width bits next.state.base.nextSlot down.answer)
    down.cursor (rr .certificate)
  let finalRecords := put rr .certificate view.records
  let finalCursors := put rc .certificate view.cursor
  obtain ⟨_,_,shape',shapeModel,_,_,right⟩ := ending
  have frames := PaperCacheNormSource.normalize_frames next.state down.answer shapeModel.certificate.allocated
  let call := fun seed => resume_cached bits T state.certificate.next state.nextSlot r pivot y V.length tip
    ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
  have runSame (seed) : call seed =
      ⟨(((repaired seed).value.1.1,(repaired seed).value.1.2.1,(normal seed).value.1.1,(normal seed).value.1.2),
        (normal seed).value.2),units (up seed)+units (repaired seed)+units (normal seed)+128,0⟩ := by
    have returned : (repaired seed).value.1.2.2=next.state.base.nextSlot := congrArg (fun row => row.2.2) (actual seed).2
    let dest := PaperWholeSpaceCacheMaintenance.normalize_read bits fuel (up seed).value.1
      (repaired seed).value.1.2.2 seed (repaired seed).value.2
    have same : dest=normal seed := by
      dsimp only [dest,normal]
      rw [upReply seed,returned]
    change (⟨(((repaired seed).value.1.1,(repaired seed).value.1.2.1,dest.value.1.1,dest.value.1.2),
      dest.value.2),units (up seed)+units (repaired seed)+units dest+128,0⟩ : Result _)=_
    rw [same]
  refine ⟨next.suffix,final.state,final.tip,finalRecords,finalCursors,rooted,⟨h,replay,finalModel⟩,cache,
    ⟨live,finalRep⟩,finalInventory,doneCount,empty,?_,?_⟩
  · intro seed
    change Models seed (call seed).value.2 finalRecords finalCursors ∧
      (call seed).value.1=(next.suffix,final.state.base.certificate.next,final.state.base.nextSlot,final.tip)
    rw [runSame seed]
    refine ⟨(finalReply seed).1,?_⟩
    have selected : (repaired seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot) :=
      (actual seed).2
    have reply : (normal seed).value.1=(final.state.base.nextSlot,final.tip) := (finalReply seed).2
    change ((repaired seed).value.1.1,(repaired seed).value.1.2.1,(normal seed).value.1.1,(normal seed).value.1.2)=_
    rw [selected,reply,frames.2.2.2]
  · have sum : (fun seed => units (call seed)) =
        (fun seed => units (up seed)+units (repaired seed)+units (normal seed)+128) := by
      funext seed
      rw [runSame seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 128]
    have first := upPaid.2.2
    have joint := Nat.add_le_add (Nat.add_le_add first repairMean) normMean
    exact Nat.le_trans (Nat.add_le_add_right joint _) (by
      change (2097152*(suffix.length+2+1)+128)*PaperAffineHash.samples width+
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width+
        (2097152*(next.suffix.length+2+1)+8388864)*PaperAffineHash.samples width+
        128*PaperAffineHash.samples width≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(next.suffix.length+3)+8389248)*PaperAffineHash.samples width
      rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega))

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
