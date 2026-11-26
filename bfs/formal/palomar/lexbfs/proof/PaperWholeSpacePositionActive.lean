module
public import PaperWholeSpacePositionReturn
public import PaperWholeSpaceCacheAgreement

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

/-! D4.2 / LEX:thm:correct, LEX:thm:complexity and S04.space.
One retained-seed call connects the active repair, paid stale position
maintenance, and the installed certificate cache with their actual states. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open PaperBankProgram PaperVerifierMeter
open History Completion CertificateHeap PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

structure PositionedReturn where
  suffix : List Nat
  dead : List Nat
  nextNode : Nat
  nextSlot : Nat
  tip : Nat
  banks : Stores
  position : PaperLinearDictionary.State

def resume_positioned {width : Nat} (bits T next slot r pivot y registered oldTip oldCount : Nat)
    (ins : Bool) (input : List Nat) (outgoing incoming : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (old : Stores) (position : PaperLinearDictionary.State) :
    Result PositionedReturn :=
  let before := PaperWholeSpaceCacheMaintenance.ascent bits T (registered+3) oldTip seed old
  let after := resume bits T next slot r pivot y registered ins input outgoing incoming seed before.value.2
  let index := PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) registered after.value.1.1
    seed after.value.2 position
  let final := PaperWholeSpaceCacheMaintenance.normalize_read bits (registered+3) before.value.1
    after.value.1.2.2 seed index.value.2.1
  ⟨⟨after.value.1.1,index.value.1,after.value.1.2.1,final.value.1.1,final.value.1.2,final.value.2,index.value.2.2⟩,
    units before+units after+units index+units final+128,0⟩

theorem resume_positioned_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (oldClosed : Closed E V)
    (oldCount : Nat) (count : oldCount=(pre++pivot::suffix).length)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (oldPositions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (positionsModel : ∀ seed,PaperLinearDictionary.Model seed (oldPositions seed) pr)
    (positionsCursor : ∀ seed,(oldPositions seed).cursor=pc)
    (positionRep : PaperPositionWordModel.Rep bits pr position) (positionOnly : PaperWholeSpaceDoneInventory.OnlyDone bits pr)
    (vertexFits : ∀ v∈V,v<2^bits)
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    ∃ (selected dead : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors) (pr' : List PaperHashBuckets.Entry) (pc' : PaperLinearCursor.Cursor),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧ (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      dead=suffix.reverse.filter (fun v => decide (v∉selected)) ∧
      (∀ v,v∈dead ↔ v∈suffix ∧ v∉selected) ∧
      PrefixVisited.Positions (PositionStore.replace position kept.length suffix selected).1 (kept++selected) ∧
      PaperPositionWordModel.Rep bits pr' (PositionStore.replace position kept.length suffix selected).1 ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits pr' ∧ pr'.length≤(kept++selected).length ∧
      (∀ seed, Models seed (call seed).value.banks outRecords outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
        (call seed).value.suffix=selected ∧ (call seed).value.dead=dead ∧
        (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
        (call seed).value.tip=finalTip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+
          8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) ∧
      ∀ (reference : LeafMachine.State Nat) (supported : StoredExecutable.Supported reference.base),
        PaperWholeSpaceStoredFinish.Common ⟨state,reference.visited,done⟩ reference →
        let fuel := V.length+3
        let ascent := PaperActiveCache.ascend reference.base.certificate.heap T fuel tip
        let oldRun := StoredExecutable.update reference.base reference.done T supported input ins pivot y r position
          (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
        let descent := PaperActiveCache.descend oldRun.state.base.certificate.heap fuel ascent.value
        let normalized := PaperCacheNormalize.normalize oldRun.state descent.value
        selected=oldRun.suffix ∧ finalTip=normalized.tip ∧ PaperWholeSpaceStoredFinish.Common final normalized.state := by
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
    rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,nextSlot,nextRoom,residueRoom,doneOnly,doneRoom,outRoom,rows,searchDomain,searchAgrees,ending⟩ :=
    active_search_cache_walks_with_agreement (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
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
  let oldDown := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel shifted.answer)
    (rc .certificate) (rr .certificate)
  let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
  let h := History.run E' (T+1) next.suffix history
  obtain ⟨live,stored⟩ := represented
  have registered : History.vertices h ⊆ V :=
    (replay.vertices.trans ((History.run_vertices E' 1 (kept++next.suffix) (Size.initial r V)).trans
      (Size.initial_vertices r V hr))).subset
  have oldRoot : RootedOrder E r V (kept++suffix) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho
  have oldIndex : PrefixVisited.Positions position (kept++suffix) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hp
  have cutoff : T=kept.length := by simp only [kept,T,List.length_append,List.length_singleton]
  have time : kept.length+next.suffix.length+1≤2^width := by
    have selectedSize : next.suffix.length≤(remaining V kept).length :=
      PaperCacheEvents.suffix_length E' r V kept next.suffix closed hr rooted
    have budget : (remaining V kept).length≤searchEnvelope := by
      dsimp only [searchEnvelope,PaperStoredSearchMean.envelope]
      omega
    have widths : 2^bits≤2^width := Nat.pow_le_pow_right (by decide) (by omega)
    have m : pre.length+2+searchEnvelope<2^bits := ht
    have len : kept.length=pre.length+1 := cutoff.symm
    omega
  have cap : oldCount-T=suffix.length := by
    rw [count]
    simp only [T,List.length_append,List.length_cons]
    omega
  let residue := (PartitionRead.residue next.state.base.partition (V.length+1)).1
  let dead := (PaperBucketProgram.build position kept.length residue suffix.length).value
  let indexed := fun seed => PaperWholeSpacePositionInventory.maintain bits kept.length suffix.length V.length
    next.suffix seed (repaired seed).value.2 (oldPositions seed)
  have maintained := PaperWholeSpacePositionInventory.maintain_ordered_returns (width:=width) bits E E' r
    V kept suffix next.suffix h next.state graph live position pr pc rr rc (fun seed => (repaired seed).value.2)
    oldPositions positionsModel positionsCursor (fun seed => (actual seed).1) hr hn oldClosed closed oldRoot rooted
    replay logical stored oldIndex positionRep positionOnly hw size vertexFits time residueRoom positionRoom
  obtain ⟨ordered,oldOnly,position',newCursors,pc',pr',positionModels,indexRep,indexKeys,indexLength,indexMean⟩ := maintained
  let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel shifted.answer)
    (newCursors .certificate) (rr .certificate)
  have oldObservation := PaperCacheWordWalk.down_meaning (width:=width) bits fuel shifted.answer (rr .certificate)
    next.state.base.certificate.heap (rc .certificate) stored.word.certificate.certificate stored.word.closed.certificate
    (by omega) (Nat.le_of_lt size) shiftedFits
  have newObservation := PaperCacheWordWalk.down_meaning (width:=width) bits fuel shifted.answer (rr .certificate)
    next.state.base.certificate.heap (newCursors .certificate) stored.word.certificate.certificate stored.word.closed.certificate
    (by omega) (Nat.le_of_lt size) shiftedFits
  have sameAnswer : down.answer=oldDown.answer := newObservation.1.trans oldObservation.1.symm
  have sameCalls : down.calls=oldDown.calls := newObservation.2.2.2.2.trans oldObservation.2.2.2.2.symm
  have callBudget : down.calls≤7*(next.suffix.length+2) := by rw [sameCalls]; exact downCalls
  obtain ⟨cells',live',shape',shapeModel,shapeReplay,leaves,endShape⟩ := ending
  have currently : PaperCacheWalk.Ending shape' down.answer := by rw [sameAnswer]; exact endShape
  have normalized := PaperWholeSpaceCacheMaintenance.normalize_read_with_domain (width:=width) bits fuel shifted.answer
    (next.suffix.length+2) V (kept++next.suffix) live h next.state graph rr newCursors
    (fun seed => (indexed seed).value.2.1) (fun seed => (positionModels seed).2.1) stored logical registered
    inventory.1 scratch hw size shiftedFits nextSlot nextRoom callBudget
    ⟨cells',live',shape',shapeModel,shapeReplay,leaves,currently⟩
  obtain ⟨finalModel,cache,finalRep,finalInventory,empty,finalReply,normMean,normalDomain⟩ := normalized
  let final := PaperCacheNormalize.normalize next.state down.answer
  let normal := fun seed => PaperWholeSpaceCacheMaintenance.normalize_read bits fuel shifted.answer next.state.base.nextSlot
    seed (indexed seed).value.2.1
  let view := PaperRequestProgram.meaning (PaperCacheNormWord.program width bits next.state.base.nextSlot down.answer)
    down.cursor (rr .certificate)
  let finalRecords := put rr .certificate view.records
  let finalCursors := put newCursors .certificate view.cursor
  have frames := PaperCacheNormSource.normalize_frames next.state down.answer shapeModel.certificate.allocated
  let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
    ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    seed (old seed) (oldPositions seed)
  have sameRun (seed) : call seed =
      ⟨⟨(repaired seed).value.1.1,(indexed seed).value.1,(repaired seed).value.1.2.1,
          (normal seed).value.1.1,(normal seed).value.1.2,(normal seed).value.2,(indexed seed).value.2.2⟩,
        units (up seed)+units (repaired seed)+units (indexed seed)+units (normal seed)+128,0⟩ := by
    have selected : (repaired seed).value.1.1=next.suffix := congrArg Prod.fst (actual seed).2
    have returned : (repaired seed).value.1.2.2=next.state.base.nextSlot := congrArg (fun row => row.2.2) (actual seed).2
    let index := PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) V.length
      (repaired seed).value.1.1 seed (repaired seed).value.2 (oldPositions seed)
    have sameIndex : index=indexed seed := by
      dsimp only [index,indexed]
      rw [cap,selected,cutoff]
    let dest := PaperWholeSpaceCacheMaintenance.normalize_read bits fuel (up seed).value.1
      (repaired seed).value.1.2.2 seed index.value.2.1
    have sameDest : dest=normal seed := by
      dsimp only [dest,normal]
      rw [upReply seed,returned,sameIndex]
    change (⟨⟨(repaired seed).value.1.1,index.value.1,(repaired seed).value.1.2.1,
        dest.value.1.1,dest.value.1.2,dest.value.2,index.value.2.2⟩,
      units (up seed)+units (repaired seed)+units index+units dest+128,0⟩ : Result PositionedReturn)=_
    rw [sameDest,sameIndex]
  have sameDone : finalRecords .done=rr .done := by
    simp only [finalRecords,put,ite_eq_right (show Bank.done≠Bank.certificate by decide)]
  have certificateFrame : PaperWholeSpaceEntry.CertificateFrame bits
      (records .certificate) (finalRecords .certificate) :=
    PaperIndexedWordFrame.keeps_trans _ (records .certificate) (rr .certificate)
      (finalRecords .certificate) searchDomain normalDomain
  refine ⟨next.suffix,dead,final.state,final.tip,finalRecords,finalCursors,pr',pc',rooted,⟨h,replay,finalModel⟩,
    cache,⟨live,finalRep⟩,finalInventory,doneCount,empty,?_,?_,outRoom,⟨rows.1,rows.2⟩,ordered,oldOnly,position',indexRep,indexKeys,indexLength,?_,?_,certificateFrame,?_⟩
  · change PaperWholeSpaceDoneInventory.OnlyDone bits (finalRecords .done)
    rw [sameDone]
    exact doneOnly
  · change (finalRecords .done).length+1<2^(width-2)
    rw [sameDone]
    exact doneRoom
  · intro seed
    have selected : (repaired seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot) :=
      (actual seed).2
    have reply : (normal seed).value.1=(final.state.base.nextSlot,final.tip) := (finalReply seed).2
    have retired : (indexed seed).value.1=dead := (positionModels seed).1
    change Models seed (call seed).value.banks finalRecords finalCursors ∧
      PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
      (call seed).value.suffix=next.suffix ∧ (call seed).value.dead=dead ∧
      (call seed).value.nextNode=final.state.base.certificate.next ∧
      (call seed).value.nextSlot=final.state.base.nextSlot ∧ (call seed).value.tip=final.tip
    rw [sameRun seed]
    refine ⟨(finalReply seed).1,(positionModels seed).2.2.1,(positionModels seed).2.2.2,?_,retired,?_,?_,?_⟩
    · exact congrArg Prod.fst selected
    · exact (congrArg (fun row => row.2.1) selected).trans frames.2.2.2.symm
    · exact congrArg Prod.fst reply
    · exact congrArg Prod.snd reply
  · have sum : (fun seed => units (call seed)) =
        (fun seed => units (up seed)+units (repaired seed)+units (indexed seed)+units (normal seed)+128) := by
      funext seed
      rw [sameRun seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
      PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 128]
    have joint := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add upPaid.2.2 repairMean) indexMean) normMean
    refine Nat.le_trans (Nat.add_le_add_right joint _) ?_
    change (2097152*(suffix.length+2+1)+128)*PaperAffineHash.samples width+
      (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width+
      (8388608*((remaining V kept).length+1))*PaperAffineHash.samples width+
      (2097152*(next.suffix.length+2+1)+8388864)*PaperAffineHash.samples width+
      128*PaperAffineHash.samples width≤
      (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
        2097152*(suffix.length+3)+2097152*(next.suffix.length+3)+
        8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro reference supported previously
    let legacy := StoredExecutable.update reference.base reference.done T supported input ins pivot y r position
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
    have matched := searchAgrees reference supported previously
    have upLaw := PaperCacheWordWalk.up_meaning (width:=width) bits T fuel tip (records .certificate)
      state.certificate.heap (nextCursors .certificate) hrep.certificate hc.certificate (by omega)
      (Nat.le_of_lt size) tipFits timeFits
    have saved : shifted.answer=(PaperActiveCache.ascend reference.base.certificate.heap T fuel tip).value := by
      have value : shifted.answer=(PaperActiveCache.ascend state.certificate.heap T fuel tip).value := upLaw.1
      have heap : state.certificate=reference.base.certificate := previously.fields.certificate
      rw [value,heap]
    let expectedTip := (PaperActiveCache.descend legacy.state.base.certificate.heap fuel
      (PaperActiveCache.ascend reference.base.certificate.heap T fuel tip).value).value
    have common : PaperWholeSpaceStoredFinish.Common next.state legacy.state := matched.2
    have target : down.answer=expectedTip := by
      have value : down.answer=(PaperActiveCache.descend next.state.base.certificate.heap fuel shifted.answer).value :=
        newObservation.1
      rw [value,saved,common.fields.certificate]
    have sameNorm := PaperWholeSpaceCacheAgreement.normalize_agrees next.state legacy.state common
      (kept++next.suffix) h logical down.answer ⟨cells',live',shape',shapeModel,currently⟩
    change next.suffix=legacy.suffix ∧ final.tip=(PaperCacheNormalize.normalize legacy.state expectedTip).tip ∧
      PaperWholeSpaceStoredFinish.Common final.state (PaperCacheNormalize.normalize legacy.state expectedTip).state
    rw [←target]
    exact ⟨matched.1,sameNorm.1,sameNorm.2⟩

theorem resume_positioned_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (oldClosed : Closed E V)
    (oldCount : Nat) (count : oldCount=(pre++pivot::suffix).length)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (oldPositions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (positionsModel : ∀ seed,PaperLinearDictionary.Model seed (oldPositions seed) pr)
    (positionsCursor : ∀ seed,(oldPositions seed).cursor=pc)
    (positionRep : PaperPositionWordModel.Rep bits pr position) (positionOnly : PaperWholeSpaceDoneInventory.OnlyDone bits pr)
    (vertexFits : ∀ v∈V,v<2^bits)
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    ∃ (selected dead : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors) (pr' : List PaperHashBuckets.Entry) (pc' : PaperLinearCursor.Cursor),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧ (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      dead=suffix.reverse.filter (fun v => decide (v∉selected)) ∧
      (∀ v,v∈dead ↔ v∈suffix ∧ v∉selected) ∧
      PrefixVisited.Positions (PositionStore.replace position kept.length suffix selected).1 (kept++selected) ∧
      PaperPositionWordModel.Rep bits pr' (PositionStore.replace position kept.length suffix selected).1 ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits pr' ∧ pr'.length≤(kept++selected).length ∧
      (∀ seed, Models seed (call seed).value.banks outRecords outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
        (call seed).value.suffix=selected ∧ (call seed).value.dead=dead ∧
        (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
        (call seed).value.tip=finalTip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+
          8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) := by
  obtain ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,
    doneCount,scratch,doneKeys,doneRoom,outRoom,rows,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost,
    certificateFrame,_⟩ :=
    resume_positioned_with_agreement (width:=width) bits ins E r pivot y V pre suffix input state done
      cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold
      hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot
      labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed oldCount count pr pc oldPositions
      positionsModel positionsCursor positionRep positionOnly vertexFits positionRoom
  exact ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,doneCount,
    scratch,doneKeys,doneRoom,outRoom,rows,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost,certificateFrame⟩

theorem resume_positioned_entry_support {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (oldClosed : Closed E V)
    (oldCount : Nat) (count : oldCount=(pre++pivot::suffix).length)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (oldPositions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (positionsModel : ∀ seed,PaperLinearDictionary.Model seed (oldPositions seed) pr)
    (positionsCursor : ∀ seed,(oldPositions seed).cursor=pc)
    (positionRep : PaperPositionWordModel.Rep bits pr position) (positionOnly : PaperWholeSpaceDoneInventory.OnlyDone bits pr)
    (vertexFits : ∀ v∈V,v<2^bits)
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    ∃ (selected dead : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors) (pr' : List PaperHashBuckets.Entry) (pc' : PaperLinearCursor.Cursor),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧ (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      dead=suffix.reverse.filter (fun v => decide (v∉selected)) ∧
      (∀ v,v∈dead ↔ v∈suffix ∧ v∉selected) ∧
      PrefixVisited.Positions (PositionStore.replace position kept.length suffix selected).1 (kept++selected) ∧
      PaperPositionWordModel.Rep bits pr' (PositionStore.replace position kept.length suffix selected).1 ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits pr' ∧ pr'.length≤(kept++selected).length ∧
      (∀ seed, Models seed (call seed).value.banks outRecords outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
        (call seed).value.suffix=selected ∧ (call seed).value.dead=dead ∧
        (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
        (call seed).value.tip=finalTip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+
          8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width := by
  obtain ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,
    doneCount,scratch,doneKeys,doneRoom,outRoom,rows,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost,_⟩ :=
    resume_positioned_with_certificate_frame (width:=width) bits ins E r pivot y V pre suffix input state done
      cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold
      hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot
      labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed oldCount count pr pc oldPositions
      positionsModel positionsCursor positionRep positionOnly vertexFits positionRoom
  exact ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,doneCount,
    scratch,doneKeys,doneRoom,outRoom,rows,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost⟩

theorem resume_positioned_ordered_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (oldClosed : Closed E V)
    (oldCount : Nat) (count : oldCount=(pre++pivot::suffix).length)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (oldPositions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (positionsModel : ∀ seed,PaperLinearDictionary.Model seed (oldPositions seed) pr)
    (positionsCursor : ∀ seed,(oldPositions seed).cursor=pc)
    (positionRep : PaperPositionWordModel.Rep bits pr position) (positionOnly : PaperWholeSpaceDoneInventory.OnlyDone bits pr)
    (vertexFits : ∀ v∈V,v<2^bits)
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    ∃ (selected dead : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors) (pr' : List PaperHashBuckets.Entry) (pc' : PaperLinearCursor.Cursor),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧ (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      dead=suffix.reverse.filter (fun v => decide (v∉selected)) ∧
      (∀ v,v∈dead ↔ v∈suffix ∧ v∉selected) ∧
      PrefixVisited.Positions (PositionStore.replace position kept.length suffix selected).1 (kept++selected) ∧
      PaperPositionWordModel.Rep bits pr' (PositionStore.replace position kept.length suffix selected).1 ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits pr' ∧ pr'.length≤(kept++selected).length ∧
      (∀ seed, Models seed (call seed).value.banks outRecords outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
        (call seed).value.suffix=selected ∧ (call seed).value.dead=dead ∧
        (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
        (call seed).value.tip=finalTip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+
          8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width := by
  obtain ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,
    doneCount,scratch,_,_,_,_,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost⟩ :=
    resume_positioned_entry_support (width:=width) bits ins E r pivot y V pre suffix input state done
      cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold
      hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot
      labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed oldCount count pr pc oldPositions
      positionsModel positionsCursor positionRep positionOnly vertexFits positionRoom
  exact ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,doneCount,
    scratch,ordered,stale,position',indexRep,indexKeys,indexLength,actual,cost⟩

theorem resume_positioned_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (oldClosed : Closed E V)
    (oldCount : Nat) (count : oldCount=(pre++pivot::suffix).length)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (oldPositions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (positionsModel : ∀ seed,PaperLinearDictionary.Model seed (oldPositions seed) pr)
    (positionsCursor : ∀ seed,(oldPositions seed).cursor=pc)
    (positionRep : PaperPositionWordModel.Rep bits pr position) (positionOnly : PaperWholeSpaceDoneInventory.OnlyDone bits pr)
    (vertexFits : ∀ v∈V,v<2^bits)
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let call := fun seed => resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    ∃ (selected dead : List Nat) (final : LeafMachine.State Nat) (finalTip : Nat)
        (outRecords : Records) (outCursors : Cursors) (pr' : List PaperHashBuckets.Entry) (pc' : PaperLinearCursor.Cursor),
      RootedOrder E' r V (kept++selected) ∧
      (∃ replay, Equiv replay (History.run E' 1 (kept++selected) (Size.initial r V)) ∧
        LeafMachine.Model final (kept++selected) replay) ∧
      PaperStoredRegistration.Cache final finalTip ∧ (∃ live, StoredRep bits outRecords final graph live) ∧
      CertificateInventory bits V outRecords final ∧ (outRecords .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      (∀ v,v∈dead ↔ v∈suffix ∧ v∉selected) ∧
      PrefixVisited.Positions (PositionStore.replace position kept.length suffix selected).1 (kept++selected) ∧
      PaperPositionWordModel.Rep bits pr' (PositionStore.replace position kept.length suffix selected).1 ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits pr' ∧ pr'.length≤(kept++selected).length ∧
      (∀ seed, Models seed (call seed).value.banks outRecords outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.position pr' ∧ (call seed).value.position.cursor=pc' ∧
        (call seed).value.suffix=selected ∧ (call seed).value.dead=dead ∧
        (call seed).value.nextNode=final.base.certificate.next ∧ (call seed).value.nextSlot=final.base.nextSlot ∧
        (call seed).value.tip=finalTip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+
          2097152*(suffix.length+3)+2097152*(selected.length+3)+
          8388608*((remaining V kept).length+1)+8389248)*PaperAffineHash.samples width := by
  obtain ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,
    doneCount,scratch,_,stale,position',indexRep,indexKeys,indexLength,actual,cost⟩ :=
    resume_positioned_ordered_returns (width:=width) bits ins E r pivot y V pre suffix input state done
      cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold
      hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot
      labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed oldCount count pr pc oldPositions
      positionsModel positionsCursor positionRep positionOnly vertexFits positionRoom
  exact ⟨selected,dead,final,finalTip,outRecords,outCursors,pr',pc',rooted,replay,cache,rep,inventory,doneCount,
    scratch,stale,position',indexRep,indexKeys,indexLength,actual,cost⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
