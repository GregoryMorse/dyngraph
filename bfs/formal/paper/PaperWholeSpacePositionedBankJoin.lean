module
public import PaperWholeSpaceResumeBankJoin
public import PaperWholeSpaceCacheCallPeak
public import PaperWholeSpaceTailReturnPoint

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. Bound ascent, correction and replay,
position maintenance, and descent/normalization on their actual returned
stores. Count the retained position bank during the certificate phases. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceGraphInventory (OnlyRows)
open PaperWholeSpaceCorrectionPoints (Within)
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperCertificateSpaceModel (dictionaryWords)
open PaperTimeClausesModel (graphSize)

theorem positioned_bank_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    (positionRoom : pr.length+2*(remaining V (pre++[pivot])).length<2^(width-2))
    (source : OrderCore.State Nat) (core : OrderCore.Model E r V (pre++pivot::suffix) source)
    (machineEq : state=source.machine.base) (doneEq : done=source.machine.done)
    (oldSupport : PaperGraphSupport.Support E V) (support : PaperGraphSupport.Support (Dynamic.update ins E pivot y) V)
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (certKeys : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (occupiedCert : (records .certificate).length≤27*graphSize E V+38)
    (occupiedDone : (records .done).length≤27*graphSize E V+38)
    (positionCount : pr.length≤(pre++pivot::suffix).length) (vertexRoom : V.length<2^bits) :
    let E' := Dynamic.update ins E pivot y
    let out := PaperRowWordModel.native graph.outgoing
    let inc := PaperRowWordModel.native graph.incoming
    ∀ seed, Within (350000*(graphSize E' V+1))
      (positionedPoints bits (pre.length+1) state.certificate.next state.nextSlot r pivot y V.length tip oldCount
        ins input out inc seed (old seed) (oldPositions seed)) ∧
      ∀ tree, Within (24000*(graphSize E' V+1)) (PaperWholeSpaceTreeTail.tailBankPoints bits r (pre.length+1) out seed
        (resume_positioned bits (pre.length+1) state.certificate.next state.nextSlot r pivot y V.length tip oldCount
          ins input out inc seed (old seed) (oldPositions seed)).value tree) := by
  subst state done
  let state := source.machine.base
  let done := source.machine.done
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
  let G := graphSize E' V
  have graphOld : graphSize E V≤G+1 := PaperWholeSpaceGraphBounds.old_graph ins E pivot y V hn
  have n : V.length≤G := by change V.length≤V.length+Size.arcs E' V; omega
  have doneFit : (records .done).length<2^(width-2) := by
    have margin := room .done
    omega
  have suffixSize : suffix.length≤V.length := Nat.le_trans
    (PaperCacheEvents.suffix_length E r V kept suffix oldClosed hr oldRoot) (List.length_filter_le _ _)
  have nextSize : next.suffix.length≤V.length := Nat.le_trans
    (PaperCacheEvents.suffix_length E' r V kept next.suffix closed hr rooted) (List.length_filter_le _ _)
  have oldOrder : (pre++pivot::suffix).length≤V.length := by
    apply ho.2.1.length_le_of_subset
    intro v member
    exact reachable_in E r V oldClosed hr v ((ho.2.2.1 v).mpr member)
  have newOrder : (kept++next.suffix).length≤V.length := by
    apply rooted.2.1.length_le_of_subset
    intro v member
    exact reachable_in E' r V closed hr v ((rooted.2.2.1 v).mpr member)
  have afterSeen : Ready E' r V (kept++next.suffix) h := by
    have nonempty : kept++next.suffix≠[] := by simp [kept]
    exact ready_equiv E' r V _ h _ (ready_prefix E' r V _ hr hn nonempty rooted.2.2.2) replay
  have searchKeys : PaperWholeSpaceEntry.OnlyCertificate bits (rr .certificate) :=
    PaperWholeSpaceEntry.keeps_certificate_domain bits (records .certificate) (rr .certificate) certKeys searchDomain
  have outAfter : OnlyRows bits V (rr .outgoing) := by rw [rows.1]; exact outKeys
  have inAfter : OnlyRows bits V (rr .incoming) := by rw [rows.2]; exact inKeys
  have occupied := PaperWholeSpaceResumeOccupancy.prefix_banks bits E' r V (kept++next.suffix) h next.state graph rr live
    afterSeen logical replay hr hn support hg stored inventory searchKeys scratch doneOnly outAfter inAfter
    (fun bank => (((actual (PaperAffineHash.sample width 0 0)).1 bank).1).words)
  have certSize : (rr .certificate).length≤27*G+38 := occupied .certificate
  have doneSize : (rr .done).length≤27*G+38 := occupied .done
  have upPeak := fun seed => PaperWholeSpaceCacheMaintenance.ascent_peak_with_calls bits T fuel tip
    (suffix.length+2) records cursors seed (old seed) (hold seed) hw upCounts upRoom doneFit
  have resumePeak := resume_bank_peak bits ins E r pivot y V pre suffix input source core cells order shape hm hd
    hr hn hy hkeep ha he hi graph hg oldSupport support records nextCursors banks afterUp hrep hc hmem heads
    owned legal canonical certKeys only hdone doneClosed hout hin outKeys inKeys outClosed inClosed occupiedCert occupiedDone
    hw size hpivot labels hx hinput ht hnext hslot room
  have indexPeak := PaperWholeSpacePositionInventory.maintain_bank_peak (width:=width) bits E E' r
    V kept suffix next.suffix h next.state graph live position pr pc rr rc (fun seed => (repaired seed).value.2)
    oldPositions positionsModel positionsCursor (fun seed => (actual seed).1) hr hn oldClosed closed oldRoot rooted
    replay logical stored oldIndex positionRep positionOnly hw size vertexFits time residueRoom (by omega) positionRoom
  have normPeak := PaperWholeSpaceCacheMaintenance.normalize_peak_with_calls (width:=width) bits fuel shifted.answer
    (next.suffix.length+2) V (kept++next.suffix) live h next.state graph rr newCursors
    (fun seed => (indexed seed).value.2.1) (fun seed => (positionModels seed).2.1) stored logical registered
    inventory.1 scratch hw size shiftedFits nextSlot callBudget nextRoom (by omega)
    ⟨cells',live',shape',shapeModel,shapeReplay,leaves,currently⟩
  have posCount : pr.length≤V.length := Nat.le_trans positionCount oldOrder
  have posCount' : pr'.length≤V.length := Nat.le_trans indexLength newOrder
  have addressRoom : 2^bits≤2^(width-2) := Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only
  intro seed
  have positionReturned : PaperLinearDictionary.Model seed (indexed seed).value.2.2 pr' :=
    (positionModels seed).2.2.1
  have positionFit := PaperLinearDictionary.room_bits seed (oldPositions seed) pr (positionsModel seed)
    (by omega) (by omega)
  have changedFit := PaperLinearDictionary.room_bits seed (indexed seed).value.2.2 pr' positionReturned
    (by omega) (by omega)
  have oldWords := (PaperCertificateSpaceDictionary.bound seed (oldPositions seed) pr (positionsModel seed) (by omega)).1
  have newWords := (PaperCertificateSpaceDictionary.bound seed (indexed seed).value.2.2 pr'
    positionReturned (by omega)).1
  have sameSuffix : (repaired seed).value.1.1=next.suffix := congrArg Prod.fst (actual seed).2
  have sameSlot : (repaired seed).value.1.2.2=next.state.base.nextSlot := congrArg (fun row => row.2.2) (actual seed).2
  have atTail : ∀ tree, Within (24000*(G+1)) (PaperWholeSpaceTreeTail.tailBankPoints bits r T
      (PaperRowWordModel.native graph.outgoing) seed
      (resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount ins input
        (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
        seed (old seed) (oldPositions seed)).value tree) := by
    intro tree
    let p := resume_positioned bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
      ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      seed (old seed) (oldPositions seed)
    let index := PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) V.length (repaired seed).value.1.1
      seed (repaired seed).value.2 (oldPositions seed)
    let norm := PaperWholeSpaceCacheMaintenance.normalize_read bits fuel shifted.answer next.state.base.nextSlot
      seed (indexed seed).value.2.1
    have indexedEq : index=indexed seed := by
      dsimp only [index,indexed]
      rw [cap,sameSuffix,cutoff]
    have positionEq : p.value.position=(indexed seed).value.2.2 := by
      change index.value.2.2=(indexed seed).value.2.2
      rw [indexedEq]
    have bankEq : p.value.banks=norm.value.2 := by
      change (PaperWholeSpaceCacheMaintenance.normalize_read bits fuel (up seed).value.1 (repaired seed).value.1.2.2
        seed index.value.2.1).value.2=norm.value.2
      rw [indexedEq,upReply seed,sameSlot]
    obtain ⟨cr,crCount,crRoom,crModel,liveModel⟩ := (normPeak seed).2.2
    have tailPos : PaperLinearDictionary.Model seed p.value.position pr' := by
      rw [positionEq]
      exact positionReturned
    have tailCert : PaperLinearDictionary.Model seed (p.value.banks .certificate) cr := by rw [bankEq]; exact crModel
    have tailDone : PaperLinearDictionary.Model seed (p.value.banks .done) (rr .done) := by rw [bankEq]; exact liveModel
    have tailRoom : pr'.length+1<2^(width-2) := by
      have h : 2^(bits+1)≤2^(width-2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at h
      omega
    have tail := PaperWholeSpaceTreeTail.tree_tail_bank_peak bits r T (PaperRowWordModel.native graph.outgoing)
      seed p.value tree pr' cr (rr .done) tailPos tailCert tailDone (by omega) tailRoom crRoom doneRoom
    exact PaperWholeSpaceCorrectionPoints.within_mono tail (by omega)
  refine ⟨?_,atTail⟩
  apply (positioned_bank_intervals bits T state.certificate.next state.nextSlot r pivot y V.length tip oldCount
    (350000*(G+1)) ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    seed (old seed) (oldPositions seed)).2
  refine ⟨?_,?_,?_,?_⟩
  · intro point member
    have used := upPeak seed point member
    change dictionaryWords (oldPositions seed)+point≤350000*(G+1)
    omega
  · intro point member
    have used : point≤345000*(G+1) := resumePeak seed point member
    change dictionaryWords (oldPositions seed)+point≤350000*(G+1)
    omega
  · change Within _ (PaperWholeSpacePositionInventory.maintainPoints bits T (oldCount-T) V.length
      (repaired seed).value.1.1 seed (repaired seed).value.2 (oldPositions seed))
    rw [cap,sameSuffix,cutoff]
    intro point member
    have used := indexPeak seed point member
    omega
  · change ∀ point ∈ PaperWholeSpaceCacheMaintenance.normalizePoints bits fuel (up seed).value.1 (repaired seed).value.1.2.2
      seed (PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) V.length (repaired seed).value.1.1
        seed (repaired seed).value.2 (oldPositions seed)).value.2.1,
      dictionaryWords (PaperWholeSpacePositionInventory.maintain bits T (oldCount-T) V.length (repaired seed).value.1.1
        seed (repaired seed).value.2 (oldPositions seed)).value.2.2+point≤350000*(G+1)
    rw [cap,sameSuffix,cutoff,upReply seed,sameSlot]
    intro point member
    have used := (normPeak seed).1 point member
    change dictionaryWords (indexed seed).value.2.2+point≤350000*(G+1)
    omega

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
