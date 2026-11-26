module
public import PaperWholeSpaceReplayEnding
public import PaperWholeSpaceActiveSearch
public import PaperCacheWordWalk

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000

/-! LEX:extra:cache and S03.maintenance. The saved pre-cut branch handle
is the starting point of the rightmost descent on the repaired heap.
Both walks are charged against their own suffix. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperCacheEvents PaperCacheWalk
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperVerifierMeter
open PaperBankProgram PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

theorem cache_walks (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre before after : List Nat) (old new : CertificateMachine.State Nat)
    (oldCells newCells : Nat → List Nat) (oldOrder newOrder : List Nat) (oldShape newShape : Shape Nat)
    (tip : Nat) (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (keeps : y∉pre++[pivot])
    (oldClosed : Closed E V) (newClosed : Closed (Dynamic.update ins E pivot y) V)
    (oldRooted : RootedOrder E r V (pre++pivot::before))
    (newRooted : RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++after))
    (oldModel : CertificateMachine.Model old oldCells oldOrder oldShape)
    (newModel : CertificateMachine.Model new newCells newOrder newShape)
    (oldReplay : Equiv (interpret oldCells oldShape) (History.run E 1 (pre++pivot::before) (Size.initial r V)))
    (newReplay : Equiv (interpret newCells newShape)
      (History.run (Dynamic.update ins E pivot y) 1 ((pre++[pivot])++after) (Size.initial r V)))
    (oldTip : PaperStoredRegistration.Tip oldShape tip)
    (earlier : PaperHeapFrame.Before (pre.length+1) old.certificate.heap new.certificate.heap)
    (endShape : Ending newShape (last newShape)) :
    let T := pre.length+1
    let fuel := V.length+3
    let up := PaperActiveCache.ascend old.certificate.heap T fuel tip
    let down := PaperActiveCache.descend new.certificate.heap fuel up.value
    up.value=PaperCacheAscent.anchor T oldShape ∧ up.requests≤before.length+2 ∧
      units up≤1536*(before.length+2)+64 ∧
      down.value=last newShape ∧ Ending newShape down.value ∧ down.requests≤after.length+2 ∧
      units down≤1536*(after.length+2)+64 := by
  let T := pre.length+1
  let fuel := V.length+3
  let E' := Dynamic.update ins E pivot y
  let up := PaperActiveCache.ascend old.certificate.heap T fuel tip
  let down := PaperActiveCache.descend new.certificate.heap fuel up.value
  have positive : 0<T := by dsimp [T]; omega
  have nontrivial := PaperCachedRepair.active_nontrivial E r pivot y V pre before hr hy oldRooted keeps
  have oldChrono : Fringe.Chronological 0 (interpret oldCells oldShape) :=
    (Fringe.chronological_equiv _ _ oldReplay 0).mpr (Fringe.recorded_chronological E r V _)
  have oldHeight : height (interpret oldCells oldShape)≤V.length+2 := by
    rw [height_equiv oldReplay]
    exact (rooted_data E r V _ hr hn oldClosed oldRooted).1
  have ascending : up.value=PaperCacheAscent.anchor T oldShape ∧
      up.requests≤before.length+2 ∧ units up≤1536*(before.length+2)+64 := by
    have sem := PaperActiveCache.ascend_refines old.certificate.heap T fuel tip
    have walk := PaperCacheAscent.ascend_correct old.certificate.heap T oldCells oldShape 0 0 fuel
      oldModel.certificate.stored oldChrono positive
      (by have h := later_le_height T (interpret oldCells oldShape); dsimp [fuel]; omega)
    rw [PaperCachePath.tip_last oldShape tip oldTip] at walk
    have events := recorded_later E r V pre (pivot::before) (interpret oldCells oldShape)
      hn nontrivial oldRooted.2.2.2 oldReplay
    simp only [List.length_cons] at events
    change later T (interpret oldCells oldShape)≤before.length+1 at events
    refine ⟨sem.1.trans walk.1,?_,?_⟩
    · change (PaperActiveCache.ascend old.certificate.heap T fuel tip).requests≤_
      rw [sem.2.2,walk.2.1]
      omega
    · exact Nat.le_trans sem.2.1 (by have charge := walk.2.2; omega)
  have sameRoot : root newShape=root oldShape := by
    obtain ⟨i,left,right,eq⟩ := recorded_root E r V _ oldCells oldShape nontrivial oldReplay
    rw [eq] at oldModel ⊢
    simpa only [CertificateHeap.root] using
      PaperCachePath.root_preserved T old.certificate new.certificate i .root 0 left right newShape
        oldModel.certificate newModel.certificate newModel.footprint earlier positive
  have newChrono : Fringe.Chronological 0 (interpret newCells newShape) :=
    (Fringe.chronological_equiv _ _ newReplay 0).mpr (Fringe.recorded_chronological E' r V _)
  have pivotFresh : pivot∉pre := by
    intro hv
    exact (List.nodup_append.mp oldRooted.2.1).2.2 pivot hv pivot List.mem_cons_self rfl
  have curReplay : Equiv (interpret newCells newShape) (History.run E' 1 (pre++pivot::after) (Size.initial r V)) := by
    simpa only [List.append_assoc,List.singleton_append] using newReplay
  have sameCut : Equiv (History.cut (T-1) (interpret oldCells oldShape))
      (History.cut (T-1) (interpret newCells newShape)) := by
    have left := StoredPrefix.cut_prefix E r V pre (pivot::before) _ oldReplay
    have right := StoredPrefix.cut_prefix E' r V pre (pivot::after) _ curReplay
    rw [← Dynamic.prefix_before_tail ins E pivot y 1 pre (Size.initial r V) pivotFresh] at right
    simpa only [T,Nat.add_sub_cancel] using left.trans right.symm
  have oldEnd := recorded_end E r V _ (interpret oldCells oldShape) hn nontrivial oldRooted.2.2.2 oldReplay
  obtain ⟨part,right,sameAnchor,low,sameLater⟩ :=
    PaperCachePath.align T positive old.certificate.heap new.certificate.heap oldCells newCells oldShape newShape
      0 0 oldModel.certificate.stored newModel.certificate.stored newChrono earlier sameRoot sameCut oldEnd
  have newHeight : height (interpret newCells newShape)≤V.length+2 := by
    rw [height_equiv newReplay]
    exact (rooted_data E' r V _ hr hn newClosed newRooted).1
  have descending := descend_ending new.certificate.heap newCells newShape part up.value fuel
    newModel.certificate.stored right (ascending.1.trans sameAnchor.symm)
    (by have h := PaperCachePath.path_height newCells newShape part right; dsimp [fuel]; omega) endShape
  have valid : Execution.Valid E' r [] 1 (pre++pivot::after) (Size.initial r V) := by
    simpa only [List.append_assoc,List.singleton_append] using newRooted.2.2.2
  have events := recorded_later E' r V pre (pivot::after) (interpret newCells newShape) hn nontrivial valid curReplay
  simp only [List.length_cons] at events
  change later T (interpret newCells newShape)≤after.length+1 at events
  have partHeight := low_height T (interpret newCells part) low
  have limit : height (interpret newCells part)≤after.length+2 := by omega
  have reads : down.requests≤after.length+2 := by
    dsimp only [down]
    rw [descending.2.2.1]
    exact limit
  have work : units down≤1536*(after.length+2)+64 := by
    exact Nat.le_trans descending.2.2.2 (by omega)
  exact ⟨ascending.1,ascending.2.1,ascending.2.2,descending.1,descending.2.1,reads,work⟩

theorem active_search_cache_walks_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) ∧
      (∀ (reference : LeafMachine.State Nat) (supported : StoredExecutable.Supported reference.base),
        PaperWholeSpaceStoredFinish.Common ⟨state,reference.visited,done⟩ reference →
        let oldRun := StoredExecutable.update reference.base reference.done T supported input ins pivot y r position
          (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
        next.suffix=oldRun.suffix ∧ PaperWholeSpaceStoredFinish.Common next.state oldRun.state) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,frame,tailSlot,tailRoom,residueRoom,doneOnly,doneRoom,outRoom,rows,certificateFrame,agrees,ending⟩ :=
    active_search_with_agreement (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  obtain ⟨cells',live',shape',newModel,newReplay,leaves,endShape⟩ := ending
  obtain ⟨live,stored⟩ := representation
  have both := cache_walks ins E r pivot y V pre suffix next.suffix state next.state.base cells cells' order live'
    shape shape' tip hr hn hy hkeep oldClosed closed ho rooted hm newModel he (newReplay.trans replay)
    oldTip frame endShape
  have up := PaperCacheWordWalk.up_meaning (width:=width) bits (pre.length+1) (V.length+3) tip (records .certificate)
    state.certificate.heap (cursors .certificate) hrep.certificate hc.certificate (by omega)
    (Nat.le_of_lt size) tipFits (by omega)
  let view := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits (pre.length+1) (V.length+3) tip)
    (cursors .certificate) (records .certificate)
  have down := PaperCacheWordWalk.down_meaning (width:=width) bits (V.length+3) view.answer (outRecords .certificate)
    next.state.base.certificate.heap (outCursors .certificate) stored.word.certificate.certificate
    stored.word.closed.certificate (by omega) (Nat.le_of_lt size) up.2.2.1
  refine ⟨next,outRecords,outCursors,valid,terminal,covers,model,⟨live,stored⟩,inventory,doneCount,
    actual,expected,scratch,rooted,replay,up.1.trans both.1,up.2.1,?_,down.2.1,?_,down.2.2.1,tailSlot,tailRoom,residueRoom,doneOnly,doneRoom,outRoom,rows,
    certificateFrame,agrees,cells',live',shape',newModel,newReplay,leaves,?_⟩
  · rw [up.2.2.2.2]
    exact Nat.mul_le_mul_left _ both.2.1
  · change (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits (V.length+3) view.answer)
      (outCursors .certificate) (outRecords .certificate)).calls≤_
    rw [down.2.2.2.2, show view.answer=_ from up.1]
    exact Nat.mul_le_mul_left _ both.2.2.2.2.2.1
  · change Ending shape' (PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits (V.length+3) view.answer)
      (outCursors .certificate) (outRecords .certificate)).answer
    rw [down.1, show view.answer=_ from up.1]
    exact both.2.2.2.2.1

theorem active_search_cache_walks_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,doneOnly,doneRoom,outRoom,rows,certificateFrame,_,ending⟩ :=
    active_search_cache_walks_with_agreement (width:=width) bits ins E r pivot y V pre suffix input
      state done cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors
      old hold hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size
      hpivot labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,doneOnly,doneRoom,outRoom,rows,certificateFrame,ending⟩

theorem active_search_cache_walks_with_entry_support {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,doneOnly,doneRoom,outRoom,rows,_,ending⟩ :=
    active_search_cache_walks_with_certificate_frame (width:=width) bits ins E r pivot y V pre suffix input
      state done cells order shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors
      old hold hrep hc hmem heads owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size
      hpivot labels hx hinput ht hnext hslot room tip oldTip tipFits oldClosed
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,doneOnly,doneRoom,outRoom,rows,ending⟩

theorem active_search_cache_walks_with_residue_room {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,_,_,_,_,ending⟩ :=
    active_search_cache_walks_with_entry_support (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room tip oldTip tipFits oldClosed
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,
    residueRoom,ending⟩

theorem active_search_cache_walks_with_room {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,_,ending⟩ :=
    active_search_cache_walks_with_residue_room (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room tip oldTip tipFits oldClosed
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,tailSlot,tailRoom,ending⟩

theorem active_search_cache_walks {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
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
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    let fuel := V.length+3
    let up := PaperRequestProgram.meaning (PaperCacheWordWalk.up width bits T fuel tip)
      (cursors .certificate) (records .certificate)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      let down := PaperRequestProgram.meaning (PaperCacheWordWalk.down width bits fuel up.answer)
        (outCursors .certificate) (outRecords .certificate)
      up.answer=PaperCacheAscent.anchor T shape ∧ up.records=records .certificate ∧
      up.calls≤7*(suffix.length+2) ∧ down.records=outRecords .certificate ∧
      down.calls≤7*(next.suffix.length+2) ∧ down.answer<2^bits ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' down.answer := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,_,_,ending⟩ :=
    active_search_cache_walks_with_room (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room tip oldTip tipFits oldClosed
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,representation,inventory,doneCount,
    actual,expected,scratch,rooted,replay,anchor,upRecords,upCalls,downRecords,downCalls,tipBound,ending⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
