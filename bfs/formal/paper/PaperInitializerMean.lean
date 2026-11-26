module
public import PaperInitialSearchMean
public import PaperInitialDiscoveryMean
public import PaperPositionWordProgram
public import PaperBoundaryFillMean
public import PaperCacheJoinPhases
public import PaperInitializerDomains
public import PaperInitializerMemoCells
public import PaperInitializerIndex
public import PaperInitializerMemoMachine
public import PaperInitializerMemoRefine
public import PaperInitializerMemoSeed
public import PaperInitializerMemoAdvance
public import PaperInitializerMemoSearch
public import PaperInitializerMemoRun
public import PaperInitializerSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 complete initializer / LEX:extra:setup, thm:correct and thm:complexity.
Every variable-work phase consumes the preceding actual returned result.
Native list/array field operations use the existing standard RAM laws;
dictionary operations execute the existing retained-seed primitives.
The complete target is frozen before its new proof helpers are introduced. -/
namespace DynamicLexBFS.PaperInitializerMean
open PaperVerifierMeter PaperBankProgram PaperHashBuckets PaperHashChain PaperLinearCursor

structure Output where
  order : List Nat
  fields : PaperActiveJoinHead.State
  links : OrderLinks.Store Nat
  rank : RankStore.Store Nat
  boundaries : BoundaryArray.State
  count : Nat
  registered : Nat
  nextNode : Nat
  nextSlot : Nat
  tip : Nat

def boundary {width : Nat} (bits r : Nat) (order : List Nat) (seed : PaperAffineHash.Seed width)
    (scalar : PaperLinearDictionary.State) : Result (BoundaryArray.State × PaperLinearDictionary.State) :=
  let begun := PaperBoundaryProgram.push BoundaryArray.empty 1
  match order with
  | [] => ⟨(begun.value,scalar),units begun+64,0⟩
  | first::rest =>
    let filled := PaperRequestProgram.run seed (PaperBoundaryFillMean.program width bits r begun.value first 2 rest) scalar
    ⟨filled.value,units begun+units filled+64,0⟩

def root (width bits r : Nat) : Program width Nat :=
  .call .done (PaperPrefixScanWord.read width bits r) 64 (fun found =>
    .call .certificate (PaperCertificateWord.read width bits (found.getD 0)) 64 (fun node =>
      let parent := (node.map CertificateHeap.Node.parent).getD 0
      .halt (if parent=0 then found.getD 0 else parent) 64))

def cache (width bits r fuel slot : Nat) : Program width (Nat × Nat) :=
  bind (root width bits r) (fun start =>
    bind (lift .certificate (PaperCacheWordWalk.down width bits fuel start)) (fun tip =>
      lift .certificate (PaperCacheNormWord.program width bits slot tip)))

def execute {width : Nat} (bits r : Nat) (V : List Nat)
    (outgoing incoming : PaperRowWordModel.Native) (fresh : Table)
    (seed : PaperAffineHash.Seed width) (old : Stores) : Result Output :=
  let searched := PaperInitialSearchMean.execute bits r V outgoing incoming fresh seed old
  let order := searched.value.1.1
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) order
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 order
  let counted := PaperRecordingRecord.count order
  let registered := PaperRecordingRecord.count V
  let emptyPosition := PaperLinearHistory.create fresh
  let positioned := PaperRequestProgram.run seed (PaperPositionWordProgram.writes width bits 1 order []) emptyPosition.value
  let discovered := PaperInitialDiscoveryMean.execute bits r order outgoing fresh seed (searched.value.2 .outgoing)
  let filled := boundary bits r order seed discovered.value.tree.tables.scalar
  let cached := run seed (cache width bits r (registered.value+3) searched.value.1.2.2)
    (put searched.value.2 .outgoing discovered.value.outgoing)
  let tree : PaperTreeWordState.State :=
    {discovered.value.tree with tables := {discovered.value.tree.tables with scalar := filled.value.2}}
  let fields : PaperActiveJoinHead.State := ⟨cached.value.2,tree,positioned.value.2,outgoing,incoming⟩
  ⟨⟨order,fields,linked.value,ranked.value,filled.value.1,counted.value,registered.value,
      searched.value.1.2.1,cached.value.1.1,cached.value.1.2⟩,
    units searched+units linked+units ranked+units counted+units registered+units emptyPosition+
      units positioned+units discovered+units filled+units cached+512,0⟩

theorem boundary_mean {width : Nat} (bits r : Nat) (order : List Nat)
    (tree : CircularTree.State Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (models : ∀ seed,PaperLinearDictionary.Model seed (old seed) records)
    (control : ∀ seed,(old seed).cursor=c)
    (represented : PaperDynamicScalar.Rep bits records
      (PaperDynamicScalar.project tree (fun _ => false) (fun _ => false) (fun _ => none)))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v,v∈order → v<2^bits)
    (room : records.length+2*order.length<2^(width-2)) :
    ∃ nextCursor,
      (∀ seed,PaperLinearDictionary.Model seed (boundary bits r order seed (old seed)).value.2 records ∧
        (boundary bits r order seed (old seed)).value.2.cursor=nextCursor ∧
        (boundary bits r order seed (old seed)).value.1=
          (BoundaryResume.create r (fun v => (tree.level v).getD 0) order).1) ∧
      PaperAffineHash.mean (fun seed => units (boundary bits r order seed (old seed)))≤
        2097152*(order.length+1)*PaperAffineHash.samples width := by
  cases order with
  | nil =>
    refine ⟨c,fun seed => ⟨models seed,control seed,rfl⟩,?_⟩
    change PaperAffineHash.mean (fun (_ : PaperAffineHash.Seed width) => 128)≤_
    rw [PaperAffineHash.mean_constant]
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one]
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128]
    exact Nat.mul_le_mul_right _ (by decide : 128≤2097152)
  | cons first rest =>
    let begun := (PaperBoundaryProgram.push BoundaryArray.empty 1).value
    let client := PaperBoundaryFillMean.program width bits r begun first 2 rest
    let spec := PaperRequestProgram.meaning client c records
    have filled := PaperBoundaryFillMean.correct_mean (width:=width) bits r first 2 rest begun tree
      (fun _ => false) (fun _ => false) (fun _ => none) records c old models control represented hw hb
      (labels first List.mem_cons_self) (fun v hv => labels v (List.mem_cons_of_mem _ hv))
      (by simp only [List.length_cons] at room;omega)
    have source := PaperBoundaryProgram.run_refines r (fun v => (tree.level v).getD 0) begun first 2 rest
    have pushed := PaperBoundaryProgram.push_refines BoundaryArray.empty 1
    refine ⟨spec.cursor,?_,?_⟩
    · intro seed
      refine ⟨(filled.2.1 seed).1,(filled.2.1 seed).2.1,?_⟩
      change (PaperRequestProgram.run seed client (old seed)).value.1=_
      rw [(filled.2.1 seed).2.2,source.1]
      simp only [BoundaryResume.create]
      rw [←pushed.1]
    · have normalized : (fun seed => units (boundary bits r (first::rest) seed (old seed)))=
          (fun seed => units (PaperRequestProgram.run seed client (old seed))+128) := by
        funext seed
        change 64+units (PaperRequestProgram.run seed client (old seed))+64+0=
          units (PaperRequestProgram.run seed client (old seed))+128
        omega
      rw [normalized,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      have scalar : 1048576*(rest.length+1)+128≤2097152*((first::rest).length+1) := by
        simp only [List.length_cons];omega
      have scaled := Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar
      rw [Nat.add_mul] at scaled
      exact Nat.le_trans (Nat.add_le_add_right filled.2.2 _) (by
        simpa only [Nat.mul_comm (PaperAffineHash.samples width) 128] using scaled)

theorem root_meaning {width : Nat} (bits r : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (post : PaperStoredSearchRead.Post bits records state graph)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hr : r<2^bits) :
    let view := meaning (root width bits r) records cursors
    view.answer=PaperCacheWalk.rootHandle state r ∧ view.records=records ∧
      view.words=960 ∧ view.calls=10 ∧ view.answer<2^bits := by
  have doneRead := PaperPrefixScanWord.read_correct (width:=width) bits r (records .done) state.done
    (cursors .done) post.done (by omega) hr
  have leafBound : (state.done r).getD 0<2^bits := by
    cases found : state.done r with
    | none => exact Nat.two_pow_pos bits
    | some leaf => exact post.done_closed r leaf hr found
  have certificateRead := PaperCertificateWord.read_meaning (width:=width) bits ((state.done r).getD 0)
    (records .certificate) state.base.certificate.heap (cursors .certificate) post.certificate.certificate hw hsize leafBound
  have parentBound : ((state.base.certificate.heap ((state.done r).getD 0)).map CertificateHeap.Node.parent).getD 0<2^bits := by
    cases found : state.base.certificate.heap ((state.done r).getD 0) with
    | none => exact Nat.two_pow_pos bits
    | some node =>
      exact PaperCertificateWord.field_bound bits _ 1 (post.closed.certificate _ node leafBound found) (by decide)
  simp only [root,meaning,doneRead,put_same]
  have cursor : (put cursors .done (PaperLinearPolicy.choose (cursors .done) (records .done).length)) .certificate=
      cursors .certificate := by simp [PaperBankProgram.put]
  rw [cursor,certificateRead,put_same]
  refine ⟨rfl,rfl,by change 960=960;rfl,by change 10=10;rfl,?_⟩
  split
  · exact leafBound
  · exact parentBound

theorem descend_requests (heap : CertificateHeap.Heap Nat) (fuel i : Nat) :
    (PaperActiveCache.descend heap fuel i).requests≤fuel := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [PaperCacheWordSource.down_step]
    cases found : heap i with
    | none => change 1≤fuel+1;omega
    | some node =>
      rcases node with ⟨parent,born,data⟩
      cases data with
      | cell slot => change 1≤fuel+1;omega
      | done v time => change 1≤fuel+1;omega
      | branch kind time left right =>
        have tail := ih right
        change (PaperActiveCache.descend heap fuel right).requests+1≤fuel+1
        exact Nat.add_le_add_right tail 1

theorem cache_memo (bits : Nat) (before after : List Entry)
    (hb : 3≤bits) (frame : PaperCacheNormInstall.Frame bits before after) :
    PaperInitializerMemoCells.Frame bits before after := by
  intro q hregion
  apply frame q
  obtain ⟨v,hv,rfl⟩ := hregion
  rintro ⟨i,f,hi,hf,equal⟩
  have eight : 8≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) hb
  exact PaperWordKeys.pack_tag_ne bits 3 0 v 7 i f (Nat.two_pow_pos bits) hv hi (by omega) (by decide) equal

theorem cache_correct {width : Nat} (bits r fuel : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (post : PaperStoredSearchRead.Post bits records state graph)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (allocated : CertificateRecord.StoreBound state.base.certificate)
    (hw : 2*bits+3≤width) (hb : 3≤bits) (hr : r<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) :
    let walked := PaperActiveCache.descend state.base.certificate.heap fuel (PaperCacheWalk.rootHandle state r)
    let normalized := PaperCacheNormalize.normalize state walked.value
    let spec := meaning (cache width bits r fuel state.base.nextSlot) records cursors
    PaperStoredSearchRead.Post bits spec.records normalized.state graph ∧
      PaperPositionWordModel.Rep bits (spec.records .certificate) (fun _ => none) ∧
      spec.answer=(normalized.state.base.nextSlot,normalized.tip) ∧
      spec.words≤4096*(fuel+1) ∧ spec.calls≤64*(fuel+1) := by
  have eight : 8≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) hb
  let walked := PaperActiveCache.descend state.base.certificate.heap fuel (PaperCacheWalk.rootHandle state r)
  let normalized := PaperCacheNormalize.normalize state walked.value
  let a := meaning (root width bits r) records cursors
  have ra := root_meaning (width:=width) bits r records cursors state graph post hw (by omega) hr
  have pa : PaperStoredSearchRead.Post bits a.records state graph := by rw [ra.2.1];exact post
  let down := PaperCacheWordWalk.down width bits fuel (PaperCacheWalk.rootHandle state r)
  let singleDown := PaperRequestProgram.meaning down (a.cursors .certificate) (a.records .certificate)
  let b := meaning (lift .certificate down) a.records a.cursors
  have rb := PaperCacheWordWalk.down_meaning (width:=width) bits fuel (PaperCacheWalk.rootHandle state r)
    (a.records .certificate) state.base.certificate.heap (a.cursors .certificate)
    pa.certificate.certificate pa.closed.certificate hw (by omega) (by rw [←ra.1];exact ra.2.2.2.2)
  have sameB : b.records=records := by
    change put a.records .certificate singleDown.records=records
    rw [rb.2.1,put_same,ra.2.1]
  have pb : PaperStoredSearchRead.Post bits b.records state graph := by rw [sameB];exact post
  have tip : walked.value<2^bits := by rw [←rb.1];exact rb.2.2.1
  let norm := PaperCacheNormWord.program width bits state.base.nextSlot walked.value
  let singleNorm := PaperRequestProgram.meaning norm (b.cursors .certificate) (b.records .certificate)
  let c := meaning (lift .certificate norm) b.records b.cursors
  have rc := PaperCacheNormWord.correct (width:=width) bits walked.value (b.records .certificate) state
    (b.cursors .certificate) pb.certificate pb.closed allocated hw (by omega) tip slot
  have frames := PaperCacheNormSource.normalize_frames state walked.value allocated
  have finalPost : PaperStoredSearchRead.Post bits c.records normalized.state graph := by
    refine ⟨rc.represented,rc.closed,?_,?_,?_,?_,?_⟩
    · rw [frames.2.2.1]
      change PaperPositionWordModel.Rep bits ((put b.records .certificate singleNorm.records) .done) state.done
      simpa [PaperBankProgram.put,sameB] using post.done
    · rw [frames.2.2.1];exact post.done_closed
    · rw [frames.2.1,frames.2.2.1];exact post.visited
    · change PaperRowWordModel.Rep bits ((put b.records .certificate singleNorm.records) .outgoing) graph.outgoing
      simpa [PaperBankProgram.put,sameB] using post.outgoing
    · change PaperRowWordModel.Rep bits ((put b.records .certificate singleNorm.records) .incoming) graph.incoming
      simpa [PaperBankProgram.put,sameB] using post.incoming
  have finalMemo : PaperPositionWordModel.Rep bits (c.records .certificate) (fun _ => none) := by
    have oldMemo : PaperPositionWordModel.Rep bits (b.records .certificate) (fun _ => none) := by rw [sameB];exact memo
    exact PaperRegistrationPart.memo_transport bits (b.records .certificate) singleNorm.records (fun _ => none)
      oldMemo (cache_memo bits _ _ hb rc.frame)
  have normal : meaning (cache width bits r fuel state.base.nextSlot) records cursors=
      ⟨c.answer,c.records,c.cursors,a.words+(b.words+c.words),a.calls+(b.calls+c.calls)⟩ := by
    simp only [cache,meaning_bind]
    rw [ra.1]
    have reply := rb.1
    change b.answer=walked.value at reply
    rw [reply]
  dsimp only
  rw [normal]
  refine ⟨finalPost,finalMemo,rc.answer,?_,?_⟩
  · have sourceWords := PaperCacheWordSource.down_words state.base.certificate.heap fuel (PaperCacheWalk.rootHandle state r)
    have requests := descend_requests state.base.certificate.heap fuel (PaperCacheWalk.rootHandle state r)
    have bw : b.words≤512*(fuel+1)+128 := by
      change singleDown.words+128≤_
      have equal : singleDown.words=walked.words+448*walked.requests := rb.2.2.2.1
      change walked.words≤64*(walked.requests+1) at sourceWords
      change walked.requests≤fuel at requests
      omega
    have cw : c.words≤2048+128 := by
      change singleNorm.words+128≤_
      have bound : singleNorm.words≤2048 := rc.words
      omega
    have aw : a.words=960 := ra.2.2.1
    change a.words+(b.words+c.words)≤4096*(fuel+1)
    omega
  · have requests := descend_requests state.base.certificate.heap fuel (PaperCacheWalk.rootHandle state r)
    have bc : b.calls≤7*fuel+1 := by
      change singleDown.calls+1≤_
      have equal : singleDown.calls=7*walked.requests := rb.2.2.2.2
      change walked.requests≤fuel at requests
      omega
    have cc : c.calls≤16+1 := by
      change singleNorm.calls+1≤_
      have bound : singleNorm.calls≤16 := rc.calls
      omega
    have ac : a.calls=10 := ra.2.2.2.1
    change a.calls+(b.calls+c.calls)≤64*(fuel+1)
    omega

theorem cache_mean {width : Nat} (bits r fuel : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (post : PaperStoredSearchRead.Post bits records state graph)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (allocated : CertificateRecord.StoreBound state.base.certificate)
    (old : PaperAffineHash.Seed width → Stores) (models : ∀ seed,Models seed (old seed) records cursors)
    (hw : 2*bits+3≤width) (hb : 3≤bits) (hr : r<2^bits)
    (slot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1))
    (room : Room width records (64*(fuel+1))) :
    let client := cache width bits r fuel state.base.nextSlot
    let spec := meaning client records cursors
    (∀ seed,Models seed (run seed client (old seed)).value.2 spec.records spec.cursors ∧
      (run seed client (old seed)).value.1=spec.answer) ∧
      (∀ bank,(spec.records bank).length≤(records bank).length+64*(fuel+1)) ∧
      PaperAffineHash.mean (fun seed => units (run seed client (old seed)))≤
        33554432*(fuel+1)*PaperAffineHash.samples width := by
  let client := cache width bits r fuel state.base.nextSlot
  let spec := meaning client records cursors
  have checked := cache_correct (width:=width) bits r fuel records cursors state graph post memo allocated hw hb hr slot
  have controlled := PaperBankProgram.correct_mean (by omega : 2≤width) client old records cursors models (by
    intro bank
    have bound:=room bank
    have calls : spec.calls≤64*(fuel+1) := checked.2.2.2.2
    change (records bank).length+64*(fuel+1)<2^(width-2) at bound
    change (records bank).length+spec.calls<2^(width-2)
    omega)
  refine ⟨controlled.1,?_,?_⟩
  · intro bank
    exact Nat.le_trans (controlled.2.1 bank) (Nat.add_le_add_left checked.2.2.2.2 _)
  · have scalar : spec.words+262144*(spec.calls+1)≤33554432*(fuel+1) := by
      have words : spec.words≤4096*(fuel+1) := checked.2.2.2.1
      have calls : spec.calls≤64*(fuel+1) := checked.2.2.2.2
      omega
    exact Nat.le_trans controlled.2.2 (Nat.mul_le_mul_right _ scalar)


attribute [local irreducible] PaperInitialSearchMean.execute PaperInitialDiscoveryMean.execute PaperInitialSearchRun.program PaperBankProgram.meaning PaperBankProgram.run PaperRequestProgram.meaning PaperRequestProgram.run InitialSearch.search

theorem correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) (cursors : Cursors) (fresh : Table)
    (old : PaperAffineHash.Seed width → Stores)
    (given : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (records bank) ∧ (old seed bank).cursor=cursors bank)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (64*PaperInitialSearchFacts.volume graph V+256))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records records) (1048576*PaperInitialSearchFacts.volume graph V)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := PaperCachedInitialize.create succ pred r V
    let call := fun seed => execute bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    ∃ tr tc pr pc br bc,
      PaperStoredRegistration.Model E r V source.suffix source.state ∧
      PaperStoredSearchRead.Post bits br source.state.base.base.base.core.machine graph ∧
      PaperPositionWordModel.Rep bits (br .certificate) (fun _ => none) ∧
      PaperPositionWordModel.Rep bits pr source.state.base.base.base.core.globalOrder.position ∧
      PaperTreeWordState.Closed bits source.state.base.base.tree (fun _ => false) (fun _ => false) (fun _ => none) ∧
      tr.children.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      tr.roots.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      tr.scalar.length≤32*PaperInitialSearchFacts.volume graph V+2 ∧
      pr.length≤PaperInitialSearchFacts.volume graph V ∧
      (∀ bank,(br bank).length≤(PaperInitialSearchSeed.records records bank).length+65536*PaperInitialSearchFacts.volume graph V) ∧
      (∀ seed,PaperActiveJoinHead.Frame bits seed tr tc pr pc br bc (call seed).value.fields
          source.state.base.base.tree graph (fun _ => none) ∧
        (call seed).value.order=source.suffix ∧
        (call seed).value.links=source.state.base.base.base.core.globalOrder.links ∧
        (call seed).value.rank=source.state.base.base.base.rank ∧
        (call seed).value.boundaries=source.state.base.bounds ∧
        (call seed).value.count=source.state.base.base.base.core.globalOrder.count ∧
        (call seed).value.registered=source.state.base.base.base.core.registered ∧
        (call seed).value.nextNode=source.state.base.base.base.core.machine.base.certificate.next ∧
        (call seed).value.nextSlot=source.state.base.base.base.core.machine.base.nextSlot ∧
        (call seed).value.tip=source.state.tip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        281474976710656*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let initial := InitialSearch.search succ pred r V
  let order := initial.suffix
  let source := PaperCachedInitialize.create succ pred r V
  let B := PaperInitialSearchFacts.volume graph V
  let firstR := PaperInitialSearchSeed.records records
  let firstC := PaperInitialSearchSeed.cursors cursors
  let outNative := PaperRowWordModel.native graph.outgoing
  let inNative := PaperRowWordModel.native graph.incoming
  let searchProgram := PaperInitialSearchRun.program width bits r V outNative inNative
  let searchView := meaning searchProgram firstR firstC
  let searched := fun (seed : PaperAffineHash.Seed width) =>
    PaperInitialSearchMean.execute bits r V outNative inNative fresh seed (old seed)
  have positive : 1≤B := PaperInitialSearchFacts.positive graph V
  have countBound : V.length+1≤B := PaperInitialSearchFacts.count_bound graph V
  have numeric : 128*B+512<2^bits := by
    change 2*(64*B+256)<2^bits at wordRoom
    omega
  have smallWord : PaperMemberWordModel.Cell bits (16*B+64) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) wordRoom
  have bankRoom (bank : Bank) : (firstR bank).length+1048576*B<2^(width-2) := dictionaryRoom bank
  have capacity : 1048576*B<2^(width-2) := by
    have bound := bankRoom .certificate
    change 0+1048576*B<2^(width-2) at bound
    omega
  have searchRoom : Room width firstR (32768*B) := by
    intro bank
    have bound := bankRoom bank
    change (firstR bank).length+32768*B<2^(width-2)
    omega
  have searchLaw := PaperInitialSearchMean.correct_mean (width:=width) bits E r V graph hg support root unique
    records cursors fresh old given outRep outClosed inRep inClosed hw labels smallWord searchRoom
  have rooted : Completion.RootedOrder E r V order := searchLaw.1
  have machineModel : LeafMachine.Model initial.state order (History.run E 1 order (Size.initial r V)) := searchLaw.2.2.1
  have searchPost : PaperStoredSearchRead.Post bits searchView.records initial.state graph := searchLaw.2.2.2.1
  have searchActual (seed : PaperAffineHash.Seed width) :
      Models seed (searched seed).value.2 searchView.records searchView.cursors ∧
      (searched seed).value.1=(order,initial.state.base.certificate.next,initial.state.base.nextSlot) := searchLaw.2.2.2.2.1 seed
  have searchGrowth (bank : Bank) :
      (searchView.records bank).length≤(firstR bank).length+32768*B := searchLaw.2.2.2.2.2.1 bank
  have searchMean : PaperAffineHash.mean (fun seed => units (searched seed))≤34359738368*B*PaperAffineHash.samples width :=
    searchLaw.2.2.2.2.2.2
  have closed := PaperGraphSupport.support_closed E V support
  have subset : order⊆V := by
    intro v member
    exact Completion.reachable_in E r V closed root v ((rooted.2.2.1 v).mpr member)
  have orderLength : order.length≤V.length := rooted.2.1.length_le_of_subset subset
  have orderBound : order.length+1≤B := by omega
  have orderLabels (v : Nat) (member : v∈order) : v<2^bits :=
    PaperMemberWordModel.vertex_bound bits v (labels v (subset member))
  have rootLabel : r<2^bits := PaperMemberWordModel.vertex_bound bits r (labels r root)
  have widthBound : 2^bits≤2^width := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)
  let positionProgram := PaperPositionWordProgram.writes width bits 1 order []
  let positionView := PaperRequestProgram.meaning positionProgram ⟨0,0⟩ []
  let positioned := fun (seed : PaperAffineHash.Seed width) =>
    PaperRequestProgram.run seed positionProgram (PaperLinearHistory.create fresh).value
  have positionLaw := PaperInitializerIndex.positions (width:=width) bits order fresh (by omega) orderLabels
    (by omega) (by omega)
  let tree := (PaperInitialTree.create r succ order).value
  let discovered := fun (seed : PaperAffineHash.Seed width) =>
    PaperInitialDiscoveryMean.execute bits r order outNative fresh seed ((searched seed).value.2 .outgoing)
  have graphRoom : (searchView.records .outgoing).length+2<2^(width-2) := by
    have bound := bankRoom .outgoing
    have growth := searchGrowth .outgoing
    omega
  obtain ⟨tr,tc,graphCursor,childSize,rootSize,scalarSize,treeClosed,treeRelated,treeActual,treeMean⟩ :=
    PaperInitialDiscoveryMean.correct_mean (width:=width) bits E r V order graph hg support root unique rooted
      (searchView.records .outgoing) (searchView.cursors .outgoing) fresh
      (fun seed => (searched seed).value.2 .outgoing)
      (fun seed => ((searchActual seed).1 .outgoing).1) (fun seed => ((searchActual seed).1 .outgoing).2)
      searchPost.outgoing outClosed hw hb labels smallWord (by omega) graphRoom
  let filled := fun (seed : PaperAffineHash.Seed width) => boundary bits r order seed (discovered seed).value.tree.tables.scalar
  have scalarRep : PaperDynamicScalar.Rep bits tr.scalar
      (PaperDynamicScalar.project tree (fun _ => false) (fun _ => false) (fun _ => none)) :=
    (treeActual (PaperAffineHash.sample width 0 0)).1.represented.scalar
  obtain ⟨scalarCursor,boundActual,boundMean⟩ := boundary_mean (width:=width) bits r order tree tr.scalar tc.scalar
    (fun seed => (discovered seed).value.tree.tables.scalar)
    (fun seed => (treeActual seed).1.dictionaries.scalar) (fun seed => (treeActual seed).1.control.scalar)
    scalarRep hw hb orderLabels (by omega)
  let finalTC : PaperTreeWordState.Cursors := {tc with scalar := scalarCursor}
  let finishedTree := fun (seed : PaperAffineHash.Seed width) =>
    ({(discovered seed).value.tree with tables := {(discovered seed).value.tree.tables with scalar := (filled seed).value.2}} : PaperTreeWordState.State)
  have treePost (seed : PaperAffineHash.Seed width) : PaperTreeWordState.Post bits seed tr finalTC
      (finishedTree seed) tree (fun _ => false) (fun _ => false) (fun _ => none) := by
    have checked := (treeActual seed).1
    exact ⟨⟨checked.dictionaries.children,checked.dictionaries.roots,(boundActual seed).1⟩,
      ⟨checked.control.children,checked.control.roots,(boundActual seed).2.1⟩,checked.represented,checked.native⟩
  have memo : PaperPositionWordModel.Rep bits (searchView.records .certificate) (fun _ => none) :=
    PaperInitializerMemoRun.correct (width:=width) bits E r V graph hg support root unique firstR firstC rfl rfl
      outRep outClosed inRep inClosed hw labels smallWord
  obtain ⟨cells,slots,shape,certificateModel,shapeEq,doneRep⟩ := machineModel.2
  have allocated : CertificateRecord.StoreBound initial.state.base.certificate := certificateModel.certificate.allocated
  have counters := PaperInitializerDomains.search_counters E r V graph hg root unique
  have slotRoom : PaperMemberWordModel.Cell bits (initial.state.base.nextSlot+1) := by
    have bound : initial.state.base.nextSlot≤2*B+3 := counters.2
    change 2*(initial.state.base.nextSlot+1)<2^bits
    omega
  let cacheCursors := PaperBankProgram.put searchView.cursors .outgoing graphCursor
  let cacheInput := fun (seed : PaperAffineHash.Seed width) =>
    PaperBankProgram.put (searched seed).value.2 .outgoing (discovered seed).value.outgoing
  have cacheModels (seed : PaperAffineHash.Seed width) : Models seed (cacheInput seed) searchView.records cacheCursors := by
    intro bank
    cases bank with
    | outgoing =>
      simpa only [cacheInput,cacheCursors,PaperBankProgram.put,ite_true] using
        And.intro (treeActual seed).2.1 (treeActual seed).2.2
    | certificate => simpa [cacheInput,cacheCursors,PaperBankProgram.put] using (searchActual seed).1 .certificate
    | done => simpa [cacheInput,cacheCursors,PaperBankProgram.put] using (searchActual seed).1 .done
    | incoming => simpa [cacheInput,cacheCursors,PaperBankProgram.put] using (searchActual seed).1 .incoming
  have cacheRoom : Room width searchView.records (64*(V.length+3+1)) := by
    intro bank
    have bound := bankRoom bank
    have growth := searchGrowth bank
    change (searchView.records bank).length+64*(V.length+3+1)<2^(width-2)
    omega
  let cacheProgram := cache width bits r (V.length+3) initial.state.base.nextSlot
  let cacheView := meaning cacheProgram searchView.records cacheCursors
  let cached := fun (seed : PaperAffineHash.Seed width) => run seed cacheProgram (cacheInput seed)
  let walked := PaperActiveCache.descend initial.state.base.certificate.heap (V.length+3) (PaperCacheWalk.rootHandle initial.state r)
  let normalized := PaperCacheNormalize.normalize initial.state walked.value
  have cacheFacts := cache_correct (width:=width) bits r (V.length+3) searchView.records cacheCursors initial.state graph
    searchPost memo allocated (by omega) hb rootLabel slotRoom
  have cacheLaw := cache_mean (width:=width) bits r (V.length+3) searchView.records cacheCursors initial.state graph
    searchPost memo allocated cacheInput cacheModels (by omega) hb rootLabel slotRoom cacheRoom
  have sourceOrder : source.suffix=order := PaperInitializerSource.order succ pred r V
  have sourceMachine : source.state.base.base.base.core.machine=normalized.state := PaperInitializerSource.machine succ pred r V
  have sourceTree : source.state.base.base.tree=tree := PaperInitializerSource.tree succ pred r V
  have sourceIndices : source.state.base.base.base.core.globalOrder=(GlobalOrder.create order).1 :=
    PaperInitializerSource.indices succ pred r V
  have sourceRank : source.state.base.base.base.rank=(RankStore.create order).1 := PaperInitializerSource.rank succ pred r V
  have sourceRegistered : source.state.base.base.base.core.registered=V.length := PaperInitializerSource.registered succ pred r V
  have sourceBounds : source.state.base.bounds=(BoundaryResume.create r (fun v => (tree.level v).getD 0) order).1 :=
    PaperInitializerSource.boundaries succ pred r V
  have sourceTip : source.state.tip=normalized.tip := PaperInitializerSource.tip succ pred r V
  have normalizeFrames := PaperCacheNormSource.normalize_frames initial.state walked.value allocated
  have graphInputs := PaperGraphRead.row_inputs graph E hg
  have sourceModel : PaperStoredRegistration.Model E r V source.suffix source.state :=
    (PaperCachedInitialize.create_correct E succ pred r V graphInputs.1 graphInputs.2.1 graphInputs.2.2 closed root unique).1
  let linked := PaperActiveOrder.append (IndexedLinks.empty none) order
  let ranked := PaperOuterModel.rankWrite (fun _ => none) 1 order
  let counted := PaperRecordingRecord.count order
  let registered := PaperRecordingRecord.count V
  have nativeValues := PaperInitializerIndex.native order V
  have countV : (PaperRecordingRecord.count V).value=V.length := nativeValues.2.2.2
  let fields := fun (seed : PaperAffineHash.Seed width) =>
    (⟨(cached seed).value.2,finishedTree seed,(positioned seed).value.2,outNative,inNative⟩ : PaperActiveJoinHead.State)
  let call := fun (seed : PaperAffineHash.Seed width) => execute bits r V outNative inNative fresh seed (old seed)
  have searchAnswer (seed : PaperAffineHash.Seed width) :
      (PaperInitialSearchMean.execute bits r V outNative inNative fresh seed (old seed)).value.1=
        (order,initial.state.base.certificate.next,initial.state.base.nextSlot) := (searchActual seed).2
  have output (seed : PaperAffineHash.Seed width) :
      (call seed).value=⟨order,fields seed,linked.value,ranked.value,(filled seed).value.1,counted.value,V.length,
        initial.state.base.certificate.next,(cached seed).value.1.1,(cached seed).value.1.2⟩ := by
    dsimp only [call]
    simp only [execute,searchAnswer seed,countV]
    rfl
  have finalBanks (bank : Bank) :
      (cacheView.records bank).length≤(firstR bank).length+65536*B := by
    have growth : (cacheView.records bank).length≤(searchView.records bank).length+64*(V.length+3+1) := cacheLaw.2.1 bank
    have earlier := searchGrowth bank
    omega
  refine ⟨tr,finalTC,positionView.records,positionView.cursor,cacheView.records,cacheView.cursors,
    sourceModel,?_,cacheFacts.2.1,?_,?_,?_,?_,scalarSize,?_,finalBanks,?_,?_⟩
  · rw [sourceMachine];exact cacheFacts.1
  · rw [sourceIndices];exact positionLaw.1
  · rw [sourceTree];exact treeClosed
  · omega
  · omega
  · have bound : positionView.records.length≤order.length := positionLaw.2.1
    omega
  · intro seed
    rw [output seed]
    refine ⟨?_,sourceOrder.symm,?_,?_,?_,?_,sourceRegistered.symm,?_,?_,?_⟩
    · refine ⟨?_,(positionLaw.2.2.1 seed).1,(positionLaw.2.2.1 seed).2,(cacheLaw.1 seed).1,rfl,rfl⟩
      rw [sourceTree];exact treePost seed
    · rw [sourceIndices];exact nativeValues.1
    · rw [sourceRank];exact nativeValues.2.1
    · rw [sourceBounds];exact (boundActual seed).2.2
    · rw [sourceIndices];exact nativeValues.2.2.1
    · rw [sourceMachine];exact normalizeFrames.2.2.2.symm
    · rw [sourceMachine]
      exact congrArg Prod.fst ((cacheLaw.1 seed).2.trans cacheFacts.2.2.1)
    · rw [sourceTip]
      exact congrArg Prod.snd ((cacheLaw.1 seed).2.trans cacheFacts.2.2.1)
  · let fixed := units linked+units ranked+units counted+units registered+units (PaperLinearHistory.create fresh)+512
    have fixedBound : fixed≤65536*B := by
      have linksBound := (PaperActiveOrder.append_refines (IndexedLinks.empty none) order).2
      rw [OrderLinks.append_charge] at linksBound
      have rankBound := (PaperOuterModel.rankWrite_refines (fun _ => none) 1 order).2
      rw [RankStore.write_charge] at rankBound
      have countOrderBound := (PaperRecordingRecord.count_refines order).2
      have countVBound := (PaperRecordingRecord.count_refines V).2
      change units linked+units ranked+units counted+units registered+512+512≤65536*B
      change units linked≤256*(5*order.length)+64 at linksBound
      change units ranked≤32*(2*order.length)+64 at rankBound
      change units counted≤128*order.length+64 at countOrderBound
      change units registered≤128*V.length+64 at countVBound
      omega
    have cost (seed : PaperAffineHash.Seed width) : units (call seed)=
        units (searched seed)+units (positioned seed)+units (discovered seed)+units (filled seed)+units (cached seed)+fixed := by
      dsimp only [call]
      simp only [execute,searchAnswer seed,countV]
      change (units (searched seed)+units linked+units ranked+units counted+units registered+
        units (PaperLinearHistory.create fresh)+units (positioned seed)+units (discovered seed)+units (filled seed)+units (cached seed)+512)+0=
        units (searched seed)+units (positioned seed)+units (discovered seed)+units (filled seed)+units (cached seed)+fixed
      dsimp only [fixed]
      omega
    have meanEq : (fun seed => units (call seed))=
        (fun seed => units (searched seed)+units (positioned seed)+units (discovered seed)+units (filled seed)+units (cached seed)+fixed) :=
      funext cost
    rw [meanEq]
    simp only [PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have pscale := Nat.mul_le_mul_right (PaperAffineHash.samples width) (Nat.mul_le_mul_left 1048576 orderBound)
    have pmean : PaperAffineHash.mean (fun seed => units (positioned seed))≤1048576*(B*PaperAffineHash.samples width) :=
      Nat.le_trans positionLaw.2.2.2 (by simpa only [Nat.mul_assoc] using pscale)
    have bscale := Nat.mul_le_mul_right (PaperAffineHash.samples width) (Nat.mul_le_mul_left 2097152 orderBound)
    have bmean : PaperAffineHash.mean (fun seed => units (filled seed))≤2097152*(B*PaperAffineHash.samples width) :=
      Nat.le_trans boundMean (by simpa only [Nat.mul_assoc] using bscale)
    have fuelBound : V.length+3+1≤4*B := by omega
    have cscale := Nat.mul_le_mul_right (PaperAffineHash.samples width) (Nat.mul_le_mul_left 33554432 fuelBound)
    have cmean : PaperAffineHash.mean (fun seed => units (cached seed))≤134217728*(B*PaperAffineHash.samples width) :=
      Nat.le_trans cacheLaw.2.2 (by
        calc
          33554432*(V.length+3+1)*PaperAffineHash.samples width≤33554432*(4*B)*PaperAffineHash.samples width := cscale
          _=134217728*(B*PaperAffineHash.samples width) := by
            rw [←Nat.mul_assoc 33554432 4 B,Nat.mul_assoc])
    have tmean : PaperAffineHash.mean (fun seed => units (discovered seed))≤1073741824*(B*PaperAffineHash.samples width) := by
      simpa only [Nat.mul_assoc] using treeMean
    have smean : PaperAffineHash.mean (fun seed => units (searched seed))≤34359738368*(B*PaperAffineHash.samples width) := by
      simpa only [Nat.mul_assoc] using searchMean
    have fmean : PaperAffineHash.samples width*fixed≤65536*(B*PaperAffineHash.samples width) := by
      have scaled := Nat.mul_le_mul_right (PaperAffineHash.samples width) fixedBound
      simpa only [Nat.mul_assoc,Nat.mul_comm (PaperAffineHash.samples width) fixed] using scaled
    change _≤281474976710656*B*PaperAffineHash.samples width
    rw [Nat.mul_assoc]
    omega

end DynamicLexBFS.PaperInitializerMean
