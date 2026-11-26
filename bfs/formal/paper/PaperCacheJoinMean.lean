module
public import PaperCacheJoinPhases

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / LEX:thm:correct, LEX:extra:cache and LEX:thm:complexity.
The OLD cache drives actual ascent; the SAME primary/cleanup/boundary
execution supplies descent's certificate and normalization's registers.
Every phase consumes actual replies and returned tables on one retained seed.
All walk/domain/state/cost facts are derived, never future input contracts. -/
namespace DynamicLexBFS.PaperCacheJoinMean
open History Completion CertificateHeap IndexedCost PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperActiveJoinHead PaperTreeCallGrowth

attribute [local irreducible] PaperBoundaryJoinMean.execute PaperRequestProgram.run PaperRequestProgram.meaning
attribute [local irreducible] PaperActiveCore.rank CircularRawUpdate.update PaperCacheJoinState.raw
attribute [local irreducible] PaperActiveCache.ascend PaperActiveCache.descend PaperCacheNormalize.normalize

structure Output where
  body : PaperBoundaryJoinMean.Output
  tip : Nat

def complete (old : PaperBoundaryJoinMean.Output) (certificate : PaperLinearDictionary.State) (slot : Nat) :
    PaperBoundaryJoinMean.Output :=
  {old with core := {old.core with
    fields := {old.core.fields with banks := PaperBankProgram.put old.core.fields.banks .certificate certificate},
    nextSlot := slot}}

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y tip count registered next slot : Nat)
    (links : OrderLinks.Store Nat) (rank : RankStore.Store Nat) (boundaries : BoundaryArray.State)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : Result Output :=
  let probe := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) old.position
  let up := PaperRequestProgram.run seed (PaperCacheWordWalk.up width bits (probe.value.1.getD 0) (registered+3) tip)
    (old.banks .certificate)
  let active := PaperBoundaryJoinMean.execute bits ins r x y count registered next slot links rank boundaries seed
    {old with
      position := probe.value.2,
      banks := PaperBankProgram.put old.banks .certificate up.value.2}
  let down := PaperRequestProgram.run seed (PaperCacheWordWalk.down width bits (registered+3) up.value.1)
    (active.value.core.fields.banks .certificate)
  let normalized := PaperRequestProgram.run seed
    (PaperCacheNormWord.program width bits active.value.core.nextSlot down.value.1) down.value.2
  ⟨⟨complete active.value normalized.value.2 normalized.value.1.1,normalized.value.1.2⟩,
    units probe+units up+units active+units down+units normalized+512,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y tip : Nat) (V pre post : List Nat) (state : CircularCore.State Nat) (boundaries : BoundaryArray.State) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (boundaryModel : BoundaryArray.Model boundaries
      (BoundaryTrace.build r (LevelValues.level (CircularCore.project r state)) (pre++x::post)))
    (cache : PaperStoredRegistration.Cache state.base.core.machine tip)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) state.tree graph bounds)
    (hposition : PaperPositionWordModel.Rep bits pr state.base.core.globalOrder.position)
    (hcertificate : PaperMachineWord.Rep bits (records .certificate) state.base.core.machine.base)
    (cc : PaperMachineWord.Closed bits state.base.core.machine.base)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.core.machine.done)
    (treeClosed : PaperTreeWordState.Closed bits state.tree (fun _ => false) (fun _ => false) bounds)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing) (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (edgeLabels : ∀ p v,v∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits v)
    (nextOut : graph.outgoing.nextId+1<2^bits) (nextIn : graph.incoming.nextId+1<2^bits)
    (headLevel : (state.tree.level x).getD 0+1<2^bits)
    (timeRoom : pre.length+2+PaperActiveJoinSource.budget ins graph x y V pre<2^bits)
    (nodeRoom : state.base.core.machine.base.certificate.next+2*PaperActiveJoinSource.budget ins graph x y V pre+6<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.core.machine.base.nextSlot+2*PaperActiveJoinSource.budget ins graph x y V pre+8))
    (childRoom : state.tree.children.nextId+8*PaperActiveJoinSource.budget ins graph x y V pre+16<2^bits)
    (rootRoom : state.tree.roots.nextId+4*PaperActiveJoinSource.budget ins graph x y V pre+8<2^bits)
    (dictionaryRoom : PaperBankProgram.Room width records (1048576*PaperActiveJoinSource.budget ins graph x y V pre))
    (treeRoom : PaperTreeCallGrowth.Room width tr (512*PaperActiveJoinSource.budget ins graph x y V pre))
    (positionRoom : pr.length+64*PaperActiveJoinSource.budget ins graph x y V pre<2^(width-2)) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
    let stages := PaperCacheJoinSource.context state boundaries hs ins r x y tip graph
    let final := stages.state
    let edited := (PaperGraphIndex.edit ins graph x y).value
    let U := remaining V (pre++[x])
    let call := fun seed => execute bits ins r x y tip state.base.core.globalOrder.count state.base.core.registered
      state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
      state.base.rank boundaries seed (old seed)
    ∃ br bc nt nd np npc,
      PaperStoredRegistration.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) final ∧
      PaperStoredSearchRead.Post bits br final.base.base.base.core.machine ctx.graph ∧
      PaperPositionWordModel.Rep bits np final.base.base.base.core.globalOrder.position ∧
      PaperTreeWordState.Closed bits final.base.base.tree (fun _ => false) (fun _ => false) bounds ∧
      (∀ seed,Frame bits seed nt nd np npc br bc (call seed).value.body.core.fields final.base.base.tree ctx.graph bounds ∧
        (call seed).value.body.suffix=ctx.suffix ∧ (call seed).value.body.deleted=stages.raw.deleted ∧
        (call seed).value.body.boundaries=final.base.bounds ∧
        (call seed).value.body.core.links=final.base.base.base.core.globalOrder.links ∧
        (call seed).value.body.core.rank=final.base.base.base.rank ∧
        (call seed).value.body.core.count=final.base.base.base.core.globalOrder.count ∧
        (call seed).value.body.core.nextNode=final.base.base.base.core.machine.base.certificate.next ∧
        (call seed).value.body.core.nextSlot=final.base.base.base.core.machine.base.nextSlot ∧
        (call seed).value.tip=final.tip) ∧
      (∀ bank,(br bank).length≤(records bank).length+65536*PaperActiveJoinSource.budget ins graph x y V pre+16) ∧
      np.length≤pr.length+2*PaperActiveJoinSource.budget ins graph x y V pre ∧
      Growth tr nt (256*PaperActiveJoinSource.budget ins graph x y V pre) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤36028797018963968*
        (U.length+mass (fun v => (PaperFirstHitPass.neighbors edited.outgoing v).length) U+
          mass (fun v => (PaperFirstHitPass.neighbors edited.incoming v).length) U)*PaperAffineHash.samples width := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let stages := PaperCacheJoinSource.context state boundaries hs ins r x y tip graph
  let machine := stages.raw.state.base.base.core.machine
  let final := stages.state
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let fuel := state.base.core.registered+3
  have positive : 1≤B := by dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  have sourceFacts := PaperCacheJoinSource.correct ins E r x y tip V pre post state boundaries graph hm hg boundaryModel cache
    hr hn hy hkeep ha closed
  have rawModel : PaperLexCore.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) stages.raw.state := sourceFacts.1
  have cachedModel : PaperStoredRegistration.Model (Dynamic.update ins E x y) r V ((pre++[x])++ctx.suffix) final := sourceFacts.2.1
  have reads : stages.up.requests+stages.down.requests≤2*(remaining V (pre++[x])).length+4 := sourceFacts.2.2.1
  have sizeB : (remaining V (pre++[x])).length+1≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
  have readBudget : stages.up.requests+stages.down.requests+2≤6*B := by omega
  have sourceMachine : machine=(PaperActiveJoinSource.search state hs ins r x y graph).state :=
    PaperCacheJoinState.raw_machine state boundaries hs ins r x y graph
  have counters := PaperCacheJoinCounters.actual_growth ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  have rawSlotProjection := congrArg (fun s : LeafMachine.State Nat => s.base.nextSlot) sourceMachine
  have slotGrowth : machine.base.nextSlot≤state.base.core.machine.base.nextSlot+2*B+2 := by
    rw [rawSlotProjection];exact counters.2
  have slotFits : PaperMemberWordModel.Cell bits (machine.base.nextSlot+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) slotRoom
  obtain ⟨rawCells,rawOrder,rawShape,rawBase,rawReplay,rawDone⟩ := rawModel.core.core.core.core.machine.2
  have allocated : CertificateRecord.StoreBound machine.base.certificate := rawBase.certificate.allocated
  have plain : ∀ v,v∈V → v<2^bits := fun v hv => PaperMemberWordModel.vertex_bound bits v (labels v hv)
  have entry := PaperBoundaryJoinSource.derive ins E r x y V pre post state boundaries graph hm hg boundaryModel hr hn hy hkeep ha closed
  have tipBound : tip<2^bits := by
    have h:=PaperCacheJoinSource.tip_bound state.base.core.machine tip cache
    change state.base.core.machine.base.certificate.next+2*B+6<2^bits at nodeRoom
    omega
  have cutoffBound : ctx.cutoff<2^bits := by
    have h : ctx.cutoff=pre.length+1 := entry.1
    change pre.length+2+B<2^bits at timeRoom
    omega
  change PaperBankProgram.Room width records (1048576*B) at dictionaryRoom
  change pr.length+64*B<2^(width-2) at positionRoom
  let getter := PaperPrefixScanWord.read width bits x
  let probeSpec := PaperRequestProgram.meaning getter pc pr
  let probed := fun seed => PaperRequestProgram.run seed getter (old seed).position
  have meaning := PaperPrefixScanWord.read_correct (width:=width) bits x pr state.base.core.globalOrder.position pc
    hposition (by omega) (plain x entry.2.1)
  have probeLaw := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).position) pc pr
    (fun seed => (hold seed).position) (fun seed => (hold seed).position_cursor)
    (by have calls : probeSpec.calls=1 := congrArg (fun view => view.calls) meaning;change pr.length+probeSpec.calls<_;omega)
  let upClient := PaperCacheWordWalk.up width bits ctx.cutoff fuel tip
  let upSpec := PaperRequestProgram.meaning upClient (cursors .certificate) (records .certificate)
  let rising := fun seed => PaperRequestProgram.run seed upClient ((old seed).banks .certificate)
  have upRoom : (records .certificate).length+7*stages.up.requests<2^(width-2) := by
    have room := dictionaryRoom .certificate;omega
  have upLaw := PaperCacheJoinPhases.up bits ctx.cutoff fuel tip (records .certificate) state.base.core.machine.base.certificate.heap
    (cursors .certificate) (fun seed => (old seed).banks .certificate)
    (fun seed => ((hold seed).banks .certificate).1) (fun seed => ((hold seed).banks .certificate).2)
    hcertificate.certificate cc.certificate (by omega) (by have h:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega)
    tipBound cutoffBound upRoom
  let before := fun seed => {old seed with
    position := (probed seed).value.2,
    banks := PaperBankProgram.put (old seed).banks .certificate (rising seed).value.2}
  let beforeCursors := PaperBankProgram.put cursors .certificate upSpec.cursor
  have beforeModels : ∀ seed,Frame bits seed tr tc pr probeSpec.cursor records beforeCursors (before seed) state.tree graph bounds := by
    intro seed
    have sameRecords : probeSpec.records=pr := congrArg (fun view => view.records) meaning
    have positionModel : PaperLinearDictionary.Model seed (probed seed).value.2 probeSpec.records := (probeLaw.1 seed).1
    rw [sameRecords] at positionModel
    refine ⟨(hold seed).tree,positionModel,(probeLaw.1 seed).2.2,?_,(hold seed).outgoing,(hold seed).incoming⟩
    intro bank
    cases bank with
    | certificate => exact ⟨(upLaw.1 seed).1,(upLaw.1 seed).2.1⟩
    | done => exact (hold seed).banks .done
    | outgoing => exact (hold seed).banks .outgoing
    | incoming => exact (hold seed).banks .incoming
  let active := fun seed => PaperBoundaryJoinMean.execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
    state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
    state.base.rank boundaries seed (before seed)
  have bodyLaw := PaperBoundaryJoinMean.correct_mean bits ins E r x y V pre post state boundaries graph hm hg boundaryModel hr hn hy hkeep ha closed
    bounds tr tc pr probeSpec.cursor records beforeCursors before beforeModels hposition hcertificate cc memo done doneClosed treeClosed
    outRep outClosed inRep inClosed hw hb size labels edgeLabels nextOut nextIn headLevel timeRoom nodeRoom slotRoom childRoom rootRoom
    dictionaryRoom treeRoom positionRoom
  obtain ⟨br,bc,nt,nd,np,npc,bodyModel,wordPost,positionFinal,closedFinal,postBody,bankGrowth,positionGrowth,treeGrowth,meanBody⟩ := bodyLaw
  have basePost : PaperStoredSearchRead.Post bits br machine ctx.graph := by rw [sourceMachine];exact wordPost
  let downClient := PaperCacheWordWalk.down width bits fuel stages.up.value
  let downSpec := PaperRequestProgram.meaning downClient (bc .certificate) (br .certificate)
  let falling := fun seed => PaperRequestProgram.run seed downClient ((active seed).value.core.fields.banks .certificate)
  have downRoom : (br .certificate).length+7*stages.down.requests<2^(width-2) := by
    have room := dictionaryRoom .certificate
    have growth : (br .certificate).length≤(records .certificate).length+65536*B := bankGrowth .certificate
    omega
  have downLaw := PaperCacheJoinPhases.down bits fuel stages.up.value (br .certificate) machine.base.certificate.heap
    (bc .certificate) (fun seed => (active seed).value.core.fields.banks .certificate)
    (fun seed => (((postBody seed).1).banks .certificate).1) (fun seed => (((postBody seed).1).banks .certificate).2)
    basePost.certificate.certificate basePost.closed.certificate (by omega) (by have h:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega)
    upLaw.2.1 downRoom
  let normClient := PaperCacheNormWord.program width bits machine.base.nextSlot stages.down.value
  let normSpec := PaperRequestProgram.meaning normClient downSpec.cursor (br .certificate)
  let normalized := fun seed => PaperRequestProgram.run seed normClient (falling seed).value.2
  have normRoom : (br .certificate).length+16<2^(width-2) := by
    have room := dictionaryRoom .certificate
    have growth : (br .certificate).length≤(records .certificate).length+65536*B := bankGrowth .certificate
    omega
  have normLaw := PaperCacheJoinPhases.normalize bits stages.down.value (br .certificate) machine downSpec.cursor
    (fun seed => (falling seed).value.2) (fun seed => (downLaw.1 seed).1) (fun seed => (downLaw.1 seed).2.1)
    basePost.certificate basePost.closed allocated (by omega) (by have h:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega)
    downLaw.2.1 slotFits normRoom
  let nr := PaperBankProgram.put br .certificate normSpec.records
  let nc := PaperBankProgram.put bc .certificate normSpec.cursor
  have normalizedFrames := PaperCacheNormSource.normalize_frames machine stages.down.value allocated
  have normalizedDone : stages.normalized.state.done=machine.done := normalizedFrames.2.2.1
  have normalizedVisited : stages.normalized.state.visited=machine.visited := normalizedFrames.2.1
  have normalizedNext : stages.normalized.state.base.certificate.next=machine.base.certificate.next := normalizedFrames.2.2.2
  have normalizedPost : PaperStoredSearchRead.Post bits nr stages.normalized.state ctx.graph := by
    refine ⟨normLaw.1.represented,normLaw.1.closed,?_,?_,?_,basePost.outgoing,basePost.incoming⟩
    · change PaperPositionWordModel.Rep bits (br .done) stages.normalized.state.done
      rw [normalizedDone];exact basePost.done
    · change PaperFringeMean.Closed bits stages.normalized.state.done
      rw [normalizedDone];exact basePost.done_closed
    · rw [normalizedVisited,normalizedDone];exact basePost.visited
  have shape := PaperCacheJoinState.raw_shape state boundaries hs ins r x y graph
  have canonical := PaperCacheJoinState.canonical_state ins E r x y V pre post state boundaries graph hm hg hr hn hy hkeep ha closed
  have fields := PaperCacheJoinState.canonical_fields state hs ins r x y graph
  have installed := PaperCacheJoinSource.install_fields stages.raw.state stages.normalized.state
  have finalBounds : final.base.bounds=stages.raw.state.bounds := installed.2.2.2.2
  have rawOrderProjection := congrArg (fun rank : RankCore.State Nat => rank.core.globalOrder) canonical
  have rawRankProjection := congrArg (fun rank : RankCore.State Nat => rank.rank) canonical
  have treeProjection := congrArg (fun core : CircularCore.State Nat => core.tree) shape.2.1
  have finalOrder : final.base.base.base.core.globalOrder=(PaperCleanupTailSource.canonical state hs ins r x y graph).core.globalOrder :=
    installed.2.1.trans rawOrderProjection
  have finalRank : final.base.base.base.rank=(PaperCleanupTailSource.canonical state hs ins r x y graph).rank :=
    installed.2.2.1.trans rawRankProjection
  have finalTree : final.base.base.tree=(PaperBoundaryJoinSource.body state hs ins r x y graph).tree :=
    installed.2.2.2.1.trans treeProjection.symm
  have finalPosition : PaperPositionWordModel.Rep bits np final.base.base.base.core.globalOrder.position := by
    rw [finalOrder];exact positionFinal
  have finalClosed : PaperTreeWordState.Closed bits final.base.base.tree (fun _ => false) (fun _ => false) bounds := by
    rw [finalTree];exact closedFinal
  have finalPost : PaperStoredSearchRead.Post bits nr final.base.base.base.core.machine ctx.graph := normalizedPost
  have finalFrame : ∀ seed,Frame bits seed nt nd np npc nr nc
      (complete (active seed).value (normalized seed).value.2 stages.normalized.state.base.nextSlot).core.fields
      final.base.base.tree ctx.graph bounds := by
    intro seed
    have beforeFrame := (postBody seed).1
    rw [←finalTree] at beforeFrame
    refine ⟨beforeFrame.tree,beforeFrame.position,beforeFrame.position_cursor,?_,beforeFrame.outgoing,beforeFrame.incoming⟩
    intro bank
    cases bank with
    | certificate => exact ⟨(normLaw.2.1 seed).1,(normLaw.2.1 seed).2.1⟩
    | done => exact beforeFrame.banks .done
    | outgoing => exact beforeFrame.banks .outgoing
    | incoming => exact beforeFrame.banks .incoming
  have cutoffReply : ∀ seed,(probed seed).value.1.getD 0=ctx.cutoff := by
    intro seed
    have answer := (probeLaw.1 seed).2.1.trans (congrArg (fun view => view.answer) meaning)
    exact congrArg (fun found => found.getD 0) answer
  have slotReply : ∀ seed,(active seed).value.core.nextSlot=machine.base.nextSlot := by
    intro seed
    have h := (postBody seed).2.2.2.2.2.2.2.2
    exact h.trans rawSlotProjection.symm
  have execution : ∀ seed,execute bits ins r x y tip state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank boundaries seed (old seed)=
      ⟨⟨complete (active seed).value (normalized seed).value.2 stages.normalized.state.base.nextSlot,stages.state.tip⟩,
        units (probed seed)+units (rising seed)+units (active seed)+units (falling seed)+units (normalized seed)+512,0⟩ := by
    intro seed
    let rawUp := PaperRequestProgram.run seed
      (PaperCacheWordWalk.up width bits ((probed seed).value.1.getD 0) fuel tip) ((old seed).banks .certificate)
    let rawBody := PaperBoundaryJoinMean.execute bits ins r x y state.base.core.globalOrder.count state.base.core.registered
      state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
      state.base.rank boundaries seed {old seed with
        position := (probed seed).value.2,
        banks := PaperBankProgram.put (old seed).banks .certificate rawUp.value.2}
    let rawDown := PaperRequestProgram.run seed (PaperCacheWordWalk.down width bits fuel rawUp.value.1)
      (rawBody.value.core.fields.banks .certificate)
    let rawNorm := PaperRequestProgram.run seed
      (PaperCacheNormWord.program width bits rawBody.value.core.nextSlot rawDown.value.1) rawDown.value.2
    have sameUp : rawUp=rising seed := by dsimp only [rawUp];rw [cutoffReply seed]
    have sameBody : rawBody=active seed := by dsimp only [rawBody];rw [sameUp]
    have sameDown : rawDown=falling seed := by dsimp only [rawDown];rw [sameBody,sameUp,(upLaw.1 seed).2.2] <;> rfl
    have sameNorm : rawNorm=normalized seed := by dsimp only [rawNorm];rw [sameBody,sameDown,slotReply seed,(downLaw.1 seed).2.2] <;> rfl
    have joined : (⟨⟨complete rawBody.value rawNorm.value.2 rawNorm.value.1.1,rawNorm.value.1.2⟩,
        units (probed seed)+units rawUp+units rawBody+units rawDown+units rawNorm+512,0⟩ : Result Output)=
        ⟨⟨complete (active seed).value (normalized seed).value.2 stages.normalized.state.base.nextSlot,stages.state.tip⟩,
          units (probed seed)+units (rising seed)+units (active seed)+units (falling seed)+units (normalized seed)+512,0⟩ := by
      rw [sameUp,sameBody,sameDown,sameNorm,(normLaw.2.1 seed).2.2] <;> rfl
    simpa only [execute,probed,getter,fuel,rising,upClient,before,active,falling,downClient,normalized,normClient,rawUp,rawBody,rawDown,rawNorm] using joined
  refine ⟨nr,nc,nt,nd,np,npc,cachedModel,finalPost,finalPosition,finalClosed,?_,?_,positionGrowth,treeGrowth,?_⟩
  · intro seed
    simp only [execution seed]
    rcases (postBody seed).2 with ⟨suffixEq,deletedEq,boundsEq,linksEq,rankEq,countEq,nodeEq,oldSlotEq⟩
    refine ⟨finalFrame seed,suffixEq,deletedEq.trans (PaperCacheJoinState.raw_deleted state boundaries hs ins r x y graph),?_,?_,?_,?_,?_,rfl,rfl⟩
    · change (active seed).value.boundaries=final.base.bounds
      exact boundsEq.trans (shape.2.2.trans finalBounds.symm)
    · change (active seed).value.core.links=final.base.base.base.core.globalOrder.links
      rw [finalOrder,fields.1];exact linksEq
    · change (active seed).value.core.rank=final.base.base.base.rank
      rw [finalRank,fields.2.1];exact rankEq
    · change (active seed).value.core.count=final.base.base.base.core.globalOrder.count
      rw [finalOrder,fields.2.2];exact countEq
    · change (active seed).value.core.nextNode=stages.normalized.state.base.certificate.next
      rw [normalizedNext]
      have nodeProjection := congrArg (fun s : LeafMachine.State Nat => s.base.certificate.next) sourceMachine
      rw [nodeProjection];exact nodeEq
  · intro bank
    have oldGrowth := bankGrowth bank
    cases bank with
    | certificate =>
      have growth : normSpec.records.length≤(br .certificate).length+16 := normLaw.2.2.1
      change normSpec.records.length≤(records .certificate).length+65536*B+16
      change (br .certificate).length≤(records .certificate).length+65536*B at oldGrowth
      omega
    | done => change (br .done).length≤(records .done).length+65536*B+16;omega
    | outgoing => change (br .outgoing).length≤(records .outgoing).length+65536*B+16;omega
    | incoming => change (br .incoming).length≤(records .incoming).length+65536*B+16;omega
  · have probeMean : PaperAffineHash.mean (fun seed => units (probed seed))≤524352*PaperAffineHash.samples width := by
      have words : probeSpec.words=64 := congrArg (fun view => view.words) meaning
      have calls : probeSpec.calls=1 := congrArg (fun view => view.calls) meaning
      exact Nat.le_trans probeLaw.2 (Nat.mul_le_mul_right _ (by change probeSpec.words+262144*(probeSpec.calls+1)≤524352;omega))
    have bodyMean : PaperAffineHash.mean (fun seed => units (active seed))≤4503599627370496*B*PaperAffineHash.samples width := meanBody
    have cost : (fun seed => units (execute bits ins r x y tip state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank boundaries seed (old seed)))=
        (fun seed => units (probed seed)+units (rising seed)+units (active seed)+units (falling seed)+units (normalized seed)+512) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    have combined : PaperAffineHash.mean (fun seed => units (execute bits ins r x y tip state.base.core.globalOrder.count state.base.core.registered
        state.base.core.machine.base.certificate.next state.base.core.machine.base.nextSlot state.base.core.globalOrder.links
        state.base.rank boundaries seed (old seed)))≤18014398509481984*B*PaperAffineHash.samples width := by
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add]
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add probeMean upLaw.2.2) bodyMean) downLaw.2.2) normLaw.2.2.2) (Nat.le_refl _))
      rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 512,
        ←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by change 524352+2097152*(stages.up.requests+1)+4503599627370496*B+
        2097152*(stages.down.requests+1)+8388608+512≤18014398509481984*B;omega)
    have present := PaperDegrees.remaining_positive x y V pre hy hkeep
    have normalizedBudget : B≤2*((remaining V (pre++[x])).length+
        mass (fun v => (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing v).length) (remaining V (pre++[x]))+
        mass (fun v => (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.incoming v).length) (remaining V (pre++[x]))) := by
      dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope];omega
    exact Nat.le_trans combined (Nat.mul_le_mul_right _ (by
      have scaled := Nat.mul_le_mul_left 18014398509481984 normalizedBudget
      omega))

end DynamicLexBFS.PaperCacheJoinMean
