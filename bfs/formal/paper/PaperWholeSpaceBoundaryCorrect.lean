module
public import PaperWholeSpaceBoundaryPrepare
public import PaperWholeSpaceBoundarySeed
public import PaperWholeSpaceSeedDomain
public import PaperWholeSpaceSurgeryEffect
public import PaperWholeSpaceDoneInventory
public import PaperStoredResumeSource
public import PaperBoundaryFrame
public import PaperWholeSpaceBoundaryAgreement

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:lem:correction, LEX:thm:correct and S04.space.
The released cut, discovered fragment, surgery and reseed are phases of
the same correction call. Its returned state and indexes are the entry
to the continuation. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperVerifierMeter
open PaperWholeSpaceMemberInventory PaperWholeSpaceFieldSupport PaperWholeSpaceDoneInventory

structure CorrectedInventory (bits : Nat) (V : List Nat) (records doneRecords : List Entry)
    (out : CutPartition.Output Nat) (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) : Prop where
  state : CertificateMachine.Model out.state cells order shape
  leaves : CertificateLeafMap.Rep out.done shape
  word : PaperMachineWord.Rep bits records out.state
  closed : PaperMachineWord.Closed bits out.state
  doneWord : PaperPositionWordModel.Rep bits doneRecords out.done
  doneClosed : PaperFringeMean.Closed bits out.done
  owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records
  canonical : Canonical bits V records
  legal : NoUnused bits records
  only : OnlyDone bits doneRecords
  registered : History.vertices (interpret cells shape) ⊆ V
  counted : ((records.map Prod.fst).filter (fun q => @decide
    (PaperWholeSpaceCoreInventory.Counted bits q ∨ PaperWholeSpaceMemberInventory.Counted bits q)
    (Classical.propDecidable _))).length≤
    12*(CertificateFootprint.allocated out.state.certificate).length+3*V.length+2

private theorem seed_capacity (before cut edited rows members envelope limit : Nat)
    (hcut : cut≤before+256*envelope) (hedit : edited≤cut+40)
    (hrows : rows≤members) (hmembers : members+1≤envelope)
    (hcap : before+8192*envelope<limit) :
    edited+1024*(rows+members+1)<limit := by omega

private theorem seed_request_capacity (edited rows members limit : Nat)
    (hcap : edited+1024*(rows+members+1)<limit) :
    edited+11*members+5*rows<limit := by omega

private theorem seed_growth (initial cut edited output calls rows members envelope : Nat)
    (hcut : cut≤initial+256*envelope) (hedit : edited≤cut+40) (hout : output≤edited+calls)
    (hcalls : calls≤11*members+5*rows) (hrows : rows≤members) (hmembers : members+1≤envelope) :
    output≤initial+4096*envelope := by omega

private theorem correction_arithmetic (envelope members before after : Nat)
    (hb : before≤members) (ha : after≤members) (hmem : members+1≤envelope) :
    2199023255552*envelope+33554432*(members+before+1)+1099511627776*(members+1)+
      1073741824*(after+members+1)+256≤17592186044416*envelope := by omega

theorem correct_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : PaperWholeSpaceGroupingTrace.NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records) (only : OnlyDone bits doneRecords)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder out,
      (∀ seed,
        let actual := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)
        Models seed nr dr nc nd actual.value.banks ∧
        actual.value.nextNode=out.state.certificate.next ∧ actual.value.nextSlot=out.state.nextSlot) ∧
      CorrectedInventory bits V nr dr out newCells newOrder newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      out.state.certificate.next≤state.certificate.next+2 ∧
      out.state.nextSlot≤state.nextSlot+input.length+2 ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperHeapFrame.Before T state.certificate.heap out.state.certificate.heap ∧
      PaperAffineHash.mean (fun seed => units
        (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))≤
        17592186044416*envelope*PaperAffineHash.samples width
      ∧ PaperWholeSpaceEntry.CertificateFrame bits records nr ∧
      ∀ (reference : LeafMachine.State Nat) (position : PositionStore.Store Nat)
        (supported : StoredExecutable.Supported reference.base),
        PaperWholeSpaceStoredFinish.Common ⟨state,reference.visited,done⟩ reference →
        PaperWholeSpaceStoredFinish.Common (StoredUpdate.start out position T)
          (StoredUpdate.start (StoredExecutable.correct reference.base reference.done T supported input ins pivot y) position T) := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let pending := StoredExecutable.prepare state done T hs input
  let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have budget : input.length+1≤envelope :=
    Nat.add_le_add_right (Nat.le_add_right input.length (EventCharge.laterEvents T (interpret cells shape))) 1
  have slotWord : 2*(state.nextSlot+input.length+4)<2^bits := hslot
  have keptLength : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have replay : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  have oldRoom : records.length+8192*envelope<2^(width-2) := hroom
  have preparationRoom : records.length+512*envelope<2^(width-2) := by omega
  have preparation := prepare_inventory_with_agreement bits E r V kept suffix input state done cells order shape hm hd hr hn valid replay hi
    records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical
    hw size (by rw [keptLength];exact hT) (fun v hv => PaperMemberWordModel.vertex_bound bits v (hx v hv))
    hinput (by omega) (by rw [keptLength];exact preparationRoom) (by omega)
  rw [keptLength] at preparation
  obtain ⟨ar,ad,ac,adc,cutCells,cutShape,partition,postA,stableA,cut,growthA,doneA,legalA,subsetA,scratchA,meanA,domainA,drainAgreement⟩ := preparation
  let a := fun seed => prepare bits T state.certificate.next state.nextSlot input seed (old seed)
  let afterA := fun seed => (a seed).value.banks
  have counters := PaperBoundaryCorrectMean.prepare_counters state done T hs input
  have domains := PaperPreparedBoundary.pending_domains bits T state done hs input cutCells cutShape (interpret cells shape) cut hc.counter (by omega)
  have node : pending.view.nextNode=state.certificate.next := counters.1
  have slot : pending.view.nextSlot=state.nextSlot+pending.rows.length := counters.2
  have cutWord : PaperMachineWord.Rep bits ar (CollapseView.join pending.view partition) :=
    ⟨stableA.owns.represented,stableA.stores.heap,stableA.stores.cell⟩
  have cutClosed : PaperMachineWord.Closed bits (CollapseView.join pending.view partition) :=
    ⟨stableA.owns.closed,stableA.owns.cells,stableA.heap,domains.1,by change pending.view.nextNode<2^bits;rw [node];exact hc.counter,by
      change 2*pending.view.nextSlot<2^bits
      rw [slot]
      have h : pending.rows.length≤input.length := domains.2.2
      omega⟩
  have hslotCut : PaperMemberWordModel.Cell bits (pending.view.nextSlot+2) := by
    change 2*(pending.view.nextSlot+2)<2^bits
    rw [slot]
    have h : pending.rows.length≤input.length := domains.2.2
    omega
  have classified : BoundaryClassified.Classified pivot T (E pivot) (interpret cutCells cutShape) := by
    rw [cut.history]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix (interpret cells shape) he
  have active : y∈(fringe (interpret cutCells cutShape)).flatten := by
    have remaining := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape) hr hn (by simp [kept]) valid replay
    rw [keptLength] at remaining
    rw [cut.history]
    exact remaining.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨hy,hkeep⟩)
  have positive : ∀ c,c∈(CutContext.liveCells cutCells cutShape).map Prod.fst → 0<c := by
    rw [←cut.rows]
    exact cut.positive
  have roomB : ar.length+64<2^(width-2) := by omega
  have roomD : ad.length+16<2^(width-2) := by omega
  obtain ⟨qc,postQuery,meanQuery⟩ := PaperBoundaryQuery.query_mean bits pivot y T pending.rows pending.view
    ar ad ac adc afterA (fun seed => (postA seed).1) stableA.stores stableA.heap domains.1 hw size domains.2.1 (by omega)
  let q := fun seed => PaperBoundaryQuery.discover bits pending.rows pivot y T seed (afterA seed)
  let afterQ := fun seed => (q seed).value.2
  have nextBound : pending.view.nextNode+2<2^bits := by rw [node];exact hnext
  obtain ⟨br,bd,bc,bdc,newCells,newShape,postB,stableB,assembled,meanB⟩ := PaperBoundaryApplyMean.apply_mean bits pending.view partition
    cutCells cutShape ins pivot y T (E pivot) cut.model classified active ha positive ar ad qc adc afterQ
    (fun seed => (postQuery seed).1) cutWord cutClosed stableA.stores.done hw size nextBound hslotCut hpivot hT roomB roomD
  have effect := PaperWholeSpaceReclaimEffect.apply_effect bits pending.view partition cutCells cutShape ins pivot y T (E pivot)
    cut.model classified active ha ar ad br bd qc adc afterQ (fun seed => (postQuery seed).1)
    cutWord cutClosed stableA.stores.done hw size nextBound hslotCut hpivot hT roomB roomD
    (fun seed => ⟨bc,bdc,(postB seed).1⟩)
  have ownedB := PaperWholeSpaceOuterCallers.support_frame bits [0] ar br stableA.owns.supported
    (outer_of_off_fields bits ar br size effect.outside)
  have canonicalB : Canonical bits V br :=
    PaperWholeSpaceMemberInventory.frame_canonical bits V ar br (by
      intro key witness
      obtain ⟨back,address,bound,rfl⟩ := witness
      exact effect.outside _ (PaperWholeSpaceSplitMember.member_off_fields bits size back address bound)) stableA.members
  have allowedB := keep_off_fields bits ar br legalA effect.outside
  let built := BoundaryAssemble.assemble pending.view (CutContext.liveCells cutCells cutShape) ins pivot y T
  let out := BoundarySeed.seed built partition
  have keptCut := PaperCutFrame.pending_before E r V kept suffix input state done cells order shape hm hd hr hn
    valid replay hi
  change PaperHeapFrame.Before kept.length state.certificate.heap
    (StoredExecutable.prepare state done kept.length hs input).view.stores.heap at keptCut
  rw [keptLength] at keptCut
  have surgeryFrame := PaperBoundaryFrame.assemble_before pending.view cutCells cutShape ins pivot y T
    (E pivot) cut.model classified active ha
  have heapFrame : PaperHeapFrame.Before T state.certificate.heap out.state.certificate.heap :=
    PaperHeapFrame.before_trans T _ _ _ keptCut surgeryFrame
  let b := fun seed => PaperBoundaryApplyMean.apply bits pending.view.nextNode pending.view.nextSlot
    (CutContext.liveCells cutCells cutShape) ins pivot y T
    (PaperBoundaryQuery.source pending.view (CutContext.liveCells cutCells cutShape) pivot y T) seed (afterQ seed)
  let afterB := fun seed => (b seed).value.registers.banks
  have history : interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) := by
    rw [assembled.history,cut.history]
  have updated : Equiv (interpret newCells newShape)
      (History.run (Dynamic.update ins E pivot y) 1 kept (Size.initial r V)) := by
    rw [history]
    have absent : pivot∉pre := by
      intro hp
      exact (List.nodup_append.mp ho.2.1).2.2 pivot hp pivot List.mem_cons_self rfl
    exact CellUpdate.corrected_equiv_prefix ins E r pivot y V pre suffix (interpret cells shape) hr hn absent ha he
  have registered : History.vertices (interpret newCells newShape) ⊆ V := by
    intro v hv
    have same := updated.vertices.trans (History.run_vertices (Dynamic.update ins E pivot y) 1 kept (Size.initial r V))
    exact (same.trans (Size.initial_vertices r V hr)).mem_iff.mp hv
  have oldMembers : (fringe (interpret cutCells cutShape)).flatten=input := by
    rw [←CutContext.live_cells_fringe,←cut.rows]
    exact cut.members
  have newMembers : (built.rows.map Prod.snd).flatten.Perm input := by
    have h := assembled.members
    rw [oldMembers] at h
    exact h
  have seedDomains := PaperBoundarySeedMean.assembled_domains bits built.state newCells newShape assembled.model stableB.closed.slot
    (fun v hv => hx v (newMembers.mem_iff.mp (by rw [assembled.rows,CutContext.live_cells_fringe];exact hv)))
  have seedRows : ∀ row,row∈built.rows → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v := by
    rw [assembled.rows]
    exact seedDomains
  have rowCount : built.rows.length≤input.length := by
    have h := BoundaryProgram.rows_count built.rows (fun row hr => by
      rw [assembled.rows] at hr
      exact (CutContext.live_cell_contents newCells newShape row hr).2)
    exact Nat.le_trans h (Nat.le_of_eq newMembers.length_eq)
  have rowMass : PaperRecordingStep.rowMass built.rows=input.length :=
    (PaperBoundarySeedMean.row_mass built.rows).trans newMembers.length_eq
  have roomC : br.length+1024*(built.rows.length+PaperRecordingStep.rowMass built.rows+1)<2^(width-2) := by
    have step : br.length≤ar.length+40 := stableB.certificate_length
    rw [rowMass]
    exact seed_capacity records.length ar.length br.length built.rows.length input.length envelope (2^(width-2))
      growthA step rowCount budget oldRoom
  have seedRoom : br.length+11*PaperRecordingStep.rowMass built.rows+5*built.rows.length<2^(width-2) := by
    exact seed_request_capacity br.length built.rows.length (PaperRecordingStep.rowMass built.rows) (2^(width-2)) roomC
  have installed := reseed_inventory bits V built partition newCells newShape assembled.model stableA.empty
    assembled.rows assembled.positive registered br bd bc bdc afterB (fun seed => (postB seed).1)
    stableB.represented stableB.closed ownedB canonicalB allowedB hw size seedRows seedRoom
  obtain ⟨_,_,_,_,_,_,meanC⟩ := PaperBoundarySeedMean.seed_mean bits built.rows
    (CollapseView.join built.state partition) br bd bc bdc afterB (fun seed => (postB seed).1)
    stableB.represented stableB.closed hw size seedRows roomC
  let c := fun seed => PaperBoundarySeedMean.seed bits built.rows seed (afterB seed)
  have seeded := BoundarySeed.seed_correct_cost built partition newCells newShape assembled.model stableA.empty assembled.rows assembled.positive
  let view := PaperRequestProgram.meaning (PaperRecordingWordSeed.seedRows width bits built.rows) bc br
  have discovery : ∀ seed,PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks=q seed := by
    intro seed
    rw [(postA seed).2.1]
  have surgery : ∀ seed,PaperBoundaryApplyMean.apply bits state.certificate.next (a seed).value.nextSlot (a seed).value.rows
      ins pivot y T (q seed).value.1 seed (q seed).value.2=b seed := by
    intro seed
    rw [(postA seed).2.2,(postA seed).2.1]
    change PaperBoundaryApplyMean.apply bits state.certificate.next pending.view.nextSlot pending.rows
      ins pivot y T (q seed).value.1 seed (afterQ seed)=_
    rw [(postQuery seed).2,←node,cut.rows]
  have execution : ∀ seed, correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)=
      ⟨⟨built.state.nextNode,built.state.nextSlot,(c seed).value⟩,
        units (a seed)+units (q seed)+units (b seed)+units (c seed)+256,0⟩ := by
    intro seed
    unfold correct
    change (let found := PaperBoundaryQuery.discover bits (a seed).value.rows pivot y T seed (a seed).value.banks;
      let edited := PaperBoundaryApplyMean.apply bits state.certificate.next (a seed).value.nextSlot (a seed).value.rows
        ins pivot y T found.value.1 seed found.value.2;
      let rebuilt := PaperBoundarySeedMean.seed bits edited.value.rows seed edited.value.registers.banks;
      (⟨⟨edited.value.registers.nextNode,edited.value.registers.nextSlot,rebuilt.value⟩,
        units (a seed)+units found+units edited+units rebuilt+256,0⟩ : Result PaperBoundaryForkMean.Registers))=_
    rw [discovery seed]
    dsimp only
    rw [surgery seed]
    change (⟨⟨(b seed).value.registers.nextNode,(b seed).value.registers.nextSlot,
      (PaperBoundarySeedMean.seed bits (b seed).value.rows seed (afterB seed)).value⟩,
      units (a seed)+units (q seed)+units (b seed)+units (PaperBoundarySeedMean.seed bits (b seed).value.rows seed (afterB seed))+256,0⟩ :
      Result PaperBoundaryForkMean.Registers)=_
    rw [(postB seed).2.1,(postB seed).2.2.1,(postB seed).2.2.2]
  have scratchB := PaperWholeSpaceScratch.transport bits ar br scratchA
    (fun q h => effect.outside q (PaperWholeSpaceScratch.off_fields bits q size h))
  have seedFrame := PaperWholeSpaceScratch.seed_frame (width:=width) bits built.rows br partition bc
    stableB.represented.partition stableB.closed.partition (by omega) (by omega) seedRows
  have emptyOut : PaperWholeSpaceScratch.Empty bits view.records :=
    PaperWholeSpaceScratch.transport bits br view.records scratchB seedFrame
  have subsetB : bd.map Prod.fst ⊆ doneRecords.map Prod.fst := fun _ h => subsetA (effect.done h)
  have cutCount : pending.rows.length≤input.length := domains.2.2
  have bounded := PaperStoredResumeSource.assemble_counters pending.view (CutContext.liveCells cutCells cutShape) ins pivot y T
  have nodeOut : out.state.certificate.next≤state.certificate.next+2 := by
    change built.state.nextNode≤state.certificate.next+2
    rw [←node]
    exact bounded.1
  have slotOut : out.state.nextSlot≤state.nextSlot+input.length+2 := by
    change built.state.nextSlot≤state.nextSlot+input.length+2
    have h : built.state.nextSlot≤pending.view.nextSlot+2 := bounded.2
    rw [slot] at h
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.add_le_add_left cutCount _) _)
  obtain ⟨finalModel,finalRep,finalClosed,finalOwned,finalLegal,finalCanonical,counted,seedCalls,finalActual,_⟩ := installed
  have growth : view.records.length≤records.length+4096*envelope := by
    let p := PaperRecordingWordSeed.seedRows width bits built.rows
    let seed := PaperAffineHash.sample width 0 0
    have h : view.records.length≤br.length+view.calls :=
      PaperTreeWordState.client_growth p bc br (postB seed).1.certificate.words
    have step : br.length≤ar.length+40 := stableB.certificate_length
    change view.calls≤11*PaperRecordingStep.rowMass built.rows+5*built.rows.length at seedCalls
    rw [rowMass] at seedCalls
    exact seed_growth records.length ar.length br.length view.records.length view.calls built.rows.length
      input.length envelope growthA step h seedCalls rowCount budget
  refine ⟨view.records,bd,view.cursor,bdc,newCells,newShape,built.rows.map Prod.fst,out,?_,?_,
    history,updated,seeded.2.2.1,subsetB,nodeOut,slotOut,growth,
    Nat.le_trans stableB.done_length doneA,emptyOut,heapFrame,?_,?_,?_⟩
  · intro seed
    dsimp only
    rw [execution seed]
    exact ⟨finalActual seed,rfl,rfl⟩
  · exact ⟨finalModel,seeded.2.1,finalRep,finalClosed,stableB.done,
      PaperBoundaryCorrectMean.done_closed bits out.state out.done newCells _ newShape finalModel seeded.2.1 finalClosed.counter,
      finalOwned,finalCanonical,finalLegal,fun key mem => only key (subsetB mem),registered,counted⟩
  · have cost : (fun seed => units (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))=
        (fun seed => units (a seed)+units (q seed)+units (b seed)+units (c seed)+256) := by
      funext seed
      exact (congrArg units (execution seed)).trans (Nat.add_zero _)
    change PaperAffineHash.mean _≤17592186044416*envelope*PaperAffineHash.samples width
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
      PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => units (a seed))≤2199023255552*envelope*PaperAffineHash.samples width := meanA
    have mq : PaperAffineHash.mean (fun seed => units (q seed))≤33554432*(input.length+pending.rows.length+1)*PaperAffineHash.samples width := by
      rw [←cut.members]
      exact meanQuery
    have mb : PaperAffineHash.mean (fun seed => units (b seed))≤1099511627776*(input.length+1)*PaperAffineHash.samples width := by
      rw [←oldMembers]
      exact meanB
    have mc : PaperAffineHash.mean (fun seed => units (c seed))≤
        1073741824*(built.rows.length+input.length+1)*PaperAffineHash.samples width := by
      rw [←rowMass]
      exact meanC
    have factor := correction_arithmetic envelope input.length pending.rows.length built.rows.length cutCount rowCount budget
    have final := Nat.mul_le_mul_right (PaperAffineHash.samples width) factor
    have separate := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ma mq) mb) mc)
      (256*PaperAffineHash.samples width)
    rw [Nat.mul_comm (PaperAffineHash.samples width) 256]
    exact Nat.le_trans separate (by simpa only [Nat.add_mul] using final)
  · have surgeryDomain := PaperWholeSpaceEntry.off_fields_domain bits ar br size effect.outside
    have reseeded := PaperWholeSpaceEntry.seed_rows_domain (width:=width) bits built.rows br partition bc
      stableB.represented.partition stableB.closed.partition (by omega) (by omega) seedRows
    exact PaperIndexedWordFrame.keeps_trans _ records ar _
      domainA (PaperIndexedWordFrame.keeps_trans _ ar br _ surgeryDomain reseeded)
  · intro reference position supported agreeing
    obtain ⟨alternateCells,alternateOrder,alternateShape,actual,other⟩ := agreeing.cells
    have footprint := PartitionIdentity.valid_unique state.partition alternateCells cells alternateOrder order
      actual.partition hm.partition
    have known : IndexedRefinement.Valid reference.base.partition cells order := by
      rw [←footprint.1,←footprint.2]
      exact other.partition
    have members := drainAgreement reference.base.partition known agreeing.fields.members
    have enough := IndexedDrainBound.input_budget state cells order shape suffix input hm hi
    have drained := (IndexedDrain.drain_correct_cost input reference.base.partition cells order known enough).1
    have specification : BoundaryAssemble.assemble pending.view pending.rows ins pivot y T = built := by
      change BoundaryAssemble.assemble pending.view pending.rows ins pivot y T =
        BoundaryAssemble.assemble pending.view (CutContext.liveCells cutCells cutShape) ins pivot y T
      rw [show pending.rows=_ from cut.rows]
    let canonical := BoundaryAssemble.assemble pending.view pending.rows ins pivot y T
    have aligned : CollapseView.Model canonical.state newCells newShape ∧
        canonical.rows=CutContext.liveCells newCells newShape ∧
        (∀ c∈canonical.rows.map Prod.fst, 0<c) := by
      dsimp only [canonical]
      rw [specification]
      exact ⟨assembled.model,assembled.rows,assembled.positive⟩
    have returned := PaperWholeSpaceBoundaryAgreement.corrected_agrees ⟨state,reference.visited,done⟩
      reference agreeing T ins pivot y position hs supported input partition newCells newShape
      stableA.empty members drained aligned
    have sameSeed : BoundarySeed.seed canonical partition=out :=
      congrArg (fun b => BoundarySeed.seed b partition) specification
    change PaperWholeSpaceStoredFinish.Common (StoredUpdate.start (BoundarySeed.seed canonical partition) position T) _ at returned
    rw [sameSeed] at returned
    exact returned

theorem correct_with_domains {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : PaperWholeSpaceGroupingTrace.NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records) (only : OnlyDone bits doneRecords)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder out,
      (∀ seed,
        let actual := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)
        Models seed nr dr nc nd actual.value.banks ∧
        actual.value.nextNode=out.state.certificate.next ∧ actual.value.nextSlot=out.state.nextSlot) ∧
      CorrectedInventory bits V nr dr out newCells newOrder newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      out.state.certificate.next≤state.certificate.next+2 ∧
      out.state.nextSlot≤state.nextSlot+input.length+2 ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperHeapFrame.Before T state.certificate.heap out.state.certificate.heap ∧
      PaperAffineHash.mean (fun seed => units
        (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))≤
        17592186044416*envelope*PaperAffineHash.samples width
      ∧ PaperWholeSpaceEntry.CertificateFrame bits records nr := by
  obtain ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,represented,inv,history,replay,fringe,subset,node,
    slot,growth,shrink,scratch,heap,cost,frame,_⟩ :=
    correct_with_agreement (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      hm hd hr hn hy hkeep ha ho he hi records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned
      legal canonical only hw size hT hpivot hx hinput hnext hslot hroom droom
  exact ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,represented,inv,history,replay,fringe,subset,node,
    slot,growth,shrink,scratch,heap,cost,frame⟩

theorem correct_with_heap_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : PaperWholeSpaceGroupingTrace.NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records) (only : OnlyDone bits doneRecords)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder out,
      (∀ seed,
        let actual := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)
        Models seed nr dr nc nd actual.value.banks ∧
        actual.value.nextNode=out.state.certificate.next ∧ actual.value.nextSlot=out.state.nextSlot) ∧
      CorrectedInventory bits V nr dr out newCells newOrder newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      out.state.certificate.next≤state.certificate.next+2 ∧
      out.state.nextSlot≤state.nextSlot+input.length+2 ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperHeapFrame.Before T state.certificate.heap out.state.certificate.heap ∧
      PaperAffineHash.mean (fun seed => units
        (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))≤
        17592186044416*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,represented,inv,history,replay,fringe,
    subset,node,slot,growth,shrink,scratch,heap,cost,_⟩ :=
    correct_with_domains (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape hm hd hr hn
      hy hkeep ha ho he hi records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical
      only hw size hT hpivot hx hinput hnext hslot hroom droom
  exact ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,represented,inv,history,replay,fringe,subset,node,slot,growth,
    shrink,scratch,heap,cost⟩

theorem correct_scratch_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : PaperWholeSpaceGroupingTrace.NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records) (only : OnlyDone bits doneRecords)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder out,
      (∀ seed,
        let actual := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)
        Models seed nr dr nc nd actual.value.banks ∧
        actual.value.nextNode=out.state.certificate.next ∧ actual.value.nextSlot=out.state.nextSlot) ∧
      CorrectedInventory bits V nr dr out newCells newOrder newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      out.state.certificate.next≤state.certificate.next+2 ∧
      out.state.nextSlot≤state.nextSlot+input.length+2 ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperAffineHash.mean (fun seed => units
        (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))≤
        17592186044416*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,actual,inventory,history,replay,fringe,subset,
    nodes,slots,growth,shrink,scratch,_,cost⟩ :=
    correct_with_heap_frame (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      hm hd hr hn hy hkeep ha ho he hi records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads
      owned legal canonical only hw size hT hpivot hx hinput hnext hslot hroom droom
  exact ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,actual,inventory,history,replay,fringe,subset,
    nodes,slots,growth,shrink,scratch,cost⟩

theorem correct_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : PaperWholeSpaceGroupingTrace.NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records) (only : OnlyDone bits doneRecords)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let T := pre.length+1
    let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder out,
      (∀ seed,
        let actual := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)
        Models seed nr dr nc nd actual.value.banks ∧
        actual.value.nextNode=out.state.certificate.next ∧ actual.value.nextSlot=out.state.nextSlot) ∧
      CorrectedInventory bits V nr dr out newCells newOrder newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      out.state.certificate.next≤state.certificate.next+2 ∧
      out.state.nextSlot≤state.nextSlot+input.length+2 ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperAffineHash.mean (fun seed => units
        (correct bits T state.certificate.next state.nextSlot input ins pivot y seed (old seed)))≤
        17592186044416*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,actual,inventory,history,replay,fringe,subset,
    nodes,slots,growth,shrink,_,cost⟩ :=
    correct_scratch_returns bits ins E r pivot y V pre suffix input state done cells order shape hm hd hr hn hy hkeep ha ho he hi
      records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical only hw size hT hpivot hx
      hinput hnext hslot hroom droom
  exact ⟨nr,dr,nc,nd,newCells,newShape,newOrder,out,actual,inventory,history,replay,fringe,subset,nodes,slots,growth,shrink,cost⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
