module
public import PaperWholeSpaceBoundaryProgram
public import PaperWholeSpaceReconstructFrame
public import PaperWholeSpaceDrainMembers
public import PaperWholeSpaceCutDrain
public import PaperWholeSpaceCollectEffect
public import PaperWholeSpaceScratchPhases

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:lem:correction and S04.space. On the actual preparation path,
reconstruction restores lookups, the drain releases detached outer
slots, and collection frames the emptied membership and outer order. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History CertificateHeap PaperHashBuckets PaperWordKeys PaperLinearCursor PaperRequestProgram
open PaperLeafFringeMean PaperVerifierMeter PaperWholeSpaceOuterCallers
open PaperWholeSpaceMemberInventory PaperWholeSpaceFieldSupport PaperWholeSpaceGroupingTrace

structure PreparedInventory (bits : Nat) (V : List Nat) (records doneRecords : List Entry)
    (source : CutPending.Output Nat) (partition : IndexedRefinement.State Nat) : Prop where
  stores : PaperReclaimMeanBase.Rep bits records doneRecords source.view.stores
  heap : PaperCertificateWord.Closed bits source.view.stores.heap
  empty : IndexedRefinement.Valid partition (fun _ => []) []
  owns : Owns bits records partition []
  members : Canonical bits V records

theorem prepare_inventory_with_agreement {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd nextCells nextShape partition,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      PreparedInventory bits V nr dr source partition ∧
      CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape ∧
      nr.length≤records.length+256*envelope ∧ dr.length≤doneRecords.length ∧
      NoUnused bits nr ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperAffineHash.mean (fun seed => units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width
      ∧ PaperWholeSpaceEntry.CertificateFrame bits records nr ∧
      PaperWholeSpaceOuterDrain.SameDrain input order cells state.partition partition := by
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let source := StoredExecutable.prepare state done pre.length hs input
  let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
  let groups := (StoredExecutable.reconstruct state done pre.length hs input).cells
  let view := CollapseView.ofMachine state done
  obtain ⟨nextCells,nextShape,sourceCorrect⟩ := CutPending.prepare_correct_cost E r V pre suffix input state done cells order shape
    hm hd hr hn hv he hi
  have src : CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape := sourceCorrect
  have found := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
  have groupEq : groups=StoredCut.cutCells cells pre.length shape := found.1
  have groupMass : (groups.map Prod.snd).flatten.length=input.length := by
    have equal := src.members
    change ((CutCollect.execute groups view).rows.map Prod.snd).flatten=input at equal
    rw [CutCollect.rows_values] at equal
    exact congrArg List.length equal
  have groupCount : groups.length≤input.length := by
    have count := PaperCutMeanDomains.cut_count cells pre.length shape
    rw [←groupEq,groupMass] at count
    exact count
  have groupKeys : ∀ row ∈ groups,row.1<2^bits := by
    intro row member
    apply PaperCutMeanDomains.cut_keys bits pre.length state.certificate cells shape hm.certificate hc.counter row
    rw [←groupEq]
    exact member
  have collectBound : (CutCollect.execute groups view).charge≤56*input.length+
      16*EventCharge.laterEvents pre.length (interpret cells shape)+6 := by
    have charge := src.charge
    change (StoredExecutable.reconstruct state done pre.length hs input).charge+
      (IndexedDrain.drain input state.partition).2+(CutCollect.execute groups view).charge+4≤_ at charge
    omega
  let a := fun seed => reconstruct bits pre.length input seed (old seed)
  obtain ⟨ar,ac,adc,postA,representedA,_,growthA,meanA⟩ := PaperPrepareMean.reconstruction_mean_growth
    bits pre.length input state done shape cells hm.certificate hm.footprint hs records doneRecords cc dc old hold
    hrep hc hdone doneClosed hmem hw size hT hx hinput (by omega) (by omega)
  have frameA := PaperWholeSpaceFringeReset.reconstruct_frame (width:=width) bits pre.length input state done shape cells
    hm.certificate hm.footprint hs records doneRecords ar cc dc old hold hrep hc hdone doneClosed hmem heads
    hw size hT hx hinput (by omega) (by omega) (fun seed => (postA seed).1.certificate)
  have ownedA := support_frame bits (0::order) records ar owned (fun q _ => frameA q)
  have legalA := keep_tagged bits records ar legal (fun q _ => frameA q)
  have membersA := frame_canonical bits V records ar (fun q _ => frameA q) canonical
  have registered : ∀ k,cells k ⊆ V := by
    intro k v member
    have live := (hm.partition.live k).mp (by intro empty; simp only [empty,List.not_mem_nil] at member)
    have inside := BoundaryParent.slot_vertices cells shape k v (hm.active k live) member
    exact (he.vertices.trans ((History.run_vertices E 1 (pre++suffix) (Size.initial r V)).trans
      (Size.initial_vertices r V hr))).subset inside
  have answers : ∀ seed,(a seed).value.1=groups := fun seed =>
    (postA seed).2.trans (PaperStoredComposition.reconstruct_refines state done pre.length hs input).1
  let drain := PaperWholeSpaceOuterDrain.program width bits input
  let b := fun seed => run seed drain (a seed).value.2.certificate
  let bv := meaning drain ac ar
  let afterB := fun seed => (⟨(b seed).value.2,(a seed).value.2.done⟩ : Banks)
  have lengthA : ar.length≤records.length+128*envelope := growthA
  have drainRoom : ar.length+34*input.length<2^(width-2) := by dsimp only [envelope] at lengthA;omega
  obtain ⟨bankB,⟨partition,ownsB,emptyB,wordB,closedB,agreement⟩,legalB,callsB,meanB⟩ :=
    PaperWholeSpaceCutDrain.cut_drain_with_agreement (width:=width) bits suffix input state cells order shape hm hi
      ar ac (fun seed => (a seed).value.2.certificate) (fun seed => (postA seed).1.certificate)
      (fun seed => (postA seed).1.certificate_cursor) representedA hc ownedA legalA (by omega) size drainRoom
  have scratchA : PaperWholeSpaceScratch.Empty bits ar :=
    PaperWholeSpaceScratch.transport bits records ar ⟨hmem,heads⟩ (fun q _ => frameA q)
  obtain ⟨drainFrame,drainDomain⟩ := PaperWholeSpaceScratch.drain_with_domains (width:=width)
    bits input order cells ar state.partition ac
    ⟨representedA.partition,hc.partition,hc.cells,hm.partition.outer,ownedA⟩ hm.partition (by omega) (by omega)
  have scratchB : PaperWholeSpaceScratch.Empty bits bv.records :=
    PaperWholeSpaceScratch.transport bits ar bv.records scratchA drainFrame
  have membersB : Canonical bits V bv.records :=
    PaperWholeSpaceOuterDrain.drain_members (width:=width) bits V input order cells ar state.partition ac
      ⟨representedA.partition,hc.partition,hc.cells,hm.partition.outer,ownedA⟩ hm.partition registered
      (by omega) (by omega) membersA
  have modelsB : ∀ seed,Models seed bv.records doneRecords bv.cursor adc (afterB seed) := by
    intro seed
    exact ⟨(bankB seed).1,(bankB seed).2,(postA seed).1.done,(postA seed).1.done_cursor⟩
  have growB : bv.records.length≤ar.length+bv.calls :=
    PaperTreeWordState.client_growth drain ac ar (postA (PaperAffineHash.sample width 0 0)).1.certificate.words
  have limitB : bv.calls≤34*input.length := callsB
  have roomC : bv.records.length+8*groups.length+16<2^(width-2) := by
    dsimp only [envelope] at lengthA
    omega
  obtain ⟨cr,cd,cc',cdc,postC,stableC,meanC⟩ := PaperCutCollectMean.collect_mean bits groups view bv.records doneRecords
    bv.cursor adc afterB modelsB ⟨wordB.certificate,wordB.map,hdone⟩ closedB.certificate hw size groupKeys
    (by change state.nextSlot+groups.length<2^bits;omega) roomC droom
  have effect := PaperWholeSpaceReclaimEffect.collect_effect (width:=width) bits groups view
    bv.records doneRecords cr cd bv.cursor adc afterB modelsB ⟨wordB.certificate,wordB.map,hdone⟩
    closedB.certificate hw size groupKeys (by change state.nextSlot+groups.length<2^bits;omega) roomC droom
    (fun seed => ⟨cc',cdc,(postC seed).1⟩)
  have outer : PaperIndexedWordFrame.Keeps (PaperMemberWordModel.Outer bits) bv.records cr := by
    intro q hq
    apply stableC.frame q
    rcases hq with ⟨slot,bounded,rfl⟩ | ⟨slot,bounded,rfl⟩ <;>
      rintro ⟨node,field,hn,hf,eq⟩ <;>
      exact pack_tag_ne bits _ 0 slot 7 node field (Nat.two_pow_pos bits) bounded hn hf (by decide) eq
  have memberFrame := frame_canonical bits V bv.records cr (by
    rintro q ⟨back,address,bounded,rfl⟩
    apply stableC.frame
    rintro ⟨node,field,hn,hf,eq⟩
    exact pack_tag_ne bits _ 1 address 7 node field (by omega) bounded hn hf
      (by cases back <;> decide) eq) membersB
  have held : Owns bits cr partition [] :=
    ⟨PaperCutMeanDomains.partition_frame bits bv.records cr partition ownsB.represented size stableC.frame,
     ownsB.closed,ownsB.cells,ownsB.live,support_frame bits [0] bv.records cr ownsB.supported outer⟩
  let c := fun seed => PaperCutCollectMean.collect bits state.certificate.next groups state.nextSlot seed (afterB seed)
  have execution : ∀ seed,prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)=
      ⟨(c seed).value,units (a seed)+units (b seed)+units (c seed)+128,0⟩ := by
    intro seed
    unfold prepare
    change (let out := PaperCutCollectMean.collect bits state.certificate.next (a seed).value.1 state.nextSlot seed (afterB seed)
      ; (⟨out.value,units (a seed)+units (b seed)+units out+128,0⟩ : Result PaperCutCollectMean.Output))=_
    rw [answers seed]
  refine ⟨cr,cd,cc',cdc,nextCells,nextShape,partition,?_,
    ⟨stableC.represented,stableC.heap_closed,emptyB,held,memberFrame⟩,src,?_,stableC.done_length,
    keep_off_fields bits bv.records cr legalB effect.outside,effect.done,
    PaperWholeSpaceScratch.transport bits bv.records cr scratchB
      (fun q h => effect.outside q (PaperWholeSpaceScratch.off_fields bits q size h)),?_,?_,agreement⟩
  · intro seed
    rw [execution seed]
    exact postC seed
  · have growth : cr.length≤bv.records.length+8*groups.length := stableC.certificate_length
    dsimp only [envelope] at lengthA ⊢
    omega
  · have cost : (fun seed => units (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))=
        (fun seed => units (a seed)+units (b seed)+units (c seed)+128) := by
      funext seed
      exact (congrArg units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => units (a seed))≤274877906944*envelope*PaperAffineHash.samples width := meanA
    have vb : 16777216*(input.length+1)≤16777216*envelope := by dsimp only [envelope];omega
    have mb : PaperAffineHash.mean (fun seed => units (b seed))≤16777216*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanB (Nat.mul_le_mul_right (PaperAffineHash.samples width) vb)
    have vc : 8589934592*((CutCollect.execute groups view).charge+1)≤549755813888*envelope := by
      dsimp only [envelope]
      omega
    have mc : PaperAffineHash.mean (fun seed => units (c seed))≤549755813888*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanC (Nat.mul_le_mul_right (PaperAffineHash.samples width) vc)
    have base : PaperAffineHash.samples width≤envelope*PaperAffineHash.samples width := by
      have one : 1≤envelope := by dsimp only [envelope];omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) one
    change _≤2199023255552*envelope*PaperAffineHash.samples width
    simp only [Nat.mul_assoc] at ma mb mc ⊢
    omega
  · exact PaperIndexedWordFrame.keeps_trans _ records ar cr (fun q _ => frameA q)
      (PaperIndexedWordFrame.keeps_trans _ ar bv.records cr drainDomain
        (PaperWholeSpaceEntry.off_fields_domain bits bv.records cr size effect.outside))

theorem prepare_inventory_with_domains {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd nextCells nextShape partition,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      PreparedInventory bits V nr dr source partition ∧
      CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape ∧
      nr.length≤records.length+256*envelope ∧ dr.length≤doneRecords.length ∧
      NoUnused bits nr ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperAffineHash.mean (fun seed => units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width
      ∧ PaperWholeSpaceEntry.CertificateFrame bits records nr := by
  obtain ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,
    legalOut,subsetOut,scratch,cost,frame,_⟩ :=
    prepare_inventory_with_agreement (width:=width) bits E r V pre suffix input state done cells order shape
      hm hd hr hn hv he hi records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal
      canonical hw size hT hx hinput hslot hroom droom
  exact ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,legalOut,subsetOut,scratch,cost,frame⟩

theorem prepare_inventory_with_scratch {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd nextCells nextShape partition,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      PreparedInventory bits V nr dr source partition ∧
      CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape ∧
      nr.length≤records.length+256*envelope ∧ dr.length≤doneRecords.length ∧
      NoUnused bits nr ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      PaperWholeSpaceScratch.Empty bits nr ∧
      PaperAffineHash.mean (fun seed => units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,legalOut,subsetOut,scratch,cost,_⟩ :=
    prepare_inventory_with_domains (width:=width) bits E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
      records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical hw size hT hx
      hinput hslot hroom droom
  exact ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,legalOut,subsetOut,scratch,cost⟩

theorem prepare_inventory_with_effect {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd nextCells nextShape partition,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      PreparedInventory bits V nr dr source partition ∧
      CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape ∧
      nr.length≤records.length+256*envelope ∧ dr.length≤doneRecords.length ∧
      NoUnused bits nr ∧ dr.map Prod.fst ⊆ doneRecords.map Prod.fst ∧
      PaperAffineHash.mean (fun seed => units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,legalOut,subsetOut,_,cost⟩ :=
    prepare_inventory_with_scratch (width:=width) bits E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
      records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical hw size hT hx
      hinput hslot hroom droom
  exact ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,legalOut,subsetOut,cost⟩

theorem prepare_inventory {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) records)
    (legal : NoUnused bits records) (canonical : Canonical bits V records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd nextCells nextShape partition,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      PreparedInventory bits V nr dr source partition ∧
      CutPending.Result (interpret cells shape) pre.length input source nextCells nextShape ∧
      nr.length≤records.length+256*envelope ∧ dr.length≤doneRecords.length ∧
      PaperAffineHash.mean (fun seed => units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,_,_,cost⟩ :=
    prepare_inventory_with_effect (width:=width) bits E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
      records doneRecords cc dc old hold hrep hc hdone doneClosed hmem heads owned legal canonical hw size hT hx
      hinput hslot hroom droom
  exact ⟨nr,dr,nc,nd,nextCells,nextShape,partition,post,ownedOut,cut,growth,shrink,cost⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
