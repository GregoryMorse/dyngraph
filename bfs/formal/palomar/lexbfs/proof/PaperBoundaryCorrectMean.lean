module
public import PaperBoundarySeedMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! The complete boundary correction: prepared discovery, all four local
edits, destructive surgery, ordered splice and actual named seeding. Every
phase consumes its predecessor's returned bank and registers. Correctness,
intermediate domains and expected cost follow from the OLD graph/replay. -/
namespace DynamicLexBFS.PaperBoundaryCorrectMean
open History Completion CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperBoundaryForkMean

def correct {width : Nat} (bits T next slot : Nat) (input : List Nat) (ins : Bool) (pivot y : Nat)
    (hash : PaperAffineHash.Seed width) (old : Banks) : PaperVerifierMeter.Result Registers :=
  let prepared := PaperPreparedBoundary.prepareLocate bits T next slot input pivot y hash old
  let changed := PaperBoundaryApplyMean.apply bits next prepared.value.nextSlot prepared.value.rows ins pivot y T
    prepared.value.found hash prepared.value.banks
  let seeded := PaperBoundarySeedMean.seed bits changed.value.rows hash changed.value.registers.banks
  ⟨⟨changed.value.registers.nextNode,changed.value.registers.nextSlot,seeded.value⟩,
    PaperVerifierMeter.units prepared+PaperVerifierMeter.units changed+PaperVerifierMeter.units seeded+128,0⟩

theorem prepare_counters (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (T : Nat) (hs : StoredExecutable.Supported state) (input : List Nat) :
    let out := StoredExecutable.prepare state done T hs input
    out.view.nextNode=state.certificate.next ∧ out.view.nextSlot=state.nextSlot+out.rows.length := by
  have h := PaperPreparedBoundary.collection_counters (StoredExecutable.reconstruct state done T hs input).cells (CollapseView.ofMachine state done)
  refine ⟨h.2.1,?_⟩
  have slot:=h.2.2
  rw [←h.1] at slot
  exact slot

theorem done_handle (shape : Shape Nat) (v i : Nat) (h : (v,i)∈CertificateLeafMap.rows shape) : i∈handles shape := by
  induction shape with
  | cell j c => cases h
  | done j w t =>
    have same := List.mem_singleton.mp h
    have hi := (Prod.mk.inj same).2
    simp only [handles,List.mem_singleton]
    exact hi
  | branch j k t left right ihl ihr =>
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihl h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihr h))

theorem done_closed (bits : Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hn : state.certificate.next<2^bits) : PaperFringeMean.Closed bits done := by
  intro v i _ he
  exact Nat.lt_trans (hm.certificate.bounded i (done_handle shape v i ((hd v i).mp he))) hn

theorem seeded_state (out : BoundaryLocal.Output Nat) (partition : IndexedRefinement.State Nat) :
    PaperRecordingWordSeed.seeded out.rows (CollapseView.join out.state partition)=(BoundarySeed.seed out partition).state := by
  simp only [PaperRecordingWordSeed.seeded,PaperMachineWord.withPart,CollapseView.join,BoundarySeed.seed,
    (PaperRecordingSeed.seedRows_refines out.rows partition).1]

theorem prepared_source_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hv : Execution.Valid E r [] 1 (pre++suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ hash,Models hash records doneRecords cc dc (old hash))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v,v∈input → v<2^bits) (hinput : input.length<2^bits) (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+1024*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape,
      (∀ hash,Models hash nr dr nc nd
          (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)).value.banks ∧
        (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)).value.rows=source.rows ∧
        (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)).value.nextSlot=source.view.nextSlot ∧
        (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)).value.found=
          PaperBoundaryQuery.source source.view source.rows pivot y pre.length) ∧
      PaperPrepareMean.Post bits records doneRecords nr dr envelope source ∧
      CutPending.Result (interpret cells shape) pre.length input source newCells newShape ∧
      PaperAffineHash.mean (fun hash => PaperVerifierMeter.units
        (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)))≤
        4398046511104*envelope*PaperAffineHash.samples width := by
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let source := StoredExecutable.prepare state done pre.length hs input
  let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
  obtain ⟨nr,dr,ac,ad,newCells,newShape,postA,stable,cut,meanA⟩ := PaperPrepareMean.prepare_mean bits E r V pre suffix input state done
    cells order shape hm hd hr hn hv he hi records doneRecords cc dc old hold hrep hc hdone doneClosed hmem hw hsize hT hx hinput hslot (by omega) droom
  let a := fun hash => PaperPrepareMean.prepare bits pre.length state.certificate.next state.nextSlot input hash (old hash)
  let next := fun hash => (a hash).value.banks
  have domains := PaperPreparedBoundary.pending_domains bits pre.length state done hs input newCells newShape (interpret cells shape) cut hc.counter hslot
  have room : nr.length+57<2^(width-2) := by
    have h : nr.length≤records.length+256*envelope := stable.certificate_length
    dsimp only [envelope] at h
    omega
  obtain ⟨nc,postB,meanB⟩ := PaperBoundaryQuery.query_mean bits pivot y pre.length source.rows source.view nr dr ac ad next
    (fun hash => (postA hash).1) stable.certificate stable.heap_closed domains.1 hw hsize domains.2.1 room
  let b := fun hash => PaperBoundaryQuery.discover bits source.rows pivot y pre.length hash (next hash)
  have execution : ∀ hash,PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)=
      ⟨⟨source.rows,source.view.nextSlot,(b hash).value.1,(b hash).value.2⟩,
        PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units (b hash)+128,0⟩ := by
    intro hash
    unfold PaperPreparedBoundary.prepareLocate
    change (let found := PaperBoundaryQuery.discover bits (a hash).value.rows pivot y pre.length hash (next hash)
      ;(⟨⟨(a hash).value.rows,(a hash).value.nextSlot,found.value.1,found.value.2⟩,
        PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units found+128,0⟩ : PaperVerifierMeter.Result PaperPreparedBoundary.Output))=_
    rw [(postA hash).2.1,(postA hash).2.2]
  refine ⟨nr,dr,nc,ad,newCells,newShape,?_,stable,cut,?_⟩
  · intro hash;rw [execution hash];exact ⟨(postB hash).1,rfl,rfl,(postB hash).2⟩
  · have cost : (fun hash => PaperVerifierMeter.units
        (PaperPreparedBoundary.prepareLocate bits pre.length state.certificate.next state.nextSlot input pivot y hash (old hash)))=
        (fun hash => PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units (b hash)+128) := by
      funext hash;exact (congrArg PaperVerifierMeter.units (execution hash)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (a hash))≤2199023255552*envelope*PaperAffineHash.samples width := meanA
    have factor : 33554432*((source.rows.map Prod.snd).flatten.length+source.rows.length+1)≤67108864*envelope := by
      rw [cut.members]
      have h : source.rows.length≤input.length := domains.2.2
      dsimp only [envelope]
      omega
    have mb : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (b hash))≤67108864*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanB (Nat.mul_le_mul_right (PaperAffineHash.samples width) factor)
    have base : PaperAffineHash.samples width≤envelope*PaperAffineHash.samples width := by
      have h : 1≤envelope := by dsimp only [envelope];omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) h
    change _≤4398046511104*envelope*PaperAffineHash.samples width
    simp only [Nat.mul_assoc] at ma mb ⊢
    omega

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ hash,Models hash records doneRecords cc dc (old hash))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : pre.length+1<2^bits) (hpivot : pivot<2^bits)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+4))
    (hroom : records.length+8192*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+32<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.correct state done (pre.length+1) hs input ins pivot y
    let envelope := input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape newOrder,
      (∀ hash,Models hash nr dr nc nd
          (correct bits (pre.length+1) state.certificate.next state.nextSlot input ins pivot y hash (old hash)).value.banks ∧
        (correct bits (pre.length+1) state.certificate.next state.nextSlot input ins pivot y hash (old hash)).value.nextNode=source.state.certificate.next ∧
        (correct bits (pre.length+1) state.certificate.next state.nextSlot input ins pivot y hash (old hash)).value.nextSlot=source.state.nextSlot) ∧
      PaperMachineWord.Rep bits nr source.state ∧ PaperMachineWord.Closed bits source.state ∧
      PaperPositionWordModel.Rep bits dr source.done ∧ PaperFringeMean.Closed bits source.done ∧
      CertificateMachine.Model source.state newCells newOrder newShape ∧ CertificateLeafMap.Rep source.done newShape ∧
      interpret newCells newShape=Dynamic.amend ins pivot y (pre.length+1) (History.cut (pre.length+1) (interpret cells shape)) ∧
      Equiv (interpret newCells newShape)
        (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V)) ∧
      newOrder.map newCells=fringe (interpret newCells newShape) ∧
      nr.length≤records.length+4096*envelope ∧ dr.length≤doneRecords.length ∧
      PaperAffineHash.mean (fun hash => PaperVerifierMeter.units
        (correct bits (pre.length+1) state.certificate.next state.nextSlot input ins pivot y hash (old hash)))≤
        17592186044416*envelope*PaperAffineHash.samples width := by
  let T := pre.length+1
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let pending := StoredExecutable.prepare state done T hs input
  let source := StoredExecutable.correct state done T hs input ins pivot y
  let envelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have inputEnvelope : input.length+1≤envelope :=
    Nat.add_le_add_right (Nat.le_add_right input.length (EventCharge.laterEvents T (interpret cells shape))) 1
  have slotWord : 2*(state.nextSlot+input.length+4)<2^bits := hslot
  let kept := pre++[pivot]
  have keptLength : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have replay : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  have oldRoom : records.length+8192*envelope<2^(width-2) := hroom
  have preparationRoom : records.length+1024*envelope<2^(width-2) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right envelope (by decide : 1024≤8192)) records.length) oldRoom
  have preparation := prepared_source_mean bits E r pivot y V kept suffix input state done cells order shape hm hd hr hn valid replay hi
    records doneRecords cc dc old hold hrep hc hdone doneClosed hmem hw hsize (by rw [keptLength];exact hT)
    (fun v hv => PaperMemberWordModel.vertex_bound bits v (hx v hv)) hinput (by omega)
    (by rw [keptLength];exact preparationRoom) (by omega)
  rw [keptLength] at preparation
  obtain ⟨ar,ad,ac,adc,cutCells,cutShape,postA,stableA,cut,meanA⟩ := preparation
  let a := fun hash => PaperPreparedBoundary.prepareLocate bits T state.certificate.next state.nextSlot input pivot y hash (old hash)
  let afterA := fun hash => (a hash).value.banks
  have counters := prepare_counters state done T hs input
  have domains := PaperPreparedBoundary.pending_domains bits T state done hs input cutCells cutShape (interpret cells shape) cut hc.counter (by omega)
  have node : pending.view.nextNode=state.certificate.next := counters.1
  have slot : pending.view.nextSlot=state.nextSlot+pending.rows.length := counters.2
  have cutWord : PaperMachineWord.Rep bits ar (CollapseView.join pending.view pending.partition) :=
    ⟨stableA.partition,stableA.certificate.heap,stableA.certificate.cell⟩
  have cutClosed : PaperMachineWord.Closed bits (CollapseView.join pending.view pending.partition) :=
    ⟨stableA.partition_closed,stableA.cells,stableA.heap_closed,domains.1,by change pending.view.nextNode<2^bits;rw [node];exact hc.counter,by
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
    rw [←cut.rows];exact cut.positive
  have found : ∀ hash,(a hash).value.found=PaperBoundaryQuery.source pending.view pending.rows pivot y T := by
    intro hash
    exact (postA hash).2.2.2
  have roomB : ar.length+64<2^(width-2) := by
    have h : ar.length≤records.length+256*envelope := stableA.certificate_length
    dsimp only [envelope,T] at h
    omega
  obtain ⟨br,bd,bc,bdc,newCells,newShape,postB,stableB,assembled,meanB⟩ := PaperBoundaryApplyMean.apply_mean bits pending.view pending.partition
    cutCells cutShape ins pivot y T (E pivot) cut.model classified active ha positive ar ad ac adc afterA
    (fun hash => (postA hash).1) cutWord cutClosed stableA.certificate.done hw hsize (by rw [node];exact hnext)
    hslotCut hpivot hT roomB (by have h:=stableA.done_length;omega)
  let built := BoundaryAssemble.assemble pending.view (CutContext.liveCells cutCells cutShape) ins pivot y T
  let b := fun hash => PaperBoundaryApplyMean.apply bits pending.view.nextNode pending.view.nextSlot (CutContext.liveCells cutCells cutShape)
    ins pivot y T (PaperBoundaryQuery.source pending.view (CutContext.liveCells cutCells cutShape) pivot y T) hash (afterA hash)
  let afterB := fun hash => (b hash).value.registers.banks
  have oldMembers : (fringe (interpret cutCells cutShape)).flatten=input := by rw [←CutContext.live_cells_fringe,←cut.rows];exact cut.members
  have newMembers : (built.rows.map Prod.snd).flatten.Perm input := by
    have h := assembled.members
    rw [oldMembers] at h
    exact h
  have seedDomains := PaperBoundarySeedMean.assembled_domains bits built.state newCells newShape assembled.model stableB.closed.slot
    (fun v hv => hx v (newMembers.mem_iff.mp (by rw [assembled.rows,CutContext.live_cells_fringe];exact hv)))
  have seedRows : ∀ row,row∈built.rows → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v := by
    rw [assembled.rows];exact seedDomains
  have rowCount : built.rows.length≤input.length := by
    have h := BoundaryProgram.rows_count built.rows (fun row hr => by rw [assembled.rows] at hr;exact (CutContext.live_cell_contents newCells newShape row hr).2)
    exact Nat.le_trans h (Nat.le_of_eq newMembers.length_eq)
  have rowMass : PaperRecordingStep.rowMass built.rows=input.length := (PaperBoundarySeedMean.row_mass built.rows).trans newMembers.length_eq
  have roomC : br.length+1024*(built.rows.length+PaperRecordingStep.rowMass built.rows+1)<2^(width-2) := by
    have h1 : ar.length≤records.length+256*envelope := stableA.certificate_length
    have h2 : br.length≤ar.length+40 := stableB.certificate_length
    rw [rowMass]
    clear_value *
    clear seedRows seedDomains newMembers oldMembers assembled stableB postB meanB roomB
    clear found positive active classified hslotCut cutClosed cutWord domains counters slot node
    clear cut stableA postA meanA preparationRoom valid replay keptLength slotWord rowMass
    clear hmem doneClosed hdone hc hrep hold hi he ho ha hkeep hy hn hr hd hm
    clear hw hsize hT hpivot hx hinput hnext hslot hroom droom
    omega
  obtain ⟨nr,nc,postC,representedC,closedC,growthC,meanC⟩ := PaperBoundarySeedMean.seed_mean bits built.rows
    (CollapseView.join built.state pending.partition) br bd bc bdc afterB (fun hash => (postB hash).1)
    stableB.represented stableB.closed hw hsize seedRows roomC
  let c := fun hash => PaperBoundarySeedMean.seed bits built.rows hash (afterB hash)
  have seeded := BoundarySeed.seed_correct_cost built pending.partition newCells newShape assembled.model cut.drained assembled.rows assembled.positive
  have sourceState : source.state=PaperRecordingWordSeed.seeded built.rows (CollapseView.join built.state pending.partition) := by
    change (BoundarySeed.rebuild pending.view pending.partition pending.rows ins pivot y T).state=_
    rw [cut.rows]
    exact (seeded_state built pending.partition).symm
  have sourceDone : source.done=built.state.stores.done := by
    change (BoundarySeed.rebuild pending.view pending.partition pending.rows ins pivot y T).done=_
    rw [cut.rows]
    rfl
  have history : interpret newCells newShape=Dynamic.amend ins pivot y T (History.cut T (interpret cells shape)) := by
    rw [assembled.history,cut.history]
  have finalModel : CertificateMachine.Model source.state newCells (built.rows.map Prod.fst) newShape := by
    rw [sourceState,seeded_state built pending.partition]
    exact seeded.1
  have finalDone : CertificateLeafMap.Rep source.done newShape := by
    rw [sourceDone]
    exact seeded.2.1
  have finalClosed : PaperMachineWord.Closed bits source.state := by rw [sourceState];exact closedC
  have edited : ∀ hash,PaperBoundaryApplyMean.apply bits state.certificate.next (a hash).value.nextSlot (a hash).value.rows
      ins pivot y T (a hash).value.found hash (a hash).value.banks=b hash := by
    intro hash
    rw [(postA hash).2.1,(postA hash).2.2.1,found hash,←node,cut.rows]
  have execution : ∀ hash,correct bits T state.certificate.next state.nextSlot input ins pivot y hash (old hash)=
      ⟨⟨built.state.nextNode,built.state.nextSlot,(c hash).value⟩,
        PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units (b hash)+PaperVerifierMeter.units (c hash)+128,0⟩ := by
    intro hash
    unfold correct
    change (let changed := (PaperBoundaryApplyMean.apply bits state.certificate.next (a hash).value.nextSlot (a hash).value.rows
            ins pivot y T (a hash).value.found hash (a hash).value.banks)
      ;let seeded := PaperBoundarySeedMean.seed bits changed.value.rows hash changed.value.registers.banks
      ;(⟨⟨changed.value.registers.nextNode,changed.value.registers.nextSlot,seeded.value⟩,
        PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units changed+PaperVerifierMeter.units seeded+128,0⟩ : PaperVerifierMeter.Result Registers))=_
    rw [edited hash]
    dsimp only
    rw [(postB hash).2.1,(postB hash).2.2.1,(postB hash).2.2.2]
  refine ⟨nr,bd,nc,bdc,newCells,newShape,built.rows.map Prod.fst,?_,?_,finalClosed,?_,?_,finalModel,finalDone,history,?_,seeded.2.2.1,?_,?_,?_⟩
  · intro hash;rw [execution hash]
    refine ⟨postC hash,?_,?_⟩
    · change built.state.nextNode=source.state.certificate.next
      rw [sourceState];rfl
    · change built.state.nextSlot=source.state.nextSlot
      rw [sourceState];rfl
  · rw [sourceState];exact representedC
  · rw [sourceDone];exact stableB.done
  · exact done_closed bits source.state source.done newCells _ newShape finalModel finalDone finalClosed.counter
  · rw [history]
    have absent : pivot∉pre := by intro hp;exact (List.nodup_append.mp ho.2.1).2.2 pivot hp pivot (by simp) rfl
    exact CellUpdate.corrected_equiv_prefix ins E r pivot y V pre suffix (interpret cells shape) hr hn absent ha he
  · have h1 : ar.length≤records.length+256*envelope := stableA.certificate_length
    have h2 : br.length≤ar.length+40 := stableB.certificate_length
    have h3 : nr.length≤br.length+1024*(built.rows.length+PaperRecordingStep.rowMass built.rows+1) := growthC
    rw [rowMass] at h3
    change nr.length≤records.length+4096*envelope
    clear_value *
    clear execution edited finalClosed finalDone finalModel history sourceDone sourceState seeded
    clear meanC growthC closedC representedC postC roomC rowMass seedRows seedDomains
    clear newMembers oldMembers assembled stableB postB meanB roomB
    clear found positive active classified hslotCut cutClosed cutWord domains counters slot node
    clear cut stableA postA meanA preparationRoom valid replay keptLength slotWord
    clear hmem doneClosed hdone hc hrep hold hi he ho ha hkeep hy hn hr hd hm
    clear hw hsize hT hpivot hx hinput hnext hslot hroom droom
    omega
  · exact Nat.le_trans stableB.done_length stableA.done_length
  · have cost : (fun hash => PaperVerifierMeter.units (correct bits T state.certificate.next state.nextSlot input ins pivot y hash (old hash)))=
        (fun hash => PaperVerifierMeter.units (a hash)+PaperVerifierMeter.units (b hash)+PaperVerifierMeter.units (c hash)+128) := by
      funext hash;exact (congrArg PaperVerifierMeter.units (execution hash)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (a hash))≤4398046511104*envelope*PaperAffineHash.samples width := meanA
    have mb : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (b hash))≤1099511627776*(input.length+1)*PaperAffineHash.samples width := by
      rw [←oldMembers];exact meanB
    have mc : PaperAffineHash.mean (fun hash => PaperVerifierMeter.units (c hash))≤
        1073741824*(built.rows.length+input.length+1)*PaperAffineHash.samples width := by rw [←rowMass];exact meanC
    have factor : 4398046511104*envelope+1099511627776*(input.length+1)+1073741824*(built.rows.length+input.length+1)+128≤17592186044416*envelope := by
      clear_value *
      clear meanA meanB meanC ma mb mc
      omega
    have final := Nat.mul_le_mul_right (PaperAffineHash.samples width) factor
    change _≤17592186044416*envelope*PaperAffineHash.samples width
    simp only [Nat.add_mul,Nat.mul_assoc] at final ma mb mc ⊢
    clear_value *
    clear meanA meanB meanC
    omega

end DynamicLexBFS.PaperBoundaryCorrectMean
