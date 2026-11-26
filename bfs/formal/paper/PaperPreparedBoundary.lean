module
public import PaperBoundaryQueryMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2, LEX:lem:correction and LEX:thm:complexity: the complete accepted
preparation feeds its returned banks and rows directly into boundary discovery.
The old replay derives the active fragment, target, event, slots and domains.
No supplied post-preparation family or desired next invariant is a premise. -/
namespace DynamicLexBFS.PaperPreparedBoundary
open History Completion CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperLeafFringeMean

structure Output where
  rows : List (Nat × List Nat)
  nextSlot : Nat
  found : Option ((Nat × MemberLists.CellEvent Nat) × List Nat)
  banks : Banks

def prepareLocate {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat) (pivot y : Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) : PaperVerifierMeter.Result Output :=
  let prepared := PaperPrepareMean.prepare bits T nextNode nextSlot input seed old
  let found := PaperBoundaryQuery.discover bits prepared.value.rows pivot y T seed prepared.value.banks
  ⟨⟨prepared.value.rows,prepared.value.nextSlot,found.value.1,found.value.2⟩,
    PaperVerifierMeter.units prepared+PaperVerifierMeter.units found+128,0⟩

theorem collection_counters (groups : List (Nat × List Nat)) (state : CollapseView.State Nat) :
    (CutCollect.execute groups state).rows.length=groups.length ∧
    (CutCollect.execute groups state).state.nextNode=state.nextNode ∧
    (CutCollect.execute groups state).state.nextSlot=state.nextSlot+groups.length := by
  have rows : (CutCollect.execute groups state).rows.length=groups.length := by
    induction groups generalizing state with
    | nil => rfl
    | cons row rest ih => simp only [CutCollect.execute,List.length_cons,ih]
  have node := CutLoop.next_node groups state
  have slot := CutLoop.next_slot groups state
  rw [←CutCollect.state_eq] at node slot
  exact ⟨rows,node,slot⟩

theorem pending_domains (bits T : Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (hs : StoredExecutable.Supported state) (input : List Nat) (cells : Nat → List Nat) (shape : Shape Nat)
    (old : Tree Nat) (hr : CutPending.Result old T input (StoredExecutable.prepare state done T hs input) cells shape)
    (hnode : state.certificate.next<2^bits) (hslot : state.nextSlot+input.length<2^bits) :
    let source := StoredExecutable.prepare state done T hs input
    PaperCellMapWord.Closed bits source.view.stores.cell ∧
      (∀ row,row∈source.rows → row.1<2^bits) ∧ source.rows.length≤input.length := by
  let source := StoredExecutable.prepare state done T hs input
  have counters := collection_counters (StoredExecutable.reconstruct state done T hs input).cells (CollapseView.ofMachine state done)
  have count : source.rows.length≤input.length := by
    have h := BoundaryProgram.rows_count (CutContext.liveCells cells shape)
      (fun row hrow => (CutContext.live_cell_contents cells shape row hrow).2)
    rw [←hr.rows,hr.members] at h
    exact h
  have nodes : source.view.nextNode=state.certificate.next := counters.2.1
  have slots : source.view.nextSlot=state.nextSlot+source.rows.length := by
    have h:=counters.2.2
    change source.view.nextSlot=state.nextSlot+_ at h
    rw [←counters.1] at h
    exact h
  refine ⟨PaperBoundaryQuery.model_cell_closed bits source.view cells shape hr.model (by rw [nodes];exact hnode),?_,count⟩
  intro row hrow
  apply PaperBoundaryQuery.model_row_keys bits source.view cells shape hr.model (by rw [slots];omega) row
  rw [←hr.rows]
  exact hrow

theorem prepared_discovery_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot])
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : pre.length+1<2^bits)
    (hx : ∀ v,v∈input → v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+1024*(input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done (pre.length+1) hs input
    let envelope := input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape ctx fragment e,
      (∀ seed,Models seed nr dr nc nd
          (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)).value.banks ∧
        (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)).value.rows=source.rows ∧
        (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)).value.nextSlot=source.view.nextSlot ∧
        (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)).value.found=
          some ((root fragment,e),slots fragment)) ∧
      PaperPrepareMean.Post bits records doneRecords nr dr envelope source ∧
      CutPending.Result (interpret cells shape) (pre.length+1) input source newCells newShape ∧
      newShape=plug ctx fragment ∧ interpret newCells fragment=embed pivot (pre.length+1) e ∧
      BoundaryClassified.Event (E pivot) e ∧ y∈MemberLists.contents e ∧ BoundaryContext.Separated pivot (pre.length+1) ctx ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)))≤
        4398046511104*envelope*PaperAffineHash.samples width := by
  let kept := pre++[pivot]
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let source := StoredExecutable.prepare state done (pre.length+1) hs input
  let envelope := input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1
  have valid : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have history : Equiv (interpret cells shape) (History.run E 1 (kept++suffix) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using he
  have length : kept.length=pre.length+1 := by simp only [kept,List.length_append,List.length_singleton]
  have preparation := PaperPrepareMean.prepare_mean bits E r V kept suffix input state done cells order shape hm hd hr hn valid history hi
    records doneRecords cc dc old hold hrep hc hdone doneClosed hmem hw hsize (by rw [length];exact hT) hx hinput hslot
    (by rw [length];omega) droom
  rw [length] at preparation
  obtain ⟨nr,dr,ac,ad,newCells,newShape,postA,stable,cut,meanA⟩ := preparation
  have domains := pending_domains bits (pre.length+1) state done hs input newCells newShape (interpret cells shape) cut hc.counter hslot
  have remaining := StoredPrefix.cut_remaining E r V kept suffix (interpret cells shape) hr hn (by simp [kept]) valid history
  have ycut : y∈(fringe (History.cut (pre.length+1) (interpret cells shape))).flatten := by
    rw [length] at remaining
    exact remaining.mem_iff.mpr ((mem_remaining V kept y).mpr ⟨hy,hkeep⟩)
  obtain ⟨ctx,fragment,e,hshape,hevent,eventClass,member,separated,found⟩ :=
    PaperBoundaryQuery.recorded_source source.view newCells newShape E r pivot y V pre suffix (interpret cells shape)
      cut.model he cut.history ycut
  let a := fun seed => PaperPrepareMean.prepare bits (pre.length+1) state.certificate.next state.nextSlot input seed (old seed)
  let afterA := fun seed => (a seed).value.banks
  have room : nr.length+57<2^(width-2) := by
    have h : nr.length≤records.length+256*envelope := stable.certificate_length
    dsimp only [envelope] at h
    omega
  obtain ⟨nc,postB,meanB⟩ := PaperBoundaryQuery.query_mean bits pivot y (pre.length+1) source.rows source.view
    nr dr ac ad afterA (fun seed => (postA seed).1) stable.certificate stable.heap_closed domains.1 hw hsize domains.2.1 room
  let b := fun seed => PaperBoundaryQuery.discover bits source.rows pivot y (pre.length+1) seed (afterA seed)
  have execution : ∀ seed,prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)=
      ⟨⟨source.rows,source.view.nextSlot,(b seed).value.1,(b seed).value.2⟩,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
    intro seed
    unfold prepareLocate
    change (let found := PaperBoundaryQuery.discover bits (a seed).value.rows pivot y (pre.length+1) seed (afterA seed)
      ;(⟨⟨(a seed).value.rows,(a seed).value.nextSlot,found.value.1,found.value.2⟩,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units found+128,0⟩ : PaperVerifierMeter.Result Output))=_
    rw [(postA seed).2.1,(postA seed).2.2]
  refine ⟨nr,dr,nc,ad,newCells,newShape,ctx,fragment,e,?_,stable,cut,hshape,hevent,eventClass,member,separated,?_⟩
  · intro seed;rw [execution seed]
    exact ⟨(postB seed).1,rfl,rfl,(postB seed).2.trans (by rw [cut.rows];exact found)⟩
  · have cost : (fun seed => PaperVerifierMeter.units
        (prepareLocate bits (pre.length+1) state.certificate.next state.nextSlot input pivot y seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
      funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤2199023255552*envelope*PaperAffineHash.samples width := meanA
    have factor : 33554432*((source.rows.map Prod.snd).flatten.length+source.rows.length+1)≤67108864*envelope := by
      rw [cut.members]
      have h : source.rows.length≤input.length := domains.2.2
      dsimp only [envelope]
      omega
    have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤67108864*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanB (Nat.mul_le_mul_right (PaperAffineHash.samples width) factor)
    have base : PaperAffineHash.samples width≤envelope*PaperAffineHash.samples width := by
      have h : 1≤envelope := by dsimp only [envelope];omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) h
    change _≤4398046511104*envelope*PaperAffineHash.samples width
    simp only [Nat.mul_assoc] at ma mb ⊢
    omega

end DynamicLexBFS.PaperPreparedBoundary
