module
public import PaperDrainMean
public import PaperCutCollectMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: the complete reconstruction/drain/collection preparation caller.
Every phase consumes the preceding phase's returned banks. The old recording
supplies the actual roots, counter fuel, traversal multiplicity and final
pending-cut invariant. Numeric domains are old inputs; no future bank family,
desired visit budget or total expected-cost premise is supplied. -/
namespace DynamicLexBFS.PaperPrepareMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

theorem reconstruction_mean_growth {width : Nat} (bits T : Nat) (input : List Nat)
    (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (shape : Shape Nat) (cells : Nat → List Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : StoredExecutable.Supported state) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ v,v∈input → v<2^bits) (hn : input.length<2^bits)
    (hroom : records.length+256*(input.length+EventCharge.laterEvents T (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+1<2^(width-2)) :
    ∃ nr nc nd,
      (∀ seed,Models seed nr doneRecords nc nd (PaperLeafFringeMean.reconstruct bits T input seed (old seed)).value.2 ∧
        (PaperLeafFringeMean.reconstruct bits T input seed (old seed)).value.1=
          (PaperStoredComposition.reconstruct state done T hs input).value) ∧
      PaperMachineWord.Rep bits nr state ∧ PaperPositionWordModel.Rep bits nr (fun _ => none) ∧
      nr.length≤records.length+128*(input.length+EventCharge.laterEvents T (interpret cells shape)+1) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperLeafFringeMean.reconstruct bits T input seed (old seed)))≤
        274877906944*(input.length+EventCharge.laterEvents T (interpret cells shape)+1)*PaperAffineHash.samples width := by
  obtain ⟨nr,nc,nd,post,represented,empty,mean⟩ := PaperLeafFringeMean.reconstruct_mean bits T input state done shape cells
    hv he hs records doneRecords cc dc old hold hm hc hdone doneClosed hmem hw hsize hT hx hn hroom droom
  have growth : nr.length≤records.length+128*(input.length+EventCharge.laterEvents T (interpret cells shape)+1) := by
    obtain ⟨ca,da,prepared,_⟩ := leaves_mean bits input state done records doneRecords cc dc old hold hm hc hdone
      hw hsize hx (by omega) droom
    let pairs := (PaperCutPreparation.leaves state done input).value
    have domains := source_pairs bits input state done hc doneClosed hx
    let next := fun seed => (leaves bits input seed (old seed)).value.2.certificate
    let p := PaperFringeMean.program width bits T pairs
    let view := meaning p ca records
    have fringe := PaperFringeMean.stored_mean (width:=width) bits T pairs state shape cells hv he hs records ca next
      (fun seed => (prepared seed).1.certificate) (fun seed => (prepared seed).1.certificate_cursor)
      hm hc.certificate hmem hw hsize hT domains.2 (by rw [domains.1];exact hn) (by rw [domains.1];exact hroom)
    let seed := PaperAffineHash.sample width 0 0
    have execution : PaperLeafFringeMean.reconstruct bits T input seed (old seed)=
        ⟨((run seed p (next seed)).value.1,
          ⟨(run seed p (next seed)).value.2,(leaves bits input seed (old seed)).value.2.done⟩),
          PaperVerifierMeter.units (leaves bits input seed (old seed))+PaperVerifierMeter.units (run seed p (next seed))+128,0⟩ := by
      unfold PaperLeafFringeMean.reconstruct
      change (let out := run seed (PaperFringeMean.program width bits T (leaves bits input seed (old seed)).value.1) (next seed)
        ;(⟨(out.value.1,⟨out.value.2,(leaves bits input seed (old seed)).value.2.done⟩),
          PaperVerifierMeter.units (leaves bits input seed (old seed))+PaperVerifierMeter.units out+128,0⟩ :
          PaperVerifierMeter.Result (List (Nat × List Nat) × Banks)))=_
      rw [(prepared seed).2]
    have counts := congrArg (fun out : PaperVerifierMeter.Result (List (Nat × List Nat) × Banks) => out.value.2.certificate.count) execution
    have same : nr.length=view.records.length := by
      calc
        nr.length=(PaperLeafFringeMean.reconstruct bits T input seed (old seed)).value.2.certificate.count :=
          ((post seed).1.certificate.count_eq).symm
        _=(run seed p (next seed)).value.2.count := counts
        _=view.records.length := (fringe.1 seed).1.count_eq
    rw [same]
    have g := PaperCutMeanDomains.fringe_growth (width:=width) bits T pairs state shape cells hv he hs records ca
      (hold seed).certificate.words hm hc.certificate hmem hw hsize hT domains.2 (by rw [domains.1];exact hn)
    rw [domains.1] at g
    exact g
  exact ⟨nr,nc,nd,post,represented,empty,growth,mean⟩

def prepare {width : Nat} (bits T nextNode nextSlot : Nat) (input : List Nat)
    (seed : PaperAffineHash.Seed width) (old : Banks) : PaperVerifierMeter.Result PaperCutCollectMean.Output :=
  let found := PaperLeafFringeMean.reconstruct bits T input seed old
  let drained := PaperDrainMean.drain bits input seed found.value.2
  let collected := PaperCutCollectMean.collect bits nextNode found.value.1 nextSlot seed drained.value
  ⟨collected.value,PaperVerifierMeter.units found+PaperVerifierMeter.units drained+PaperVerifierMeter.units collected+128,0⟩

structure Post (bits : Nat) (before beforeDone records doneRecords : List Entry) (envelope : Nat)
    (source : CutPending.Output Nat) : Prop where
  certificate : PaperReclaimMeanBase.Rep bits records doneRecords source.view.stores
  partition : PaperOuterWordModel.Rep bits records source.partition
  heap_closed : PaperCertificateWord.Closed bits source.view.stores.heap
  partition_closed : PaperOuterWordModel.Closed bits source.partition
  cells : PaperCellWordRange.Cells bits source.partition.outer
  certificate_length : records.length≤before.length+256*envelope
  done_length : doneRecords.length≤beforeDone.length

theorem prepare_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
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
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : pre.length<2^bits)
    (hx : ∀ v,v∈input → v<2^bits) (hinput : input.length<2^bits)
    (hslot : state.nextSlot+input.length<2^bits)
    (hroom : records.length+512*(input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+16<2^(width-2)) :
    let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
    let source := StoredExecutable.prepare state done pre.length hs input
    let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
    ∃ nr dr nc nd newCells newShape,
      (∀ seed,Models seed nr dr nc nd
          (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.banks ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.rows=source.rows ∧
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)).value.nextSlot=source.view.nextSlot) ∧
      Post bits records doneRecords nr dr envelope source ∧
      CutPending.Result (interpret cells shape) pre.length input source newCells newShape ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))≤
        2199023255552*envelope*PaperAffineHash.samples width := by
  let hs : StoredExecutable.Supported state := ⟨shape,hm.certificate,hm.footprint⟩
  let source := StoredExecutable.prepare state done pre.length hs input
  let envelope := input.length+EventCharge.laterEvents pre.length (interpret cells shape)+1
  let groups := (StoredExecutable.reconstruct state done pre.length hs input).cells
  let view := CollapseView.ofMachine state done
  obtain ⟨newCells,newShape,sourceCorrect⟩ := CutPending.prepare_correct_cost E r V pre suffix input state done cells order shape
    hm hd hr hn hv he hi
  have src : CutPending.Result (interpret cells shape) pre.length input source newCells newShape := sourceCorrect
  have found := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
  have groupEq : groups=StoredCut.cutCells cells pre.length shape := found.1
  have groupMass : (groups.map Prod.snd).flatten.length=input.length := by
    have h := src.members
    change ((CutCollect.execute groups view).rows.map Prod.snd).flatten=input at h
    rw [CutCollect.rows_values] at h
    exact congrArg List.length h
  have groupCount : groups.length≤input.length := by
    have h := PaperCutMeanDomains.cut_count cells pre.length shape
    rw [←groupEq,groupMass] at h
    exact h
  have groupKeys : ∀ entry,entry∈groups → entry.1<2^bits := by
    intro entry hentry
    apply PaperCutMeanDomains.cut_keys bits pre.length state.certificate cells shape hm.certificate hc.counter entry
    rw [←groupEq];exact hentry
  have collectBound : (CutCollect.execute groups view).charge≤56*input.length+
      16*EventCharge.laterEvents pre.length (interpret cells shape)+6 := by
    have h := src.charge
    change (StoredExecutable.reconstruct state done pre.length hs input).charge+
      (IndexedDrain.drain input state.partition).2+(CutCollect.execute groups view).charge+4≤_ at h
    omega
  let a := fun seed => PaperLeafFringeMean.reconstruct bits pre.length input seed (old seed)
  obtain ⟨ar,ac,adc,postA,representedA,_,growthA,meanA⟩ := reconstruction_mean_growth bits pre.length input state done shape cells
    hm.certificate hm.footprint hs records doneRecords cc dc old hold hrep hc hdone doneClosed hmem hw hsize hT hx hinput (by omega) (by omega)
  let afterA := fun seed => (a seed).value.2
  have answers : ∀ seed,(a seed).value.1=groups := by
    intro seed
    exact ((postA seed).2).trans (PaperStoredComposition.reconstruct_refines state done pre.length hs input).1
  have roomB : ar.length+32*input.length+32<2^(width-2) := by
    have h : ar.length≤records.length+128*envelope := growthA
    dsimp only [envelope] at h
    omega
  obtain ⟨br,bc,postB,stableB,meanB⟩ := PaperDrainMean.drain_mean bits input state.partition ar doneRecords ac adc afterA
    (fun seed => (postA seed).1) representedA.partition hc.partition hc.cells hw hsize roomB
  let b := fun seed => PaperDrainMean.drain bits input seed (afterA seed)
  let afterB := fun seed => (b seed).value
  have collectRep : PaperReclaimMeanBase.Rep bits br doneRecords view.stores :=
    ⟨PaperMachineFrame.node_rep bits ar br state.certificate.heap representedA.certificate (by omega) stableB.frame,
      PaperMachineFrame.map_rep bits ar br state.cellNode representedA.map hsize stableB.frame,hdone⟩
  have roomC : br.length+8*groups.length+16<2^(width-2) := by
    have h1 : ar.length≤records.length+128*envelope := growthA
    have h2:=stableB.growth
    dsimp only [envelope] at h1
    omega
  obtain ⟨cr,cd,cc',cdc,postC,stableC,meanC⟩ := PaperCutCollectMean.collect_mean bits groups view br doneRecords bc adc afterB
    postB collectRep hc.certificate hw hsize groupKeys (by change state.nextSlot+groups.length<2^bits;omega) roomC droom
  let c := fun seed => PaperCutCollectMean.collect bits state.certificate.next groups state.nextSlot seed (afterB seed)
  have execution : ∀ seed,prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)=
      ⟨(c seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (c seed)+128,0⟩ := by
    intro seed
    unfold prepare
    change (let out := PaperCutCollectMean.collect bits state.certificate.next (a seed).value.1 state.nextSlot seed (afterB seed)
      ;(⟨out.value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units out+128,0⟩ :
        PaperVerifierMeter.Result PaperCutCollectMean.Output))=_
    rw [answers seed]
  have drained := (PaperCutPreparation.drain_refines input state.partition).1
  have partRep : PaperOuterWordModel.Rep bits br (IndexedDrain.drain input state.partition).1 := by
    rw [←drained];exact stableB.represented
  refine ⟨cr,cd,cc',cdc,newCells,newShape,?_,?_,src,?_⟩
  · intro seed;rw [execution seed];exact postC seed
  · refine ⟨stableC.represented,
      PaperCutMeanDomains.partition_frame bits br cr (IndexedDrain.drain input state.partition).1 partRep hsize stableC.frame,
      stableC.heap_closed,?_,?_,?_,stableC.done_length⟩
    · change PaperOuterWordModel.Closed bits (IndexedDrain.drain input state.partition).1
      rw [←drained];exact stableB.closed
    · change PaperCellWordRange.Cells bits (IndexedDrain.drain input state.partition).1.outer
      rw [←drained];exact stableB.cells
    · have h1 : ar.length≤records.length+128*envelope := growthA
      have h2:=stableB.growth;have h3:=stableC.certificate_length
      dsimp only [envelope] at h1 ⊢
      omega
  · have cost : (fun seed => PaperVerifierMeter.units
        (prepare bits pre.length state.certificate.next state.nextSlot input seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (c seed)+128) := by
      funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤274877906944*envelope*PaperAffineHash.samples width := meanA
    have vb : 33554432*(input.length+1)≤33554432*envelope := by dsimp only [envelope];omega
    have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤33554432*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanB (Nat.mul_le_mul_right (PaperAffineHash.samples width) vb)
    have vc : 8589934592*((CutCollect.execute groups view).charge+1)≤549755813888*envelope := by
      dsimp only [envelope];omega
    have mc : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (c seed))≤549755813888*envelope*PaperAffineHash.samples width :=
      Nat.le_trans meanC (Nat.mul_le_mul_right (PaperAffineHash.samples width) vc)
    have base : PaperAffineHash.samples width≤envelope*PaperAffineHash.samples width := by
      have h : 1≤envelope := by dsimp only [envelope];omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PaperAffineHash.samples width) h
    change _≤2199023255552*envelope*PaperAffineHash.samples width
    simp only [Nat.mul_assoc] at ma mb mc ⊢
    omega

end DynamicLexBFS.PaperPrepareMean
