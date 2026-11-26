module
public import PaperWholeSpaceSweepLoop
public import PaperWholeSpaceGroupingDomain

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem refine_correct_with_domains {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v=true) (hn : neighbors.Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v ∈ neighbors, PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    let view := meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records
    let groups := NeighborGroups.groups state.partition.members.owner neighbors
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (History.refine pivot time A (interpret cells shape)) ∧
      view.words≤65536*(neighbors.length+1) ∧ view.calls≤256*(neighbors.length+1) ∧
      (PaperWholeSpaceScratch.Empty bits records → PaperWholeSpaceScratch.Empty bits view.records) ∧
      PaperWholeSpaceEntry.CertificateFrame bits records view.records := by
  let input := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let groups := NeighborGroups.groups state.partition.members.owner neighbors
  let a := meaning (PaperGroupingCollect.collect width bits neighbors) c records
  let b := meaning (PaperGroupingWord.group width bits input.value) a.cursor a.records
  have collected := PaperGroupingCollect.collect_correct bits neighbors records state.partition.members c hm.partition.members hw hv
  have hx := PaperGroupingCollect.collected_bounds bits neighbors state.partition.members hc.partition.members hv
  have hi : input.value.length≤neighbors.length := (PaperRecordingGroups.collect_refines _ neighbors).2.2
  have domain : ∀ z ∈ input.value, z.2<2^bits ∧ z.1<2^bits :=
    fun z hz => ⟨PaperMemberWordModel.cell_bound bits z.2 (hx z hz).1,
      PaperMemberWordModel.vertex_bound bits z.1 (hx z hz).2⟩
  have grouped := PaperGroupingWord.group_correct bits input.value a.records a.cursor hw domain (by omega)
  have groupEq : (PaperRecordingGroups.group input.value).value=groups := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    change FringeGrouping.groups input.value = FringeGrouping.groups (NeighborGroups.collect state.partition.members.owner neighbors).1
    rw [(PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).1]
  have hl : groups.length≤input.value.length := by
    rw [← groupEq,(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_length_le input.value
  have hmass : PaperRecordingStep.rowMass groups=input.value.length := by
    rw [← groupEq,(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_mass input.value
  have codes : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v := by
    rw [← groupEq]
    exact PaperGroupingCollect.grouped_bounds bits input.value hx
  have ma : Rep bits a.records state := by rw [collected.2.1]; exact hm
  have mb := PaperGroupingWordModel.machine_frame bits a.records b.records state ma grouped.2.1 hsize
  have outer : PaperIndexedWordFrame.Keeps (PaperMemberWordModel.Outer bits) a.records b.records := by
    rintro q (⟨slot,hslot,rfl⟩ | ⟨slot,hslot,rfl⟩)
    · exact grouped.2.1 _ ⟨4,0,slot,by decide,Nat.two_pow_pos bits,hslot,rfl⟩
    · exact grouped.2.1 _ ⟨5,0,slot,by decide,Nat.two_pow_pos bits,hslot,rfl⟩
  have tagged : PaperMachineFrame.Frame bits a.records b.records := by
    rintro q ⟨i,f,hi,hf,rfl⟩
    exact grouped.2.1 _ ⟨7,i,f,by decide,hi,hf,rfl⟩
  have oa : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) a.records := by
    rw [collected.2.1]
    exact ho
  have ua : NoUnused bits a.records := by rw [collected.2.1]; exact hu
  have ob := PaperWholeSpaceOuterCallers.support_frame bits (0 :: order) a.records b.records oa outer
  have ub := keep_tagged bits a.records b.records ua tagged
  let rest := meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) b.cursor b.records
  obtain ⟨outOrder,outShape,ok,semantic,owned,legal,history,words,calls,frame,certFrame⟩ :=
    loop_correct_with_domains (width:=width) bits groups pivot time b.records state b.cursor cells order shape A model
      (CertificateSweep.computed_matches state cells order shape neighbors A model ha hn)
      (NeighborGroups.touched_keys_unique state.partition.members.owner neighbors)
      mb hc ob ub (by omega) hsize codes hpivot htime (by omega)
      (PaperMachineWordLoop.cell_mono bits _ _ (by omega) hslot)
  have equivalence := CertificatePending.computed_pending state.partition.members.owner cells neighbors pivot time A shape
    model.partition.members.1 ha
  have finalHistory :
      Equiv (interpret (NeighborSweep.loopCells groups state.nextSlot cells) outShape)
        (History.refine pivot time A (interpret cells shape)) := by
    rw [←equivalence]
    exact history
  simp only [refine,meaning_charge,meaning_bind]
  rw [collected.1,grouped.1,groupEq]
  refine ⟨outOrder,outShape,⟨ok.represented,ok.closed,ok.answer⟩,semantic,owned,legal,finalHistory,?_,?_,?_,?_⟩
  · change a.words+(b.words+rest.words)+64≤65536*(neighbors.length+1)
    have aw : a.words=64*(neighbors.length+1) := collected.2.2.1
    have bw : b.words≤8192*(input.value.length+1) := grouped.2.2.1
    have sw : rest.words≤8192*(groups.length+PaperRecordingStep.rowMass groups+1) := words
    rw [hmass] at sw
    omega
  · change a.calls+(b.calls+rest.calls)≤256*(neighbors.length+1)
    have ac : a.calls=neighbors.length := collected.2.2.2
    have bc : b.calls≤8*(input.value.length+1) := grouped.2.2.2.1
    have sc : rest.calls≤66*(groups.length+PaperRecordingStep.rowMass groups) := calls
    rw [hmass] at sc
    omega
  · intro clean
    have cleanA : PaperWholeSpaceScratch.Empty bits a.records := by rw [collected.2.1]; exact clean
    have restores := PaperWholeSpaceGroupingTrace.group_restores (width:=width) bits input.value
      a.records a.cursor hw domain (by omega) cleanA.2
    have cleanB : PaperWholeSpaceScratch.Empty bits b.records :=
      PaperWholeSpaceScratch.transport bits a.records b.records cleanA (fun q _ => restores q)
    exact PaperWholeSpaceScratch.transport bits b.records rest.records cleanB frame
  · have first : PaperWholeSpaceEntry.CertificateFrame bits records a.records := by
      rw [collected.2.1]
      exact PaperIndexedWordFrame.keeps_refl _ _
    have group := PaperWholeSpaceEntry.group_domain (width:=width) bits input.value a.records a.cursor hw
      (fun z mem => (domain z mem).1)
    exact PaperIndexedWordFrame.keeps_trans _ records a.records _
      first (PaperIndexedWordFrame.keeps_trans _ a.records b.records _ group certFrame)

theorem refine_correct_with_scratch {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v=true) (hn : neighbors.Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v ∈ neighbors, PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    let view := meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records
    let groups := NeighborGroups.groups state.partition.members.owner neighbors
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (History.refine pivot time A (interpret cells shape)) ∧
      view.words≤65536*(neighbors.length+1) ∧ view.calls≤256*(neighbors.length+1) ∧
      (PaperWholeSpaceScratch.Empty bits records → PaperWholeSpaceScratch.Empty bits view.records) := by
  obtain ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls,scratch,_⟩ :=
    refine_correct_with_domains bits neighbors pivot time records state c cells order shape A model ha hn
      hm hc ho hu hw hsize hv hpivot htime hnext hslot
  exact ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls,scratch⟩

theorem refine_correct {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v=true) (hn : neighbors.Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v ∈ neighbors, PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    let view := meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records
    let groups := NeighborGroups.groups state.partition.members.owner neighbors
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (History.refine pivot time A (interpret cells shape)) ∧
      view.words≤65536*(neighbors.length+1) ∧ view.calls≤256*(neighbors.length+1) := by
  obtain ⟨outOrder,outShape,correct,semantic,owned,legal,history,words,calls,_⟩ :=
    refine_correct_with_scratch (width:=width) bits neighbors pivot time records state c cells order
      shape A model ha hn hm hc ho hu hw hsize hv hpivot htime hnext hslot
  exact ⟨outOrder,outShape,correct,semantic,owned,legal,history,words,calls⟩

theorem refine_expected {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (ha : ∀ v, v ∈ neighbors ↔ A v=true) (hn : neighbors.Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v ∈ neighbors, PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1))
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hd : ∀ seed, PaperLinearDictionary.Model seed (old seed) records)
    (hcursor : ∀ seed, (old seed).cursor=c)
    (hroom : records.length+256*(neighbors.length+1)<2^(width-2)) :
    let p := refine width bits state.certificate.next state.nextSlot neighbors pivot time
    let view := meaning p c records
    let final := result (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state
    (∀ seed, PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 view.records ∧
      (run seed p (old seed)).value.1=(final.certificate.next,final.nextSlot)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
      134217728*(neighbors.length+1)*PaperAffineHash.samples width := by
  let p := refine width bits state.certificate.next state.nextSlot neighbors pivot time
  let view := meaning p c records
  obtain ⟨_,_,ok,_,_,_,_,words,calls⟩ := refine_correct (width:=width) bits neighbors pivot time records
    state c cells order shape A model ha hn hm hc ho hu hw hsize hv hpivot htime hnext hslot
  have hcalls : view.calls≤256*(neighbors.length+1) := calls
  have hwords : view.words≤65536*(neighbors.length+1) := words
  have room : records.length+view.calls<2^(width-2) := by omega
  have fact := PaperRequestMean.correct_mean (by omega : 2≤width) p old c records hd hcursor room
  have volume : view.words+262144*(view.calls+1)≤134217728*(neighbors.length+1) := by omega
  exact ⟨fun seed => ⟨(fact.1 seed).1,(fact.1 seed).2.1.trans ok.answer⟩,
    Nat.le_trans fact.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) volume)⟩

end DynamicLexBFS.PaperWholeSpaceSweep
