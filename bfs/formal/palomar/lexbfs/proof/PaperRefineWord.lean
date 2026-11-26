module
public import PaperGroupingCollect

@[expose] public section

namespace DynamicLexBFS.PaperRefineWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord

def refine (width bits next slot : Nat) (neighbors : List Nat) (pivot time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperGroupingCollect.collect width bits neighbors) (fun input =>
    bind (PaperGroupingWord.group width bits input) (fun groups =>
      PaperMachineWordLoop.loop width bits groups pivot time next slot)))

theorem refine_correct {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v,v∈neighbors → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    let view := meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records
    Correct bits view (PaperRecordingStep.refine state neighbors pivot time).value ∧
    view.words≤65536*(neighbors.length+1) ∧ view.calls≤256*(neighbors.length+1) := by
  let input := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let groups := PaperRecordingGroups.group input.value
  let a := meaning (PaperGroupingCollect.collect width bits neighbors) c records
  have ha := PaperGroupingCollect.collect_correct bits neighbors records state.partition.members c hm.partition.members hw hv
  have hx := PaperGroupingCollect.collected_bounds bits neighbors state.partition.members hc.partition.members hv
  have hi := (PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).2.2
  have hl : groups.value.length≤input.value.length := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_length_le input.value
  have hmass : PaperRecordingStep.rowMass groups.value=input.value.length := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_mass input.value
  let b := meaning (PaperGroupingWord.group width bits input.value) a.cursor a.records
  have hb := PaperGroupingWord.group_correct bits input.value a.records a.cursor hw
    (fun z hz => ⟨PaperMemberWordModel.cell_bound bits z.2 (hx z hz).1,PaperMemberWordModel.vertex_bound bits z.1 (hx z hz).2⟩)
    (by change input.value.length≤neighbors.length at hi;omega)
  have hm' : Rep bits a.records state := by rw [ha.2.1];exact hm
  have hbm := PaperGroupingWordModel.machine_frame bits a.records b.records state hm' hb.2.1 hsize
  let d := meaning (PaperMachineWordLoop.loop width bits groups.value pivot time state.certificate.next state.nextSlot) b.cursor b.records
  have hd := PaperMachineWordLoop.loop_correct (width:=width) bits groups.value pivot time b.records state b.cursor hbm hc (by omega) hsize
    (PaperGroupingCollect.grouped_bounds bits input.value hx) hpivot htime
    (by change input.value.length≤neighbors.length at hi;omega)
    (PaperMachineWordLoop.cell_mono bits _ _ (by change input.value.length≤neighbors.length at hi;omega) hslot)
  simp only [refine,meaning_charge,meaning_bind]
  rw [ha.1,hb.1]
  rw [PaperGroupingSource.refine_value]
  refine ⟨⟨hd.1.represented,hd.1.closed,hd.1.answer⟩,?_,?_⟩
  · change a.words+(b.words+d.words)+64≤65536*(neighbors.length+1)
    have haw := ha.2.2.1;have hbw := hb.2.2.1;have hdw := hd.2.1
    change a.words=64*(neighbors.length+1) at haw
    change b.words≤8192*(input.value.length+1) at hbw
    change input.value.length≤neighbors.length at hi
    change d.words≤8192*(groups.value.length+PaperRecordingStep.rowMass groups.value+1) at hdw
    rw [hmass] at hdw
    omega
  · change a.calls+(b.calls+d.calls)≤256*(neighbors.length+1)
    have hac := ha.2.2.2;have hbc := hb.2.2.2.1;have hdc := hd.2.2
    change a.calls=neighbors.length at hac
    change b.calls≤8*(input.value.length+1) at hbc
    change input.value.length≤neighbors.length at hi
    change d.calls≤64*(groups.value.length+PaperRecordingStep.rowMass groups.value) at hdc
    rw [hmass] at hdc
    omega

theorem refine_mean {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v,v∈neighbors → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1))
    (hroom : records.length+256*(neighbors.length+1)<2^(width-2)) :
    let p := refine width bits state.certificate.next state.nextSlot neighbors pivot time
    let spec := meaning p c records
    let out := (PaperRecordingStep.refine state neighbors pivot time).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.certificate.next,out.nextSlot)) ∧ Rep bits spec.records out ∧ Closed bits out ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤134217728*(neighbors.length+1)*PaperAffineHash.samples width := by
  have hp := refine_correct bits neighbors pivot time records state c hm hc hw hsize hv hpivot htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (refine width bits state.certificate.next state.nextSlot neighbors pivot time) old c records hdict hcursor (by have hb := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1.answer⟩,hp.1.represented,hp.1.closed,?_⟩
  have hb : (meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records).words+
      262144*((meaning (refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records).calls+1)≤134217728*(neighbors.length+1) := by
    have hw' := hp.2.1;have hc' := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem pop_counters (state : CertificateMachine.State Nat) (source v time : Nat) :
    (PaperRecordingStep.machinePop state source v time).value.certificate.next≤state.certificate.next+2 ∧
    (PaperRecordingStep.machinePop state source v time).value.nextSlot=state.nextSlot := by
  refine ⟨?_,rfl⟩
  change (PaperRecordingStep.certificatePop state.certificate ((state.cellNode source).getD 0) source v time
    (PaperRecordingCells.emptyCell (PaperRecordingFront.pop state.partition).value.2.members source).value).value.next≤state.certificate.next+2
  cases he : (PaperRecordingCells.emptyCell (PaperRecordingFront.pop state.partition).value.2.members source).value with
  | false => exact fork_counter state.certificate ((state.cellNode source).getD 0) (.pop v) time (.done v time) (.cell source)
  | true =>
    cases ho : state.certificate.heap ((state.cellNode source).getD 0) <;>
      simp only [PaperRecordingStep.certificatePop,ite_true,PaperRecordingStep.replaceData,ho] <;> omega

def advance (width bits next slot source v time : Nat) (neighbors : List Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (pop width bits next slot source v time) (fun regs =>
    refine width bits regs.1 regs.2 neighbors v time))

theorem advance_correct {width : Nat} (bits source v time : Nat) (neighbors : List Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits)
    (hn : ∀ u,u∈neighbors → PaperMemberWordModel.Vertex bits u) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    let view := meaning (advance width bits state.certificate.next state.nextSlot source v time neighbors) c records
    Correct bits view (PaperRecordingStep.advance state source v time neighbors).value ∧
    view.words≤131072*(neighbors.length+1) ∧ view.calls≤512*(neighbors.length+1) := by
  let firstSource := PaperRecordingStep.machinePop state source v time
  let first := meaning (pop width bits state.certificate.next state.nextSlot source v time) c records
  have hp := pop_correct (width:=width) bits source v time records state c hm hc (by omega) hsize hs hv htime (by omega)
  have hpc := pop_bounds (width:=width) bits source v time records state c hm hc (by omega) hsize hs hv htime (by omega)
  have hcount := pop_counters state source v time
  have ht := refine_correct bits neighbors v time first.records firstSource.value first.cursor hp.1.represented hp.1.closed hw hsize hn hv htime
    (by change firstSource.value.certificate.next≤state.certificate.next+2 ∧ _ at hcount;omega)
    (by rw [hcount.2];exact hslot)
  simp only [advance,meaning_charge,meaning_bind]
  rw [hp.1.answer]
  rw [PaperGroupingSource.advance_value]
  refine ⟨⟨ht.1.represented,ht.1.closed,ht.1.answer⟩,?_,?_⟩
  · change first.words+(meaning (refine width bits firstSource.value.certificate.next firstSource.value.nextSlot neighbors v time) first.cursor first.records).words+64≤131072*(neighbors.length+1)
    have hw' := ht.2.1;have hpw := hpc.1
    change first.words≤4096 at hpw
    omega
  · change first.calls+(meaning (refine width bits firstSource.value.certificate.next firstSource.value.nextSlot neighbors v time) first.cursor first.records).calls≤512*(neighbors.length+1)
    have hc' := ht.2.2;have hpc' := hpc.2
    change first.calls≤64 at hpc'
    omega

theorem advance_mean {width : Nat} (bits source v time : Nat) (neighbors : List Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits)
    (hn : ∀ u,u∈neighbors → PaperMemberWordModel.Vertex bits u) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1))
    (hroom : records.length+512*(neighbors.length+1)<2^(width-2)) :
    let p := advance width bits state.certificate.next state.nextSlot source v time neighbors
    let spec := meaning p c records
    let out := (PaperRecordingStep.advance state source v time neighbors).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.certificate.next,out.nextSlot)) ∧ Rep bits spec.records out ∧ Closed bits out ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤268435456*(neighbors.length+1)*PaperAffineHash.samples width := by
  have hp := advance_correct bits source v time neighbors records state c hm hc hw hsize hs hv hn htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (advance width bits state.certificate.next state.nextSlot source v time neighbors) old c records hdict hcursor (by have hb := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1.answer⟩,hp.1.represented,hp.1.closed,?_⟩
  have hb : (meaning (advance width bits state.certificate.next state.nextSlot source v time neighbors) c records).words+
      262144*((meaning (advance width bits state.certificate.next state.nextSlot source v time neighbors) c records).calls+1)≤268435456*(neighbors.length+1) := by
    have hw' := hp.2.1;have hc' := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperRefineWord
