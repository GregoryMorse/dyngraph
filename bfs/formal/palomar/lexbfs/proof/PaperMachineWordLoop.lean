module
public import PaperMachineWord

@[expose] public section

namespace DynamicLexBFS.PaperMachineWordLoop
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter PaperMachineWord

def loop (width bits : Nat) : List (Nat × List Nat) → Nat → Nat → Nat → Nat → Program width (Nat × Nat)
  | [],_,_,next,slot => .halt (next,slot) 64
  | (source,hits)::rest,pivot,time,next,slot =>
    charge 64 (bind (split width bits next slot source hits pivot time) (fun regs =>
      loop width bits rest pivot time regs.1 regs.2))

theorem cell_mono (bits a b : Nat) (hab : a≤b) (hb : PaperMemberWordModel.Cell bits b) : PaperMemberWordModel.Cell bits a := by
  change 2*a<2^bits
  change 2*b<2^bits at hb
  omega

theorem loop_correct {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g,g∈groups → PaperMemberWordModel.Cell bits g.1 ∧ ∀ v,v∈g.2 → PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1)) :
    let p := loop width bits groups pivot time state.certificate.next state.nextSlot
    let view := meaning p c records
    Correct bits view (PaperRecordingStep.loop groups pivot time state).value ∧
    view.words≤8192*(groups.length+PaperRecordingStep.rowMass groups+1) ∧
    view.calls≤64*(groups.length+PaperRecordingStep.rowMass groups) := by
  induction groups generalizing records state c with
  | nil =>
    refine ⟨⟨hm,hc,rfl⟩,?_,?_⟩
    · change 64≤8192;decide
    · change 0≤0;decide
  | cons group rest ih =>
    rcases group with ⟨source,hits⟩
    have hgroup := hg (source,hits) List.mem_cons_self
    have hsnext : state.certificate.next+2<2^bits := by simp only [List.length_cons] at hnext;omega
    have hsslot : PaperMemberWordModel.Cell bits (state.nextSlot+1) := cell_mono bits _ _ (by simp only [List.length_cons];omega) hslot
    let firstSource := PaperRecordingStep.machineSplit state source hits pivot time
    let first := meaning (split width bits state.certificate.next state.nextSlot source hits pivot time) c records
    have hp := split_correct bits source hits pivot time records state c hm hc hw hsize hgroup.1 hgroup.2 hpivot htime hsnext hsslot
    have hb := split_bounds bits source hits pivot time records state c hm hc hw hsize hgroup.1 hgroup.2 hpivot htime hsnext hsslot
    have hcounts := split_counters state source hits pivot time
    have hn : firstSource.value.certificate.next+2*rest.length+2<2^bits := by
      simp only [List.length_cons] at hnext
      change firstSource.value.certificate.next≤state.certificate.next+2 ∧ _ at hcounts
      omega
    have hsl : PaperMemberWordModel.Cell bits (firstSource.value.nextSlot+rest.length+1) := by
      have he : firstSource.value.nextSlot=state.nextSlot+1 := hcounts.2
      rw [he]
      have heq : state.nextSlot+1+rest.length+1=state.nextSlot+((source,hits)::rest).length+1 := by
        simp only [List.length_cons]
        omega
      rw [heq]
      exact hslot
    have ht := ih first.records firstSource.value first.cursor hp.1.represented hp.1.closed
      (fun g hmem => hg g (List.mem_cons_of_mem _ hmem)) hn hsl
    simp only [loop,meaning_charge,meaning_bind]
    rw [hp.1.answer]
    refine ⟨⟨ht.1.represented,ht.1.closed,ht.1.answer⟩,?_,?_⟩
    · change first.words+(meaning (loop width bits rest pivot time firstSource.value.certificate.next firstSource.value.nextSlot)
        first.cursor first.records).words+64≤8192*((rest.length+1)+(hits.length+PaperRecordingStep.rowMass rest)+1)
      change first.words≤4096*(hits.length+1) ∧ first.calls≤64*(hits.length+1) at hb
      have htail := ht.2.1
      omega
    · change first.calls+(meaning (loop width bits rest pivot time firstSource.value.certificate.next firstSource.value.nextSlot)
        first.cursor first.records).calls≤64*((rest.length+1)+(hits.length+PaperRecordingStep.rowMass rest))
      change first.words≤4096*(hits.length+1) ∧ first.calls≤64*(hits.length+1) at hb
      have htail := ht.2.2
      omega

theorem loop_counters (groups : List (Nat × List Nat)) (pivot time : Nat) (state : CertificateMachine.State Nat) :
    (PaperRecordingStep.loop groups pivot time state).value.certificate.next≤state.certificate.next+2*groups.length ∧
    (PaperRecordingStep.loop groups pivot time state).value.nextSlot=state.nextSlot+groups.length := by
  induction groups generalizing state with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons group rest ih =>
    rcases group with ⟨source,hits⟩
    have hf := split_counters state source hits pivot time
    have ht := ih (PaperRecordingStep.machineSplit state source hits pivot time).value
    change (PaperRecordingStep.loop rest pivot time (PaperRecordingStep.machineSplit state source hits pivot time).value).value.certificate.next≤_ ∧
      (PaperRecordingStep.loop rest pivot time (PaperRecordingStep.machineSplit state source hits pivot time).value).value.nextSlot=_
    simp only [List.length_cons]
    omega

theorem loop_correct_mean {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g,g∈groups → PaperMemberWordModel.Cell bits g.1 ∧ ∀ v,v∈g.2 → PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1))
    (hroom : records.length+64*(groups.length+PaperRecordingStep.rowMass groups+1)<2^(width-2)) :
    let p := loop width bits groups pivot time state.certificate.next state.nextSlot
    let spec := meaning p c records
    let out := (PaperRecordingStep.loop groups pivot time state).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.certificate.next,out.nextSlot)) ∧
    Rep bits spec.records out ∧ Closed bits out ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤33554432*(groups.length+PaperRecordingStep.rowMass groups+1)*PaperAffineHash.samples width := by
  have hp := loop_correct bits groups pivot time records state c hm hc hw hsize hg hpivot htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (loop width bits groups pivot time state.certificate.next state.nextSlot) old c records hdict hcursor (by have hb := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1.answer⟩,hp.1.represented,hp.1.closed,?_⟩
  have hb : (meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records).words+
      262144*((meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records).calls+1)≤
      33554432*(groups.length+PaperRecordingStep.rowMass groups+1) := by have hw' := hp.2.1;have hc' := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem split_correct_mean {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1)) (hroom : records.length+64*(hits.length+1)<2^(width-2)) :
    let p := split width bits state.certificate.next state.nextSlot source hits pivot time
    let spec := meaning p c records
    let out := (PaperRecordingStep.machineSplit state source hits pivot time).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.certificate.next,out.nextSlot)) ∧ Rep bits spec.records out ∧ Closed bits out ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤33554432*(hits.length+1)*PaperAffineHash.samples width := by
  have hp := split_correct bits source hits pivot time records state c hm hc hw hsize hs hv hpivot htime hnext hslot
  have hb := split_bounds bits source hits pivot time records state c hm hc hw hsize hs hv hpivot htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (split width bits state.certificate.next state.nextSlot source hits pivot time) old c records hdict hcursor (by have hc' := hb.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1.answer⟩,hp.1.represented,hp.1.closed,?_⟩
  have hbound : (meaning (split width bits state.certificate.next state.nextSlot source hits pivot time) c records).words+
      262144*((meaning (split width bits state.certificate.next state.nextSlot source hits pivot time) c records).calls+1)≤33554432*(hits.length+1) := by
    have hwords := hb.1;have hcalls := hb.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

theorem pop_correct_mean {width : Nat} (bits source v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits)
    (hroom : records.length+64<2^(width-2)) :
    let p := pop width bits state.certificate.next state.nextSlot source v time
    let spec := meaning p c records
    let out := (PaperRecordingStep.machinePop state source v time).value
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(out.certificate.next,out.nextSlot)) ∧ Rep bits spec.records out ∧ Closed bits out ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤33554432*PaperAffineHash.samples width := by
  have hp := pop_correct bits source v time records state c hm hc hw hsize hs hv htime hnext
  have hb := pop_bounds bits source v time records state c hm hc hw hsize hs hv htime hnext
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (pop width bits state.certificate.next state.nextSlot source v time) old c records hdict hcursor (by have hc' := hb.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hp.1.answer⟩,hp.1.represented,hp.1.closed,?_⟩
  have hbound : (meaning (pop width bits state.certificate.next state.nextSlot source v time) c records).words+
      262144*((meaning (pop width bits state.certificate.next state.nextSlot source v time) c records).calls+1)≤33554432 := by
    have hwords := hb.1;have hcalls := hb.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)

end DynamicLexBFS.PaperMachineWordLoop
