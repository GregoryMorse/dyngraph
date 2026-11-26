module
public import PaperVerifierPopulateWord

@[expose] public section

namespace DynamicLexBFS.PaperVerifierPopulateInit
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierPopulateModel PaperVerifierWriteScope

def «initialize» (width bits tag leafOwner restOwner : Nat) (V order : List Nat) : Program width Unit :=
  bind (PaperVerifierMapInit.sweep width bits tag leafOwner none V) (fun _ =>
    PaperVerifierMapInit.sweep width bits tag restOwner none order)

theorem initialize_correct {width : Nat} (bits tag leafOwner restOwner : Nat) (V order : List Nat)
    (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hv : ∀ q,q∈V → q<2^bits) (ho : ∀ q,q∈order → q<2^bits) :
    let view := meaning («initialize» width bits tag leafOwner restOwner V order) c records
    Rep bits tag leafOwner restOwner (fun q => q∈V) (fun q => q∈order) view.records CandidatePopulate.empty ∧
      view.words=64*(V.length+order.length+2) ∧ view.calls=V.length+order.length := by
  let first := meaning (PaperVerifierMapInit.sweep width bits tag leafOwner none V) c records
  let second := meaning (PaperVerifierMapInit.sweep width bits tag restOwner none order) first.cursor first.records
  have h1 := PaperVerifierMapInit.sweep_correct bits tag leafOwner none V records c hw ht hl hv (by intro n hn;cases hn)
  have h2 := PaperVerifierMapInit.sweep_correct bits tag restOwner none order first.records first.cursor hw ht hr ho (by intro n hn;cases hn)
  have hl1 : PaperVerifierMapBasic.Rep bits tag leafOwner (fun q => q∈V) first.records (fun _ => none) := by
    intro q hq
    rw [h1.2 q (hv q hq),ite_eq_left hq]
  have hf := PaperVerifierMapBasic.rep_after_other bits tag leafOwner tag restOwner (fun q => q∈V)
    (PaperVerifierMapInit.sweep width bits tag restOwner none order) first.records first.cursor (fun _ => none) hl1
    (PaperVerifierMapInit.sweep_writes bits tag restOwner none order hw ht hr ho) hl hr hv (Or.inr hne)
  have hr2 : PaperVerifierMapBasic.Rep bits tag restOwner (fun q => q∈order) second.records (fun _ => none) := by
    intro q hq
    rw [h2.2 q (ho q hq),ite_eq_left hq]
  simp only [«initialize»,meaning_bind]
  refine ⟨⟨hf,hr2⟩,?_,?_⟩
  · change first.words+second.words=64*(V.length+order.length+2)
    have ha : first.words=64*(V.length+1) := h1.1.1
    have hb : second.words=64*(order.length+1) := h2.1.1
    omega
  · change first.calls+second.calls=V.length+order.length
    have ha : first.calls=V.length := h1.1.2
    have hb : second.calls=order.length := h2.1.2
    omega

def build (width bits tag leafOwner restOwner : Nat) (V order : List Nat) (h : CandidateTree.View Nat) : Program width Unit :=
  charge 64 (bind («initialize» width bits tag leafOwner restOwner V order) (fun _ =>
    PaperVerifierPopulateWord.populate width bits tag leafOwner restOwner h))

theorem build_correct {width : Nat} (bits tag leafOwner restOwner : Nat) (V order : List Nat) (h : CandidateTree.View Nat)
    (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hv : ∀ q,q∈V → q<2^bits) (ho : ∀ q,q∈order → q<2^bits) (hf : Fits bits h) :
    let view := meaning (build width bits tag leafOwner restOwner V order h) c records
    Rep bits tag leafOwner restOwner (fun q => q∈V) (fun q => q∈order) view.records
      (PaperVerifierCandidate.populate CandidatePopulate.empty h).value ∧
      view.words≤1024*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1) ∧
      view.calls≤4*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1) := by
  let first := meaning («initialize» width bits tag leafOwner restOwner V order) c records
  let last := meaning (PaperVerifierPopulateWord.populate width bits tag leafOwner restOwner h) first.cursor first.records
  have hi := initialize_correct bits tag leafOwner restOwner V order records c hw ht hl hr hne hv ho
  have hp := PaperVerifierPopulateWord.populate_correct bits tag leafOwner restOwner h (fun q => q∈V) (fun q => q∈order)
    first.records first.cursor CandidatePopulate.empty hi.1 hw ht hl hr hne hv ho hf
  simp only [build,meaning_charge,meaning_bind]
  refine ⟨hp.1,?_,?_⟩
  · change first.words+last.words+64≤1024*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1)
    have h1 : first.words=64*(V.length+order.length+2) := hi.2.1
    have h2 : last.words≤512*TreeCompare.weight (CandidateTree.forget h) := hp.2.1
    omega
  · change first.calls+last.calls≤4*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1)
    have h1 : first.calls=V.length+order.length := hi.2.2
    have h2 : last.calls≤2*TreeCompare.weight (CandidateTree.forget h) := hp.2.2
    omega

theorem build_mean {width : Nat} (bits tag leafOwner restOwner : Nat) (V order : List Nat) (h : CandidateTree.View Nat)
    (records : List Entry) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hv : ∀ q,q∈V → q<2^bits) (ho : ∀ q,q∈order → q<2^bits) (hf : Fits bits h)
    (hroom : records.length+4*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1)<2^(width-2)) :
    let p := build width bits tag leafOwner restOwner V order h
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      Rep bits tag leafOwner restOwner (fun q => q∈V) (fun q => q∈order) spec.records
        (PaperVerifierCandidate.populate CandidatePopulate.empty h).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4194304*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1)*PaperAffineHash.samples width := by
  have hp := build_correct bits tag leafOwner restOwner V order h records c hw ht hl hr hne hv ho hf
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (build width bits tag leafOwner restOwner V order h) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,hp.1⟩,?_⟩
  have hb : (meaning (build width bits tag leafOwner restOwner V order h) c records).words+
      262144*((meaning (build width bits tag leafOwner restOwner V order h) c records).calls+1)≤
      4194304*(TreeCompare.weight (CandidateTree.forget h)+V.length+order.length+1) := by
    have hwords := hp.2.1;have hcalls := hp.2.2;omega
  exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierPopulateInit
