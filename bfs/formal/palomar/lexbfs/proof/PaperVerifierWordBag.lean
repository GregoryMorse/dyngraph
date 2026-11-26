module
public import PaperVerifierWordReset
public import PaperVerifierWordBuild
public import PaperVerifierWordConsume

@[expose] public section

/-! Full multiset check, beginning with actual key resets on an arbitrary
represented dictionary. Repeated values and stale scratch entries are allowed. -/
namespace DynamicLexBFS.PaperVerifierWordBag
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable

def check (width bits tag owner : Nat) (C D : List Nat) : Program width Bool :=
  charge 64 (bind (PaperVerifierWordReset.both width bits tag owner C D) (fun _ =>
    bind (PaperVerifierWordBuild.build width bits tag owner C) (fun mass =>
      PaperVerifierWordConsume.consume width bits tag owner mass D)))

theorem check_meaning {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) (hlen : C.length<2^bits) :
    let view := meaning (check width bits tag owner C D) c records
    view.answer=(PaperVerifierCompare.bagCheck C D).value ∧
      view.words≤512*(C.length+D.length+1) ∧ view.calls≤4*(C.length+D.length+1) := by
  let domain := fun q => q∈C ∨ q∈D
  have hword : ∀ q,domain q → q<2^bits := fun q hq => hq.elim (hc q) (hd q)
  let first := meaning (PaperVerifierWordReset.both width bits tag owner C D) c records
  let second := meaning (PaperVerifierWordBuild.build width bits tag owner C) first.cursor first.records
  let bag := (PaperVerifierCompare.build C).value
  let last := meaning (PaperVerifierWordConsume.consume width bits tag owner bag.mass D) second.cursor second.records
  have hr := PaperVerifierWordReset.both_correct bits tag owner C D records c hw ht ho hc hd
  have hb := PaperVerifierWordBuild.build_correct bits tag owner domain C first.records first.cursor hw ht ho hword
    (fun q hq => Or.inl hq) hr.1 hlen
  have hbounds := PaperVerifierWordBuild.source_bounds C
  have hcount : ∀ q,domain q → bag.count q<2^bits := by
    intro q hq
    have h := hbounds.2 q
    change (PaperVerifierCompare.build C).value.count q<2^bits
    omega
  have hm : bag.mass<2^bits := by change (PaperVerifierCompare.build C).value.mass<2^bits;omega
  have hs := PaperVerifierWordConsume.consume_correct bits tag owner domain D bag second.records second.cursor hw ht ho hword
    (fun q hq => Or.inr hq) hb.2.1 hcount hm
  have hanswer := hb.1
  dsimp only [first] at hanswer
  simp only [check,meaning_charge,meaning_bind,hanswer]
  refine ⟨?_,?_,?_⟩
  · rw [PaperVerifierWordSource.bag_value]
    exact hs.1
  · change first.words+(second.words+last.words)+64≤512*(C.length+D.length+1)
    have hrw : first.words=64*(C.length+D.length+3) := hr.2.1
    have hbw : second.words=192*C.length+64 := hb.2.2.1
    have hsw : last.words≤192*D.length+64 := hs.2.1
    omega
  · change first.calls+(second.calls+last.calls)≤4*(C.length+D.length+1)
    have hrc : first.calls=C.length+D.length := hr.2.2
    have hbc : second.calls=2*C.length := hb.2.2.2
    have hsc : last.calls≤2*D.length := hs.2.2
    omega

theorem check_correct {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) (hlen : C.length<2^bits) :
    (meaning (check width bits tag owner C D) c records).answer=true ↔ D.Perm C := by
  rw [(check_meaning bits tag owner C D records c hw ht ho hc hd hlen).1,(PaperVerifierCompare.bag_refines C D).1]
  exact TreeBagCompare.checkBag_correct C D

theorem check_mean {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) (hlen : C.length<2^bits)
    (hroom : records.length+4*(C.length+D.length+1)<2^(width-2)) :
    let p := check width bits tag owner C D
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      ((run seed p (old seed)).value.1=true ↔ D.Perm C)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        2097152*(C.length+D.length+1)*PaperAffineHash.samples width := by
  have hp := check_meaning bits tag owner C D records c hw ht ho hc hd hlen
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (check width bits tag owner C D) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,?_⟩,?_⟩
  · rw [(ht'.1 seed).2.1]
    exact check_correct bits tag owner C D records c hw ht ho hc hd hlen
  · have hb : (meaning (check width bits tag owner C D) c records).words+
        262144*((meaning (check width bits tag owner C D) c records).calls+1)≤2097152*(C.length+D.length+1) := by
      have hwords := hp.2.1;have hcalls := hp.2.2;omega
    exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierWordBag
