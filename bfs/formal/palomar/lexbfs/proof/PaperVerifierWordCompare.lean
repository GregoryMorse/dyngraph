module
public import PaperVerifierWordBag

@[expose] public section

/-! The actual simultaneous tree comparison, including ordered annotations
and multiset cell members. Malformed bounded-word candidates are permitted.
Each cell check reinitializes its own queried count keys from actual stores. -/
namespace DynamicLexBFS.PaperVerifierWordCompare
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

def KindFits (bits : Nat) : Kind Nat → Prop
  | .root => True
  | .hit v | .pop v => v<2^bits

def Fits (bits : Nat) : Tree Nat → Prop
  | .cell C => ∀ v,v∈C → v<2^bits
  | .done v time => v<2^bits ∧ time<2^bits
  | .branch kind time cache left right =>
      KindFits bits kind ∧ time<2^bits ∧ (∀ v,v∈cache → v<2^bits) ∧ Fits bits left ∧ Fits bits right

theorem ordered_requests (C D : List Nat) : (PaperVerifierCompare.ordered C D).requests=0 := by
  induction C generalizing D with
  | nil => cases D <;> rfl
  | cons v vs ih =>
    cases D with
    | nil => rfl
    | cons w ws => simpa only [PaperVerifierCompare.ordered] using ih ws

def compare (width bits tag owner : Nat) : Tree Nat → Tree Nat → Program width Bool
  | .cell C,.cell D => charge 64 (PaperVerifierWordBag.check width bits tag owner D C)
  | .done v t,.done w s => .halt (decide (v=w) && decide (t=s)) 64
  | .branch k t cache l r,.branch j s other a b =>
      let ordered := PaperVerifierCompare.ordered cache other
      bind (compare width bits tag owner l a) (fun left =>
        bind (compare width bits tag owner r b) (fun right =>
          .halt (TreeCompare.kindEq k j && decide (t=s) && ordered.value && left && right) (ordered.words+64)))
  | _,_ => .halt false 64

theorem compare_meaning {width : Nat} (bits tag owner : Nat) (h other : Tree Nat) (records : List PaperHashBuckets.Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hh : Fits bits h) (hy : Fits bits other) (hsize : TreeCompare.weight h+TreeCompare.weight other<2^bits) :
    let view := meaning (compare width bits tag owner h other) c records
    view.answer=(PaperVerifierCompare.compare h other).value ∧
      view.words≤2048*(TreeCompare.weight h+TreeCompare.weight other) ∧
      view.calls≤8*(TreeCompare.weight h+TreeCompare.weight other) := by
  induction h generalizing other c records with
  | cell C =>
    cases other with
    | cell D =>
      have hlen : D.length<2^bits := by simp only [TreeCompare.weight] at hsize;omega
      have hb := PaperVerifierWordBag.check_meaning bits tag owner D C records c hw ht ho hy hh hlen
      simp only [compare,meaning_charge]
      refine ⟨?_,?_,?_⟩
      · rw [PaperVerifierWordSource.compare_cells]
        exact hb.1
      · have hp := hb.2.1
        change (meaning (PaperVerifierWordBag.check width bits tag owner D C) c records).words+64≤2048*((C.length+1)+(D.length+1))
        omega
      · have hp := hb.2.2
        change (meaning (PaperVerifierWordBag.check width bits tag owner D C) c records).calls≤8*((C.length+1)+(D.length+1))
        omega
    | done v time =>
      exact ⟨rfl,by change 64≤2048*((C.length+1)+1);omega,Nat.zero_le _⟩
    | branch k t cache l r =>
      exact ⟨rfl,by change 64≤2048*((C.length+1)+(cache.length+1+TreeCompare.weight l+TreeCompare.weight r));omega,Nat.zero_le _⟩
  | done v time =>
    cases other <;> refine ⟨rfl,?_,Nat.zero_le _⟩ <;>
      simp only [compare,meaning,TreeCompare.weight] <;> omega
  | branch k t cache l r ihl ihr =>
    cases other with
    | cell C =>
      exact ⟨rfl,by change 64≤2048*((cache.length+1+TreeCompare.weight l+TreeCompare.weight r)+(C.length+1));omega,Nat.zero_le _⟩
    | done v time =>
      exact ⟨rfl,by change 64≤2048*((cache.length+1+TreeCompare.weight l+TreeCompare.weight r)+1);omega,Nat.zero_le _⟩
    | branch j s other a b =>
      have hleftSize : TreeCompare.weight l+TreeCompare.weight a<2^bits := by simp only [TreeCompare.weight] at hsize;omega
      have hrightSize : TreeCompare.weight r+TreeCompare.weight b<2^bits := by simp only [TreeCompare.weight] at hsize;omega
      let first := meaning (compare width bits tag owner l a) c records
      let second := meaning (compare width bits tag owner r b) first.cursor first.records
      have hl := ihl (other:=a) (records:=records) (c:=c) hh.2.2.2.1 hy.2.2.2.1 hleftSize
      have hr := ihr (other:=b) (records:=first.records) (c:=first.cursor) hh.2.2.2.2 hy.2.2.2.2 hrightSize
      have hordered : (PaperVerifierCompare.ordered cache other).words≤128*(cache.length+other.length+1) := by
        have hb := (PaperVerifierCompare.ordered_refines cache other).2
        unfold PaperVerifierMeter.units at hb
        omega
      simp only [compare,meaning_bind,meaning]
      refine ⟨?_,?_,?_⟩
      · rw [PaperVerifierWordSource.compare_branches,hl.1,hr.1] <;> rfl
      · change first.words+(second.words+((PaperVerifierCompare.ordered cache other).words+64))≤
          2048*((cache.length+1+TreeCompare.weight l+TreeCompare.weight r)+(other.length+1+TreeCompare.weight a+TreeCompare.weight b))
        have hfw : first.words≤2048*(TreeCompare.weight l+TreeCompare.weight a) := hl.2.1
        have hsw : second.words≤2048*(TreeCompare.weight r+TreeCompare.weight b) := hr.2.1
        omega
      · change first.calls+(second.calls+0)≤
          8*((cache.length+1+TreeCompare.weight l+TreeCompare.weight r)+(other.length+1+TreeCompare.weight a+TreeCompare.weight b))
        have hfc : first.calls≤8*(TreeCompare.weight l+TreeCompare.weight a) := hl.2.2
        have hsc : second.calls≤8*(TreeCompare.weight r+TreeCompare.weight b) := hr.2.2
        omega

theorem compare_correct {width : Nat} (bits tag owner : Nat) (h other : Tree Nat) (records : List PaperHashBuckets.Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hh : Fits bits h) (hy : Fits bits other) (hsize : TreeCompare.weight h+TreeCompare.weight other<2^bits) :
    (meaning (compare width bits tag owner h other) c records).answer=true ↔ Equiv h other := by
  rw [(compare_meaning bits tag owner h other records c hw ht ho hh hy hsize).1]
  exact PaperVerifierCompare.compare_correct h other

theorem compare_mean {width : Nat} (bits tag owner : Nat) (h other : Tree Nat) (records : List PaperHashBuckets.Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hm : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hh : Fits bits h) (hy : Fits bits other) (hsize : TreeCompare.weight h+TreeCompare.weight other<2^bits)
    (hroom : records.length+8*(TreeCompare.weight h+TreeCompare.weight other)<2^(width-2)) :
    let p := compare width bits tag owner h other
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      ((run seed p (old seed)).value.1=true ↔ Equiv h other)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        4194304*(TreeCompare.weight h+TreeCompare.weight other)*PaperAffineHash.samples width := by
  have hp := compare_meaning bits tag owner h other records c hw ht ho hh hy hsize
  have ht' := PaperRequestMean.correct_mean (by omega : 2≤width) (compare width bits tag owner h other) old c records hm hcursor (by have h := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht'.1 seed).1,?_⟩,?_⟩
  · rw [(ht'.1 seed).2.1]
    exact compare_correct bits tag owner h other records c hw ht ho hh hy hsize
  · have hpositive := TreeCompare.weight_positive h
    have hb : (meaning (compare width bits tag owner h other) c records).words+
        262144*((meaning (compare width bits tag owner h other) c records).calls+1)≤
        4194304*(TreeCompare.weight h+TreeCompare.weight other) := by
      have hwords := hp.2.1;have hcalls := hp.2.2;omega
    exact Nat.le_trans ht'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperVerifierWordCompare
