module
public import PaperVerifierWordTable
public import PaperVerifierWriteScope
public import PaperVerifierIdentitySource

@[expose] public section

namespace DynamicLexBFS.PaperVerifierIdentityScan
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable PaperVerifierWriteScope

def scan (width bits tag owner : Nat) : List Nat → Program width Bool
  | [] => .halt true 64
  | v::vs => bind (read width bits tag owner v) (fun count =>
      if v≠0 ∧ count.getD 0=1 then charge 64 (scan width bits tag owner vs) else .halt false 64)

theorem scan_correct {width : Nat} (bits tag owner : Nat) (domain : Nat → Prop) (L : List Nat)
    (bag : TreeBagCompare.Bag Nat) (records : List Entry) (c : Cursor)
    (hm : Counts bits tag owner domain records bag.count) (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hl : ∀ q,q∈L → domain q) :
    let view := meaning (scan width bits tag owner L) c records
    view.answer=(PaperVerifierCandidate.scan bag L).value ∧ view.records=records ∧
      view.words≤128*L.length+64 ∧ view.calls≤L.length := by
  induction L generalizing c with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons v vs ih =>
    have hvd := hl v List.mem_cons_self
    have hr := read_meaning (width:=width) bits tag owner v records c hw ht ho (hd v hvd)
    rw [hm v hvd] at hr
    let cursor := PaperLinearPolicy.choose c records.length
    have hs := ih (c:=cursor) (fun q hq => hl q (List.mem_cons_of_mem v hq))
    by_cases he : v≠0 ∧ bag.count v=1
    · simp only [scan,meaning_bind,hr,Option.getD_some,ite_eq_left he,meaning_charge]
      refine ⟨?_,hs.2.1,?_,?_⟩
      · rw [PaperVerifierIdentitySource.scan_positive bag v vs he]
        exact hs.1
      · change 64+((meaning (scan width bits tag owner vs) cursor records).words+64)≤128*(vs.length+1)+64
        have h := hs.2.2.1;omega
      · change 1+(meaning (scan width bits tag owner vs) cursor records).calls≤vs.length+1
        have h := hs.2.2.2;omega
    · simp only [scan,meaning_bind,hr,Option.getD_some,ite_eq_right he,meaning]
      refine ⟨?_,True.intro,?_,?_⟩
      · rw [PaperVerifierIdentitySource.scan_negative bag v vs he]
      · change 64+64≤128*(vs.length+1)+64;omega
      · change 1+0≤vs.length+1;omega

theorem scan_writes {width : Nat} (bits tag owner : Nat) (L : List Nat) (region : Nat → Prop) :
    Writes region (scan width bits tag owner L) := by
  induction L with
  | nil => exact True.intro
  | cons v vs ih =>
    apply bind_writes _ _ _ (read_writes _ _ _ _ _)
    intro count
    by_cases he : v≠0 ∧ count.getD 0=1
    · simpa only [ite_eq_left he] using charge_writes region 64 _ ih
    · simp only [ite_eq_right he,Writes]

end DynamicLexBFS.PaperVerifierIdentityScan
