module
public import CandidateCollect

@[expose] public section

/-! Node identities are checked for uniqueness and exclusion of the
reserved null handle. The multiplicity index is built from actual IDs. -/
namespace DynamicLexBFS.CandidateIds
open CandidateTree
variable {α : Type}

def scan (bag : TreeBagCompare.Bag Nat) : List Nat → Bool × Nat
  | [] => (true,1)
  | i::is =>
      if i≠0 ∧ bag.count i=1 then
        let tail := scan bag is
        (tail.1,tail.2+4)
      else (false,3)

def check (h : View α) : Bool × Nat :=
  let collected := CandidateCollect.idsFrom h []
  let bag := TreeBagCompare.build collected.1
  let checked := scan bag.1 collected.1
  (checked.1,collected.2+bag.2+checked.2+1)

theorem scan_correct (bag : TreeBagCompare.Bag Nat) (L : List Nat) :
    (scan bag L).1=true ↔ ∀ i ∈ L, i≠0 ∧ bag.count i=1 := by
  induction L with
  | nil => simp [scan]
  | cons i is ih =>
    by_cases he : i≠0 ∧ bag.count i=1
    · simp only [scan,ite_eq_left he,ih,List.mem_cons]
      constructor
      · intro ht j hj
        rcases hj with rfl | hj
        · exact he
        · exact ht j hj
      · intro ht j hj
        exact ht j (Or.inr hj)
    · simp only [scan,ite_eq_right he,Bool.false_eq_true,false_iff]
      intro ht
      exact he (ht i List.mem_cons_self)

theorem scan_charge (bag : TreeBagCompare.Bag Nat) (L : List Nat) :
    (scan bag L).2 ≤ 4*L.length+1 := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    by_cases he : i≠0 ∧ bag.count i=1
    · simp only [scan,ite_eq_left he,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [scan,ite_eq_right he,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem count_characterization (L : List Nat) :
    (∀ i ∈ L, i≠0 ∧ L.count i=1) ↔ L.Nodup ∧ 0 ∉ L := by
  constructor
  · intro h
    constructor
    · apply List.nodup_iff_count.mpr
      intro i
      by_cases hi : i ∈ L
      · rw [(h i hi).2]
        exact Nat.le_refl _
      · rw [List.count_eq_zero.mpr hi]
        exact Nat.zero_le _
    · intro hz
      exact (h 0 hz).1 rfl
  · rintro ⟨hn,hz⟩ i hi
    constructor
    · intro he
      exact hz (he ▸ hi)
    · rw [hn.count,ite_eq_left hi]

theorem check_correct (h : View α) :
    (check h).1=true ↔ (ids h).Nodup ∧ 0 ∉ ids h := by
  have hc : (CandidateCollect.idsFrom h []).1=ids h := by
    rw [CandidateCollect.idsFrom_correct,List.append_nil]
  change (scan (TreeBagCompare.build (CandidateCollect.idsFrom h []).1).1
    (CandidateCollect.idsFrom h []).1).1=true ↔ _
  rw [hc,scan_correct]
  simp only [(TreeBagCompare.build_rep (ids h)).1]
  exact count_characterization (ids h)

theorem check_charge (h : View α) :
    (check h).2 ≤ 9*Size.nodes (forget h)+4 := by
  have hc : (CandidateCollect.idsFrom h []).1=ids h := by
    rw [CandidateCollect.idsFrom_correct,List.append_nil]
  have hb := TreeBagCompare.build_charge (ids h)
  have hs := scan_charge (TreeBagCompare.build (ids h)).1 (ids h)
  change (CandidateCollect.idsFrom h []).2+
    (TreeBagCompare.build (CandidateCollect.idsFrom h []).1).2+
    (scan (TreeBagCompare.build (CandidateCollect.idsFrom h []).1).1
      (CandidateCollect.idsFrom h []).1).2+1 ≤ _
  rw [hc,CandidateCollect.idsFrom_charge,hb,CandidateTree.ids_length] at *
  omega

end DynamicLexBFS.CandidateIds
