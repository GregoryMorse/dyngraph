module
public import Std

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.PaperHashPermutation

theorem mapped_nodup (names : List Nat) (slot : Nat → Nat) (hn : names.Nodup)
    (hi : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right) :
    (names.map slot).Nodup := by
  induction names with
  | nil => exact List.nodup_nil
  | cons name rest ih =>
    have hp:=List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hp.2 ?_⟩
    · intro hm
      obtain ⟨other,ho,he⟩:=List.mem_map.mp hm
      have heq:=hi other (List.mem_cons_of_mem _ ho) name List.mem_cons_self he
      exact hp.1 (heq ▸ ho)
    · intro left hl right hr he
      exact hi left (List.mem_cons_of_mem _ hl) right (List.mem_cons_of_mem _ hr) he

theorem finite_full (names : List Nat) (slot : Nat → Nat) (hn : names.Nodup)
    (hb : ∀ key ∈ names,slot key<names.length)
    (hi : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right)
    (index : Nat) (hx : index<names.length) :
    ∃ key ∈ names,slot key=index := by
  have hu:=mapped_nodup names slot hn hi
  by_cases hm : index ∈ names.map slot
  · exact List.mem_map.mp hm
  · have hs : names.map slot ⊆ (List.range names.length).erase index := by
      intro value hv
      obtain ⟨key,hk,he⟩:=List.mem_map.mp hv
      have hn : value≠index := by
        intro heq;apply hm;exact List.mem_map.mpr ⟨key,hk,he.trans heq⟩
      exact (List.mem_erase_of_ne hn).mpr (List.mem_range.mpr (he ▸ hb key hk))
    have hl:=hu.length_le_of_subset hs
    have hmrange : index ∈ List.range names.length := List.mem_range.mpr hx
    rw [List.length_map,List.length_erase,ite_eq_left hmrange,List.length_range] at hl
    omega

end DynamicLexBFS.PaperHashPermutation
