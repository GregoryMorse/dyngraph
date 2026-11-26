module
public import SignedSubsetSieves
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

open Classical

noncomputable def signedMarkedProduct (labels : List A) (ordinary marked : A → Int) (selected : A → Prop) : Int :=
  (labels.map (fun a => if selected a then marked a else ordinary a)).prod

noncomputable def signedBinaryProductSum (labels : List A) (ordinary marked : A → Int) : Int :=
  ((predicateCandidates labels).map (signedMarkedProduct labels ordinary marked)).sum

theorem signed_marked_product_insert (labels : List A) (c : A) (fresh : c ∉ labels)
    (ordinary marked : A → Int) (selected : A → Prop) :
    signedMarkedProduct (c :: labels) ordinary marked (fun a => a = c ∨ selected a) =
      marked c * signedMarkedProduct labels ordinary marked selected := by
  unfold signedMarkedProduct
  rw [List.map_cons, List.prod_cons, if_pos (Or.inl rfl)]
  apply congrArg (fun value : Int => marked c * value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro a member
  have different : a ≠ c := fun same => fresh (same ▸ member)
  have mask : (a = c ∨ selected a) ↔ selected a := ⟨fun hit => hit.elim (fun same => False.elim (different same)) id, Or.inr⟩
  by_cases hit : selected a
  · rw [if_pos (mask.mpr hit), if_pos hit]
  · rw [if_neg (fun markedHit => hit (mask.mp markedHit)), if_neg hit]

theorem signed_marked_product_erase (labels : List A) (c : A) (fresh : c ∉ labels)
    (ordinary marked : A → Int) (selected : A → Prop) :
    signedMarkedProduct (c :: labels) ordinary marked (fun a => a ≠ c ∧ selected a) =
      ordinary c * signedMarkedProduct labels ordinary marked selected := by
  unfold signedMarkedProduct
  rw [List.map_cons, List.prod_cons, if_neg (fun hit => hit.1 rfl)]
  apply congrArg (fun value : Int => ordinary c * value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro a member
  have different : a ≠ c := fun same => fresh (same ▸ member)
  have mask : (a ≠ c ∧ selected a) ↔ selected a := ⟨And.right, fun hit => ⟨different, hit⟩⟩
  by_cases hit : selected a
  · rw [if_pos (mask.mpr hit), if_pos hit]
  · rw [if_neg (fun markedHit => hit (mask.mp markedHit)), if_neg hit]

theorem signed_binary_product_expansion (labels : List A) (nodup : labels.Nodup) (ordinary marked : A → Int) :
    signedBinaryProductSum labels ordinary marked = (labels.map (fun a => ordinary a + marked a)).prod := by
  induction labels with
  | nil => rfl
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    unfold signedBinaryProductSum
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    have inserted : (fun selected : A → Prop =>
        signedMarkedProduct (c :: labels) ordinary marked (fun a => a = c ∨ selected a)) =
        (fun selected => marked c * signedMarkedProduct labels ordinary marked selected) :=
      funext (signed_marked_product_insert labels c fresh ordinary marked)
    have erased : (fun selected : A → Prop =>
        signedMarkedProduct (c :: labels) ordinary marked (fun a => a ≠ c ∧ selected a)) =
        (fun selected => ordinary c * signedMarkedProduct labels ordinary marked selected) :=
      funext (signed_marked_product_erase labels c fresh ordinary marked)
    change ((predicateCandidates labels).map (fun selected =>
      signedMarkedProduct (c :: labels) ordinary marked (fun a => a = c ∨ selected a))).sum +
      ((predicateCandidates labels).map (fun selected =>
        signedMarkedProduct (c :: labels) ordinary marked (fun a => a ≠ c ∧ selected a))).sum = _
    rw [inserted, erased, sum_map_mul_left_integer, sum_map_mul_left_integer]
    have previous := ih tail
    unfold signedBinaryProductSum at previous
    rw [previous, List.map_cons, List.prod_cons, ← Int.add_mul, Int.add_comm (marked c) (ordinary c)]

theorem signed_indicator_product (labels : List A) (valid : A → Prop) :
    (labels.map (fun a => if valid a then (1 : Int) else 0)).prod = if AllHit labels valid then 1 else 0 := by
  induction labels with
  | nil =>
    have empty : AllHit [] valid := fun _ member => False.elim (List.not_mem_nil member)
    rw [List.map_nil, List.prod_nil, if_pos empty]
  | cons c labels ih =>
    rw [List.map_cons, List.prod_cons, ih, propext (all_hit_cons c labels valid)]
    by_cases first : valid c <;> by_cases tail : AllHit labels valid <;> simp [first, tail]

theorem signed_marked_product_zero_at (labels : List A) (ordinary marked : A → Int) (selected : A → Prop)
    (c : A) (member : c ∈ labels) (chosen : selected c) (zero : marked c = 0) :
    signedMarkedProduct labels ordinary marked selected = 0 := by
  induction labels with
  | nil => cases member
  | cons a labels ih =>
    unfold signedMarkedProduct at ih ⊢
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp member with same | tail
    · subst a
      rw [if_pos chosen, zero, Int.zero_mul]
    · rw [ih tail, Int.mul_zero]

end ReducibleFlow.Formal

