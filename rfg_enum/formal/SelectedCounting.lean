module
public import LoopFactors
public import Init.Data.List.Erase

@[expose] public section

/-! Exact sizes of selected vertex sets, including the source/sink
exceptions in the free-loop identity. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem uniqueList_eq_of_nodup {xs : List V} (nodup : xs.Nodup) : uniqueList xs = xs := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
      rw [uniqueList_cons, ih tail, if_neg fresh]

theorem subtypeVertices_values (P : V → Prop) (xs : List V) [DecidablePred P] :
    (subtypeVertices P xs).map Subtype.val = xs.filter (fun v => decide (P v)) := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      unfold subtypeVertices at *
      by_cases pa : P a <;> simp [pa, ih]

theorem subtypeVertices_nodup (P : V → Prop) {xs : List V} (nodup : xs.Nodup) :
    (subtypeVertices P xs).Nodup := by
  classical
  have filtered : (xs.filter (fun v => decide (P v))).Nodup :=
    nodup.sublist List.filter_sublist
  rw [← subtypeVertices_values P xs] at filtered
  exact List.Pairwise.of_map Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) filtered

theorem subtypeListing_length (vertices : FiniteListing V) (P : V → Prop) [DecidablePred P] :
    (subtypeListing vertices P).elements.length =
      (vertices.elements.filter (fun v => decide (P v))).length := by
  classical
  change (uniqueList (subtypeVertices P vertices.elements)).length = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P vertices.nodup)]
  have values := congrArg List.length (subtypeVertices_values P vertices.elements)
  simpa only [List.length_map] using values

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨v, _, eq⟩ := List.mem_map.mp member
        have values := congrArg Fin.val eq
        simp at values
      · apply nodup_map_on ih
        intro a _ b _ eq
        apply Fin.ext
        have values := congrArg Fin.val eq
        simp only [Fin.val_succ] at values
        omega

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

theorem allowed_none_length (vertices : FiniteListing V) :
    (allowedLoopListing vertices (fun _ => False)).elements.length = vertices.elements.length := by
  rw [allowedLoopListing, subtypeListing_length]
  simp

theorem allowed_one_length (vertices : FiniteListing V) (root : V) :
    (allowedLoopListing vertices (fun v => v = root)).elements.length = vertices.elements.length - 1 := by
  classical
  rw [allowedLoopListing, subtypeListing_length]
  have predicateEq : (fun v : V => decide (¬ v = root)) = (fun v => v != root) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp
  rw [predicateEq, ← vertices.nodup.erase_eq_filter root]
  exact List.length_erase_of_mem (vertices.complete root)

theorem allowed_two_length (vertices : FiniteListing V) (root sink : V) (different : root ≠ sink) :
    (allowedLoopListing vertices (fun v => v = root ∨ v = sink)).elements.length =
      vertices.elements.length - 2 := by
  classical
  rw [allowedLoopListing, subtypeListing_length]
  have erasedNodup : (vertices.elements.erase root).Nodup :=
    vertices.nodup.sublist List.erase_sublist
  have filterEq : vertices.elements.filter (fun v => decide (¬ (v = root ∨ v = sink))) =
      (vertices.elements.erase root).erase sink := by
    rw [erasedNodup.erase_eq_filter sink, vertices.nodup.erase_eq_filter root, List.filter_filter]
    congr 1
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [not_or, and_comm]
  have sinkMember : sink ∈ vertices.elements.erase root := by
    rw [vertices.nodup.erase_eq_filter root]
    exact List.mem_filter.mpr ⟨vertices.complete sink, by simp [Ne.symm different]⟩
  rw [filterEq, List.length_erase_of_mem sinkMember,
    List.length_erase_of_mem (vertices.complete root)]
  omega

theorem cardinality_empty (finite : Nonempty (FiniteListing V)) (empty : ∀ _v : V, False) :
    finiteCardinality finite = 0 := by
  unfold finiteCardinality
  cases eq : (Classical.choice finite).elements with
  | nil => rfl
  | cons a xs => exact False.elim (empty a)

end ReducibleFlow.Formal

