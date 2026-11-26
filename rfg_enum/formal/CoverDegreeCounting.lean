module
public import RefinedDAGWeightedCounts
public import ContainedSubsets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem cover_selected_size (vertices : FiniteListing V) (required : V → Prop)
    (cover : CoverPredicate required) :
    selectionSize vertices.elements cover.val = selectionSize vertices.elements required +
      selectionSize (subtypeListing vertices (fun v => ¬ required v)).elements (coverComplement required cover) := by
  classical
  let labels := predicateLabelIso required
  let first := subtypeListing vertices required
  let second := subtypeListing vertices (fun v => ¬ required v)
  have flags : ∀ v, Sum.elim (fun _ : {v // required v} => True)
      (coverComplement required cover) (labels.forward v) ↔ cover.val v := by
    intro v
    change Sum.elim (fun _ : {v // required v} => True) (coverComplement required cover)
      (predicateSplit required v) ↔ cover.val v
    unfold predicateSplit
    by_cases needed : required v
    · rw [dif_pos needed]
      exact ⟨fun _ => cover.property v needed, fun _ => True.intro⟩
    · rw [dif_neg needed]
      rfl
  rw [selection_size_marked_relabel vertices (sumListing first second) labels cover.val _ flags,
    selection_size_marked_sum]
  have full : selectionSize first.elements (fun _ => True) = first.elements.length := by
    unfold selectionSize
    simp
  rw [full, selection_size_listing]

abbrev DegreeCover (vertices : FiniteListing V) (required : V → Prop) (d : Nat) :=
  {cover : CoverPredicate required // selectionSize vertices.elements cover.val = d}

noncomputable def degreeCoverListing (vertices : FiniteListing V) (required : V → Prop) (d : Nat) :
    FiniteListing (DegreeCover vertices required d) := subtypeListing (coverPredicateListing vertices required) _

def restrictDegreeCover (vertices : FiniteListing V) (required : V → Prop) (d : Nat)
    (cover : DegreeCover vertices required d) :
    {chosen : {v // ¬ required v} → Prop //
      selectionSize (subtypeListing vertices (fun v => ¬ required v)).elements chosen =
        d - selectionSize vertices.elements required} := by
  have size := cover_selected_size vertices required cover.val
  rw [cover.property] at size
  exact ⟨coverComplement required cover.val, by omega⟩

def extendDegreeCover (vertices : FiniteListing V) (required : V → Prop) (d : Nat)
    (bounded : selectionSize vertices.elements required ≤ d)
    (chosen : {chosen : {v // ¬ required v} → Prop //
      selectionSize (subtypeListing vertices (fun v => ¬ required v)).elements chosen =
        d - selectionSize vertices.elements required}) : DegreeCover vertices required d := by
  refine ⟨complementCover required chosen.val, ?_⟩
  rw [cover_selected_size, complement_cover_complement, chosen.property]
  omega

theorem degree_cover_count (vertices : FiniteListing V) (required : V → Prop) (d : Nat) :
    finiteCardinality ⟨degreeCoverListing vertices required d⟩ =
      if selectionSize vertices.elements required ≤ d then
        Binomial (vertices.elements.length - selectionSize vertices.elements required)
          (d - selectionSize vertices.elements required) else 0 := by
  classical
  by_cases bounded : selectionSize vertices.elements required ≤ d
  · rw [if_pos bounded]
    let complement := subtypeListing vertices (fun v => ¬ required v)
    rw [cardinality_bijection _ ⟨subsetSizeListing complement (d - selectionSize vertices.elements required)⟩
      (restrictDegreeCover vertices required d) (extendDegreeCover vertices required d bounded)
      (fun cover => Subtype.ext (cover_complement_cover required cover.val))
      (fun chosen => Subtype.ext (complement_cover_complement required chosen.val)), finite_subset_size_count,
      selection_size_listing]
    have split := selection_size_complement vertices.elements required
    have size : selectionSize vertices.elements (fun v => ¬ required v) =
        vertices.elements.length - selectionSize vertices.elements required := by omega
    rw [size]
  · rw [if_neg bounded]
    apply cardinality_empty
    intro cover
    have size := cover_selected_size vertices required cover.val
    rw [cover.property] at size
    omega

theorem degree_cover_indicator_sum (vertices : FiniteListing V) (required : V → Prop) (d : Nat) :
    ((coverPredicateListing vertices required).elements.map (fun cover =>
      if selectionSize vertices.elements cover.val = d then (1 : Int) else 0)).sum =
      if selectionSize vertices.elements required ≤ d then
        (Binomial (vertices.elements.length - selectionSize vertices.elements required)
          (d - selectionSize vertices.elements required) : Int) else 0 := by
  classical
  rw [finite_listing_indicator_count_integer]
  change (finiteCardinality ⟨degreeCoverListing vertices required d⟩ : Int) = _
  rw [degree_cover_count]
  by_cases bounded : selectionSize vertices.elements required ≤ d <;> simp only [bounded, if_true, if_false]
  rfl

end ReducibleFlow.Formal

