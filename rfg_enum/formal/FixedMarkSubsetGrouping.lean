module
public import MarkedSourceLayerNumericWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def extendOutsideMarkPredicate (r : V) (selected : RootComplement r → Prop) (v : V) : Prop :=
  ∃ outside : v ≠ r, selected ⟨v, outside⟩

theorem extend_outside_mark_excludes (r : V) (selected : RootComplement r → Prop) :
    ¬ extendOutsideMarkPredicate r selected r := by
  rintro ⟨outside, _⟩
  exact outside rfl

def outsideMarkPredicateLabels (r : V) : LabelIso {selected : V → Prop // ¬ selected r} (RootComplement r → Prop) where
  forward := fun selected v => selected.val v.val
  backward := fun selected => ⟨extendOutsideMarkPredicate r selected, extend_outside_mark_excludes r selected⟩
  left_inverse := by
    intro selected
    apply Subtype.ext
    funext v
    apply propext
    constructor
    · rintro ⟨_, hit⟩
      exact hit
    · intro hit
      exact ⟨fun same => selected.property (same ▸ hit), hit⟩
  right_inverse := by
    intro selected
    funext v
    apply propext
    constructor
    · rintro ⟨outside, hit⟩
      exact hit
    · intro hit
      exact ⟨v.property, hit⟩

theorem outside_mark_selection_size (vertices : FiniteListing V) (r : V)
    (selected : {selected : V → Prop // ¬ selected r}) :
    selectionSize (subtypeListing vertices (fun v => v ≠ r)).elements
      ((outsideMarkPredicateLabels r).forward selected) = selectionSize vertices.elements selected.val :=
  contained_selection_size vertices (fun v hit same => selected.property (same ▸ hit))

theorem fixed_mark_subset_integer_size_sum (vertices : FiniteListing V) (r : V) (weight : Nat → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      if ¬ selected r then weight (selectionSize vertices.elements selected) else 0)).sum =
      IntPrefixSum vertices.elements.length (fun k => (Binomial (vertices.elements.length - 1) k : Int) * weight k) := by
  let predicates := predicateListing vertices.elements vertices.complete
  let complement := subtypeListing vertices (fun v => v ≠ r)
  have restricted := weighted_subtype_sum_integer predicates (fun selected => ¬ selected r)
    (fun selected => weight (selectionSize vertices.elements selected))
  refine restricted.symm.trans ?_
  have relabeled := weighted_sum_relabel_integer (subtypeListing predicates (fun selected => ¬ selected r))
    (predicateListing complement.elements complement.complete) (outsideMarkPredicateLabels r)
    (fun selected => weight (selectionSize vertices.elements selected.val))
    (fun selected => weight (selectionSize complement.elements selected))
    (fun selected => congrArg weight (outside_mark_selection_size vertices r selected).symm)
  refine relabeled.trans ?_
  have listed : (predicateListing complement.elements complement.complete).elements = predicateCandidates complement.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup complement.nodup)
  rw [listed, subset_integer_size_sum]
  have complementSize : complement.elements.length = vertices.elements.length - 1 := split_root_complement_size vertices r
  have size := bijection_listing_length vertices (optionListing complement) (sinkOptionLabels r).forward
    (sinkOptionLabels r).backward (sinkOptionLabels r).left_inverse (sinkOptionLabels r).right_inverse
  rw [option_listing_size] at size
  rw [← size, complementSize]

end ReducibleFlow.Formal

