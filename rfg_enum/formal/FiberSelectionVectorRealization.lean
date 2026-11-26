module
public import NumericCycleSelectionVectors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {C : Type w}

theorem selection_size_listing_prefix (vertices : FiniteListing V) (limit : Nat)
    (bounded : limit ≤ vertices.elements.length) :
    selectionSize vertices.elements
      (fun vertex => ((listingLabelIso vertices).forward vertex).val < limit) = limit := by
  have transported := selection_size_marked_relabel vertices (finListing vertices.elements.length)
    (listingLabelIso vertices)
    (fun vertex => ((listingLabelIso vertices).forward vertex).val < limit)
    (fun digit => digit.val < limit) (fun _ => Iff.rfl)
  exact transported.trans (selection_size_fin_prefix vertices.elements.length limit bounded)

noncomputable def fiberSelectionPrefix (vertices : FiniteListing V) (tag : V → C)
    (counts : FiberSelectionVector vertices tag) : V → Prop :=
  joinFiberPredicate tag (fun classIndex vertex =>
    ((listingLabelIso (tagFiberListing vertices tag classIndex)).forward vertex).val < (counts classIndex).val)

theorem fiber_selection_prefix_vector (vertices : FiniteListing V) (tag : V → C)
    (counts : FiberSelectionVector vertices tag) :
    fiberSelectionVector vertices tag (fiberSelectionPrefix vertices tag counts) = counts := by
  funext classIndex
  apply Fin.ext
  change selectionSize (tagFiberListing vertices tag classIndex).elements
    (splitFiberPredicate tag (fiberSelectionPrefix vertices tag counts) classIndex) = (counts classIndex).val
  unfold fiberSelectionPrefix
  rw [split_join_fiber_predicate]
  exact selection_size_listing_prefix (tagFiberListing vertices tag classIndex) (counts classIndex).val
    (Nat.le_of_lt_succ (counts classIndex).isLt)

theorem fiber_selection_vector_surjective (vertices : FiniteListing V) (tag : V → C)
    (counts : FiberSelectionVector vertices tag) :
    ∃ selected, fiberSelectionVector vertices tag selected = counts :=
  ⟨fiberSelectionPrefix vertices tag counts, fiber_selection_prefix_vector vertices tag counts⟩

theorem anchored_cycle_histogram_surjective (cycles : FiniteListing V) (anchor : V) (tag : V → C)
    (counts : FiberSelectionVector (remainingCycleListing cycles anchor) (fun index => tag index.val)) :
    ∃ selected, AnchoredCycleHistogram cycles anchor tag selected = counts := by
  let predicate := fiberSelectionPrefix (remainingCycleListing cycles anchor) (fun index => tag index.val) counts
  refine ⟨rootAnchorExtension anchor predicate, ?_⟩
  unfold AnchoredCycleHistogram
  rw [root_anchor_restriction_extension]
  exact fiber_selection_prefix_vector (remainingCycleListing cycles anchor) (fun index => tag index.val) counts

end ReducibleFlow.Formal

