module
public import EquivariantFixedHeaderExpressionRelabeling
public import CycleAtlasInvariantSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem permutation_orbit_listing_length_atlas (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length = cycles.elements.length := by
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let labels := cycleAtlasOrbitIndexLabels atlas
  have counted := cardinality_bijection ⟨orbits⟩ ⟨cycles⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ orbits, cardinality_from_listing _ cycles] at counted
  exact counted

theorem invariant_predicate_orbit_size_atlas (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) :
    InvariantPredicateOrbitSize vertices permutation selected =
      selectionSize cycles.elements ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected) := by
  apply selection_size_marked_relabel (quotientListing vertices (permutationOrbitSetoid permutation)) cycles
    (cycleAtlasOrbitIndexLabels atlas)
  intro orbit
  induction orbit using Quotient.inductionOn with
  | h vertex => exact cycle_atlas_selected_vertex_iff permutation sizes positive atlas selected vertex

theorem equivariant_unmarked_return_choices_atlas (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) :
    EquivariantUnmarkedReturnChoices vertices permutation selected =
      2 ^ (cycles.elements.length -
        selectionSize cycles.elements ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected)) := by
  unfold EquivariantUnmarkedReturnChoices
  rw [permutation_orbit_listing_length_atlas vertices cycles permutation sizes positive atlas,
    invariant_predicate_orbit_size_atlas vertices cycles permutation sizes positive atlas selected]

theorem equivariant_unmarked_return_choices_cycle_selection (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : I → Prop) :
    EquivariantUnmarkedReturnChoices vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) =
        2 ^ (cycles.elements.length - selectionSize cycles.elements selected) := by
  rw [equivariant_unmarked_return_choices_atlas vertices cycles permutation sizes positive atlas,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse selected]

end ReducibleFlow.Formal

