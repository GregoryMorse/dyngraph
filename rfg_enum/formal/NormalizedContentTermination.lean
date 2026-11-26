module
public import ReturnProfileHeaderRemoval

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem normalized_original_return_vertex_count {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    (orbitCycleVertexListing length sizes).elements.length = (length + 1) * (returnCycleVertexListing sizes).elements.length := by
  have first : (orbitCycleVertexListing length sizes).elements.length =
      ((finListing (slots + 1)).elements.map (fun i => (length + 1) * (sizes i + 1))).sum :=
    cyclic_atlas_vertex_listing_length (finListing (slots + 1)) (orbitCycleSizes length sizes)
  have second : (returnCycleVertexListing sizes).elements.length =
      ((finListing (slots + 1)).elements.map (fun i => sizes i + 1)).sum :=
    cyclic_atlas_vertex_listing_length (finListing (slots + 1)) (fun i => sizes i + 1)
  exact first.trans ((sum_map_mul_left (finListing (slots + 1)).elements (fun i => sizes i + 1) (length + 1)).trans
    (congrArg (fun n => (length + 1) * n) second.symm))

theorem normalized_cycle_atlas_original_size {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    vertices.elements.length = (length + 1) * (returnCycleVertexListing sizes).elements.length :=
  (bijection_listing_length vertices (orbitCycleVertexListing length sizes) atlas.labels.forward atlas.labels.backward
    atlas.labels.left_inverse atlas.labels.right_inverse).trans (normalized_original_return_vertex_count length sizes)

/-- The next fixed-header state has the return weight minus one,
not the original (period-expanded) weight minus one whole orbit. -/
theorem normalized_fixed_header_state_decreases {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (header : ReturnCycleVertex sizes) :
    (subtypeListing (returnCycleVertexListing sizes) (fun v => v ≠ header)).elements.length < vertices.elements.length := by
  have remainder : (subtypeListing (returnCycleVertexListing sizes) (fun v => v ≠ header)).elements.length =
      (returnCycleVertexListing sizes).elements.length - 1 := allowed_one_length (returnCycleVertexListing sizes) header
  rw [remainder, normalized_cycle_atlas_original_size vertices permutation length sizes atlas]
  exact normalized_cycle_header_remainder_decreases (length + 1) (returnCycleVertexListing sizes).elements.length
    (Nat.zero_lt_succ length) (finite_listing_positive (returnCycleVertexListing sizes) header)

theorem selected_fixed_header_state_decreases (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val)
    (header : ReturnCycleVertex (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) :
    (subtypeListing (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
      (fun v => v ≠ header)).elements.length < vertices.elements.length := by
  have smaller := normalized_fixed_header_state_decreases (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length
    (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)
    (normalizedCycleAtlas (selectedCycleListing cycles permutation sizes positive atlas selected.val)
      (selectedAnchorCycle permutation sizes positive atlas anchor selected)
      (invariantSubsetPermutation permutation selected.val) (fun i : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes i.val)
      (fun i => positive i.val) (selectedCycleAtlas permutation sizes positive atlas selected.val) length divides) header
  have bounded := selection_size_bound vertices.elements selected.val.val
  rw [← selection_size_listing vertices selected.val.val] at bounded
  exact Nat.lt_of_lt_of_le smaller bounded

end ReducibleFlow.Formal

