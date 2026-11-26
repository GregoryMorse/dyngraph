module
public import FixedRootStrongAtoms
public import PointedStrongCiProduct

@[expose] public section

/-! WHOLE actual marked SCC-discrete signed graph count is the complete
root-containing subset convolution of WHOLE Strong atoms and actual signed
SCC-discrete complement. Uses existing BOTH anchor inverse maps directly. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem marked_source_discrete_actual_negative_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (loops : Bool) :
    markedSourceDiscreteSignedCount vertices permutation loops = -sccSourceDiscreteSignedCount vertices permutation loops := by
  unfold markedSourceDiscreteSignedCount sccSourceDiscreteSignedCount
  rw [← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have positive := finite_listing_positive (sccSourceOrbitListing vertices permutation graph.val.val graph.property)
    (sccSourceVertexOrbit permutation graph.val.val graph.property root)
  change 0 < sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property at positive
  have restores : sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property - 1 + 1 =
      sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property := by omega
  have shifted := alternating_sign_succ (sccSourceGraphOrbitCount vertices permutation graph.val.val graph.property - 1)
  rw [restores] at shifted
  exact (congrArg Int.neg shifted).trans (Int.neg_neg _)|>.symm

theorem fixed_root_marked_discrete_whole_strong_convolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root = root) (loops : Bool) :
    markedSourceDiscreteSignedCount vertices permutation loops =
      ((anchoredInvariantSelectionListing vertices permutation root).elements.map
        (fun selected : AnchoredInvariantSelection permutation root =>
          (finiteCardinality ⟨strongSetInvariantAtomListing (subtypeListing vertices selected.val.val)
            (invariantSubsetPermutation permutation selected.val) loops⟩ : Int) *
          sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) loops)).sum := by
  rw [marked_source_discrete_actual_negative_count vertices permutation root loops,
    strong_set_anchor_whole_signed_convolution vertices permutation root loops, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have fixedSelected : (invariantSubsetPermutation permutation selected.val).forward
      (⟨root, selected.property⟩ : {v // selected.val.val v}) = ⟨root, selected.property⟩ := Subtype.ext fixed
  rw [fixed_root_single_orbit_whole_strong_count (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) ⟨root, selected.property⟩ fixedSelected loops,
    Int.neg_mul, Int.neg_neg]

theorem fixed_root_selected_strong_whole_native_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (root : V) (fixed : permutation.forward root = root) (loops : Bool)
    (bound : Nat) (selected : AnchoredInvariantSelection permutation root)
    (bounded : (subtypeListing vertices selected.val.val).elements.length < bound + 1)
    (output : CyclePartition (subtypeListing vertices selected.val.val).elements.length)
    (inventory : PermutationOrbitInventory (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) = output.val) :
    strongCiSourceQuery loops bound (subtypeListing vertices selected.val.val).elements.length
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile _ output)) =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile _ output) *
        strongSetSingleOrbitCount (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) ⟨root, selected.property⟩ loops := by
  rw [fixed_root_single_orbit_whole_strong_count _ _ _ (Subtype.ext fixed)]
  exact strong_ci_source_whole_literal_graph_count (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) loops bound
    (finite_listing_positive _ ⟨root, selected.property⟩) bounded output inventory

end ReducibleFlow.Formal

