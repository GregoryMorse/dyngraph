module
public import HamiltonianOrderGraph
public import PermutationWords
public import UnrootedMassExpansion

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def rootedOrderPermutationLabels (vertices : FiniteListing V) (root : V) :
    LabelIso (RootedCycleOrder vertices root) (PermutationWord (vertices.elements.erase root)) where
  forward order := ⟨order.val, (List.cons_perm_iff_perm_erase.mp order.property).2⟩
  backward word := ⟨word.val, List.cons_perm_iff_perm_erase.mpr ⟨vertices.complete root, word.property⟩⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem rooted_cycle_order_factorial (vertices : FiniteListing V) (root : V) :
    finiteCardinality ⟨rootedCycleOrderListing vertices root⟩ =
      Factorial (vertices.elements.length - 1) := by
  let labels := rootedOrderPermutationLabels vertices root
  have count := cardinality_bijection
    ⟨rootedCycleOrderListing vertices root⟩
    ⟨permutationWordListing (vertices.elements.erase root) (vertices.nodup.erase root)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [permutation_word_factorial (vertices.elements.erase root) (vertices.nodup.erase root),
    List.length_erase_of_mem (vertices.complete root)] at count
  exact count

theorem full_predecessor_cycle_factorial (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (root : V) :
    finiteCardinality ⟨selectedHeaderGraphListing vertices (fun _ => True)⟩ =
      Factorial (vertices.elements.length - 1) := by
  rw [full_predecessor_cycle_order_count vertices size root,
    rooted_cycle_order_factorial vertices root]

theorem all_selected_mass_factorial (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (root : V) (capacity : V → Nat) :
    selectedPredecessorMass vertices capacity (fun _ => True) =
      Factorial (vertices.elements.length - 1) * (vertices.elements.map capacity).prod := by
  rw [all_selected_mass_count vertices size, full_predecessor_cycle_factorial vertices size root]

/-- The cycle term is evaluated; the partition sum is still expressed
with retained root choices before aggregation by block mass. -/
theorem unpointed_mass_factorial_partition_expansion (vertices : FiniteListing V)
    (base : V) (mass : V → Nat) (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices (fun v => 2 ^ mass v - 1) : Int) =
      AlternatingSign (vertices.elements.length + 1) *
        ((Factorial (vertices.elements.length - 1) *
          (vertices.elements.map (fun v => 2 ^ mass v - 1)).prod : Nat) : Int) +
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((unrootedPartitionRootsListing vertices base partition).elements.map (fun roots =>
          assignmentSieveTerm vertices mass
            (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots⟩)))).sum)).sum := by
  rw [unpointed_mass_unrooted_expansion vertices base mass size,
    full_predecessor_cycle_factorial vertices size base]

end ReducibleFlow.Formal

