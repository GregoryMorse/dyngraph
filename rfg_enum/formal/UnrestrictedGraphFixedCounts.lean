module
public import UnrestrictedGraphCycleArithmetic
public import ActualInvariantLoopFamilies

@[expose] public section

/-! Whole unrestricted fixed digraph counts for actual arbitrary finite
permutations. Every matrix coordinate is counted; loopless counts remove
exactly one diagonal orbit per vertex cycle. -/
namespace ReducibleFlow.Formal

variable {V I : Type}

theorem unrestricted_graph_fixed_with_loops (vertices : FiniteListing V) (permutation : LabelIso V V)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (rootedGraphInvariantListing vertices (fun _ => True) permutation).elements.length =
      2 ^ CycleEdgeKernel indices indices sizes sizes := by
  let labels : LabelIso {graph : {E : V → V → Prop // True} // PermutationInvariant permutation graph.val}
      (InvariantBipartiteEdges permutation permutation) := {
    forward graph := ⟨graph.val.val, graph.property⟩
    backward graph := ⟨⟨graph.val, True.intro⟩, graph.property⟩
    left_inverse _ := Subtype.ext (Subtype.ext rfl)
    right_inverse _ := Subtype.ext rfl }
  have counted := bijection_listing_length (rootedGraphInvariantListing vertices (fun _ => True) permutation)
    (invariantBipartiteEdgeListing vertices vertices permutation permutation)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have kernel := invariant_bipartite_edge_cycle_kernel vertices vertices permutation permutation
    indices indices sizes positive sizes positive atlas atlas
  rw [cardinality_from_listing _ (invariantBipartiteEdgeListing vertices vertices permutation permutation)] at kernel
  exact counted.trans kernel

theorem unrestricted_graph_fixed_diagonal_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (rootedGraphInvariantListing vertices (fun _ => True) permutation).elements.length =
      (rootedGraphInvariantListing vertices Loopless permutation).elements.length * 2 ^ indices.elements.length := by
  let forbidden := noInvariantLoopsForbidden permutation
  let allowed : LabelIso {v : V // ¬ forbidden.val v} V := {
    forward := Subtype.val
    backward v := ⟨v, fun empty => False.elim empty⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := rfl }
  let allowedAtlas : PermutationCycleAtlas (allowedInvariantLoopPermutation permutation forbidden) sizes positive := {
    labels := allowed.trans atlas.labels
    commutes v := atlas.commutes v.val }
  have factor := invariant_loop_property_cycle_count vertices permutation (fun _ => True) forbidden
    (fun _ => ⟨fun _ => ⟨True.intro, fun _ empty => False.elim empty⟩, fun _ => True.intro⟩)
    indices sizes positive allowedAtlas
  have plain : (fun E : V → V → Prop => Loopless E ∧ True) = Loopless := by
    funext E
    exact propext ⟨fun valid => valid.1, fun valid => ⟨valid, True.intro⟩⟩
  rw [plain] at factor
  exact factor

theorem unrestricted_graph_fixed_loopless (vertices : FiniteListing V) (permutation : LabelIso V V)
    (indices : FiniteListing I) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (rootedGraphInvariantListing vertices Loopless permutation).elements.length =
      2 ^ (CycleEdgeKernel indices indices sizes sizes - indices.elements.length) := by
  have enough : indices.elements.length ≤ CycleEdgeKernel indices indices sizes sizes := by
    have bound := unrestricted_cycle_positive_size (indices.elements.map sizes) (by
      intro a member
      obtain ⟨i, _, same⟩ := List.mem_map.mp member
      exact same ▸ positive i)
    rw [List.length_map] at bound
    rw [unrestricted_cycle_kernel_word, unrestricted_cross_self]
    omega
  apply Nat.mul_right_cancel (show 0 < 2 ^ indices.elements.length from Nat.pow_pos (by omega))
  rw [← unrestricted_graph_fixed_diagonal_factor vertices permutation indices sizes positive atlas,
    unrestricted_graph_fixed_with_loops vertices permutation indices sizes positive atlas,
    ← Nat.pow_add, Nat.sub_add_cancel enough]

theorem unrestricted_graph_fixed_native_exponent (vertices : FiniteListing V) (loops : Bool)
    (permutation : LabelIso V V) (indices : FiniteListing I) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) :
    (rootedGraphInvariantListing vertices (fun E => if loops then True else Loopless E) permutation).elements.length =
      2 ^ unrestrictedGraphCycleExponent loops (indices.elements.map sizes) := by
  rw [unrestricted_graph_cycle_exponent_full]
  cases loops with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
    rw [← unrestricted_cycle_kernel_word]
    exact unrestricted_graph_fixed_loopless vertices permutation indices sizes positive atlas
  | true =>
    simp only [↓reduceIte, Nat.sub_zero]
    rw [← unrestricted_cycle_kernel_word]
    exact unrestricted_graph_fixed_with_loops vertices permutation indices sizes positive atlas

end ReducibleFlow.Formal

