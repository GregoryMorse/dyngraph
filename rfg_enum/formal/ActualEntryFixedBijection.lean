module
public import ActualSourceFixedInventoryFormula
public import ActualInvariantLoopFamilies
public import NumericFreeReturnFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem encoded_entry_permutation_invariant (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) {edges : V → V → Prop}
    (invariant : PermutationInvariant permutation edges) :
    PermutationInvariant permutation (encodeEntryLoops edges root) := by
  let iso : GraphIso edges edges := {
    forward := permutation.forward
    backward := permutation.backward
    left_inverse := permutation.left_inverse
    right_inverse := permutation.right_inverse
    edge_iff := invariant }
  intro first second
  simpa only [GraphIso.encodeLoops, iso, fixed] using (iso.encodeLoops root).edge_iff first second

theorem decoded_entry_permutation_invariant (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) {edges : V → V → Prop}
    (invariant : PermutationInvariant permutation edges) :
    PermutationInvariant permutation (decodeEntryLoops edges root) := by
  let iso : GraphIso edges edges := {
    forward := permutation.forward
    backward := permutation.backward
    left_inverse := permutation.left_inverse
    right_inverse := permutation.right_inverse
    edge_iff := invariant }
  intro first second
  simpa only [GraphIso.decodeLoops, iso, fixed] using (iso.decodeLoops root).edge_iff first second

def entrySourceFamilyLabels (vertices : FiniteListing V) (root : V) :
    LabelIso {edges : V → V → Prop // Loopless edges ∧ RootedReducible root edges}
      {edges : V → V → Prop // RootedSource root edges} where
  forward graph :=
    let encoded := encodeFamily vertices.elements vertices.complete root graph
    ⟨encoded.val, ⟨encoded.property.2.1, encoded.property.2.2⟩, encoded.property.1⟩
  backward graph := decodeFamily vertices.elements vertices.complete root
    ⟨graph.val, graph.property.2, graph.property.1.1, graph.property.1.2⟩
  left_inverse graph := Subtype.ext (decode_encode graph.property.1)
  right_inverse graph := Subtype.ext (encode_decode graph.property.2)

theorem entry_source_family_invariant_iff (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root)
    (graph : {edges : V → V → Prop // Loopless edges ∧ RootedReducible root edges}) :
    PermutationInvariant permutation graph.val ↔
      PermutationInvariant permutation ((entrySourceFamilyLabels vertices root).forward graph).val := by
  change PermutationInvariant permutation graph.val ↔
    PermutationInvariant permutation (encodeEntryLoops graph.val root)
  constructor
  · exact encoded_entry_permutation_invariant permutation root fixed
  · intro invariant
    have decoded := decoded_entry_permutation_invariant permutation root fixed invariant
    rw [decode_encode graph.property.1] at decoded
    exact decoded

def invariantEntrySourceLabels (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    LabelIso {graph : {edges : V → V → Prop // Loopless edges ∧ RootedReducible root edges} //
      PermutationInvariant permutation graph.val}
      {graph : {edges : V → V → Prop // RootedSource root edges} //
        PermutationInvariant permutation graph.val} :=
  markedSubtypeLabels (entrySourceFamilyLabels vertices root) _ _
    (fun graph => (entry_source_family_invariant_iff vertices root permutation fixed graph).symm)

theorem actual_entry_loopy_source_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
      permutation).elements.length =
      (rootedGraphInvariantListing vertices (RootedSource root) permutation).elements.length := by
  let labels := invariantEntrySourceLabels vertices root permutation fixed
  exact bijection_listing_length
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges) permutation)
    (rootedGraphInvariantListing vertices (RootedSource root) permutation)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem actual_entry_source_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
      permutation).elements.length =
      (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
        permutation).elements.length *
      2 ^ (quotientListing (subtypeListing vertices (fun vertex => vertex ≠ root))
        (permutationOrbitSetoid (fixedRootComplementPermutation permutation root fixed))).elements.length := by
  exact (actual_entry_loopy_source_fixed_count vertices root permutation fixed).trans
    (actual_invariant_source_loop_factor vertices permutation root fixed)

theorem actual_entry_source_numeric_cycle_factor {X : Type} (vertices : FiniteListing X) (root : X)
    (permutation : LabelIso X X) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
      permutation).elements.length =
      (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
        permutation).elements.length *
      2 ^ numericCycleProfileCycleCount
        (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed)) := by
  have cycles := actual_numeric_cycle_profile_cycle_count
    (subtypeListing vertices (fun vertex => vertex ≠ root))
    (fixedRootComplementPermutation permutation root fixed)
  rw [actual_entry_source_fixed_count vertices root permutation fixed, cycles]
  rfl

theorem actual_entry_source_numeric_fixed_count {X : Type} (vertices : FiniteListing X) (root : X)
    (permutation : LabelIso X X) (fixed : permutation.forward root = root) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
      permutation).elements.length : Int) =
      numericInventorySum
        (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed))
        (fun inventory => (numericEquivariantReachableTable
          (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
          (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
            (fixedRootComplementPermutation permutation root fixed)) inventory : Int)) *
      (2 ^ numericCycleProfileCycleCount
        (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed)) : Nat) := by
  rw [actual_entry_source_numeric_cycle_factor vertices root permutation fixed, Int.natCast_mul,
    actual_source_numeric_fixed_count vertices root permutation fixed]

end ReducibleFlow.Formal

