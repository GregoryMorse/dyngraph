module
public import GraphInvariantInventoryClasses
public import ActualPermutationNumericProfiles
public import EquivariantFixedHeaderInventoryFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem actual_strong_rooted_region_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) :
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation).elements.length =
        finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation root⟩ :=
  (cardinality_from_listing ⟨equivariantStrongRootedGraphListing vertices permutation root⟩
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation)).symm

theorem actual_strong_rooted_header_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation).elements.length =
        ActualFixedHeaderRegionNumber (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed) :=
  (actual_strong_rooted_region_fixed_count vertices root permutation).trans
    (equivariant_region_fixed_header_split vertices permutation root fixed)

theorem actual_strong_rooted_numeric_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation).elements.length =
        numericFixedHeaderTable
          (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
            (fixedRootComplementPermutation permutation root fixed)) :=
  (actual_strong_rooted_header_fixed_count vertices root permutation fixed).trans
    (actual_fixed_header_table_numeric (subtypeListing vertices (fun vertex => vertex ≠ root))
      (fixedRootComplementPermutation permutation root fixed))

theorem actual_strong_rooted_marked_inventory_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    ((rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root) permutation).elements.length : Int) =
        EquivariantFixedHeaderMarkedInventoryExpression (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed) :=
  (congrArg (fun count : Nat => (count : Int))
    (actual_strong_rooted_region_fixed_count vertices root permutation)).trans
      (equivariant_root_region_marked_inventory_formula vertices permutation fixed)

end ReducibleFlow.Formal

