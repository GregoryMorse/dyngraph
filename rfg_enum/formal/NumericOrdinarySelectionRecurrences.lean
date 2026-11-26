module
public import NumericConvolutionBoundaryGuards

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

/-- The actual D recurrence is entirely expressed through numeric B/D
convolutions after extracting the selected and complementary profiles. -/
theorem actual_numeric_acyclic_selection_recurrence (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (numericEquivariantAcyclicTable (actualPermutationNumericProfile vertices permutation) inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        numericSourceInventoryConvolution (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) inventory)).sum :=
  (congrArg (fun count : Nat => (count : Int))
    (actual_equivariant_acyclic_table_numeric vertices permutation inventory)).symm.trans
      ((equivariant_acyclic_inventory_convolution vertices permutation inventory nonempty).trans
        (congrArg List.sum (List.map_congr_left (fun selected _ =>
          equivariant_source_inventory_convolution_numeric vertices permutation selected inventory))))

theorem numeric_acyclic_selection_recurrence (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (nonempty : Nonempty (NumericCycleProfileVertex profile)) :
    (numericEquivariantAcyclicTable profile inventory : Int) =
      ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map
        (fun selected => numericSourceInventoryConvolution
          (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          inventory)).sum :=
  (equivariant_acyclic_inventory_convolution (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) inventory nonempty).trans
      (congrArg List.sum (List.map_congr_left (fun selected _ =>
        equivariant_source_inventory_convolution_numeric (numericCycleProfileVertexListing profile)
          (numericCycleProfilePermutation profile) selected inventory)))

/-- The reached-support subtraction retains the same pool profile and
uses numeric A/D entries and the numeric invariant pool kernel. -/
theorem actual_numeric_reachable_selection_recurrence (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (numericEquivariantReachableTable (actualPermutationNumericProfile pools poolPermutation)
      (actualPermutationNumericProfile vertices permutation) inventory : Int) =
      (numericEquivariantAcyclicTable (actualPermutationNumericProfile vertices permutation) inventory : Int) *
        numericPoolInventoryKernel (actualPermutationNumericProfile pools poolPermutation)
          (actualPermutationNumericProfile vertices permutation) inventory -
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        numericReachedInventoryConvolution (actualPermutationNumericProfile pools poolPermutation)
          (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) inventory)).sum := by
  have envelope := congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int))
    (actual_equivariant_acyclic_table_numeric vertices permutation inventory)))
      (actual_pool_inventory_kernel_numeric pools poolPermutation vertices permutation inventory)
  have properSum := congrArg List.sum (List.map_congr_left
    (l := (invariantPredicateListing vertices permutation).elements) (fun selected _ =>
    equivariant_reached_inventory_convolution_numeric pools poolPermutation vertices permutation selected inventory))
  exact (congrArg (fun count : Nat => (count : Int))
    (actual_equivariant_reachable_table_numeric pools poolPermutation vertices permutation inventory)).symm.trans
      ((equivariant_reachable_inventory_convolution pools poolPermutation vertices permutation inventory).trans
        (congr (congrArg Int.sub envelope) properSum))

end ReducibleFlow.Formal

