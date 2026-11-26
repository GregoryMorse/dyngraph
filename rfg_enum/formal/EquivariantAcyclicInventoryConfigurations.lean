module
public import SelectedSingleOrbitContentTotal
public import EquivariantHeaderSourceRecurrence
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type w}

open Classical

abbrev EquivariantAcyclicDecoratedPartition (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition ×
      EquivariantAcyclicHeaderGraph (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition))

noncomputable def equivariantAcyclicDecoratedPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantAcyclicDecoratedPartition vertices permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition)
      (equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
        permutation (equivariantPartitionBlockPermutation partition)))

abbrev EquivariantAcyclicInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :=
  {data : EquivariantAcyclicDecoratedPartition vertices permutation // PartitionBlockOrbitInventory vertices data.fst = inventory}

noncomputable def equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : FiniteListing (EquivariantAcyclicInventoryConfiguration vertices permutation inventory) :=
  subtypeListing (equivariantAcyclicDecoratedPartitionListing vertices permutation) _

/-- Actual complete region decorations and invariant acyclic cross-edge
graphs, retaining their entire block-orbit inventory. -/
noncomputable def EquivariantAcyclicInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantAcyclicInventoryConfigurationListing vertices permutation inventory⟩

theorem equivariant_acyclic_inventory_count_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantAcyclicInventoryNumber vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            finiteCardinality ⟨equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val)
              (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)⟩ else 0)).sum := by
  have filtered := cardinality_filtered_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => productListing (equivariantPartitionRegionFamilyListing vertices partition)
      (equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
        permutation (equivariantPartitionBlockPermutation partition)))
    (fun partition => PartitionBlockOrbitInventory vertices partition = inventory)
  refine filtered.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same]
    exact cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition⟩
      ⟨equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
        permutation (equivariantPartitionBlockPermutation partition)⟩ _
  · rw [if_neg same, if_neg same]

theorem nat_inventory_sum_int_cast (labels : List A) (weight : A → Nat) :
    ((labels.map weight).sum : Int) = (labels.map (fun a => (weight a : Int))).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

noncomputable def equivariantPartitionSourceSieveNumber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Int :=
  ((predicateCandidates (equivariantPartitionBlockOrbitListing vertices partition).elements).map (fun selected =>
    (if selectionSize (equivariantPartitionBlockOrbitListing vertices partition).elements selected = 0 then 0
      else AlternatingSign (selectionSize (equivariantPartitionBlockOrbitListing vertices partition).elements selected + 1)) *
    (equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl)
      (sourceOrbitSelectionPredicate (equivariantPartitionBlockPermutation partition) selected) : Int))).sum

theorem equivariant_acyclic_inventory_source_sieve (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          (EquivariantPartitionRegionNumber vertices partition : Int) * equivariantPartitionSourceSieveNumber vertices partition
        else 0)).sum := by
  rw [equivariant_acyclic_inventory_count_sum, nat_inventory_sum_int_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same, Int.natCast_mul]
    apply congrArg (fun number : Int => (EquivariantPartitionRegionNumber vertices partition : Int) * number)
    obtain ⟨vertex⟩ := nonempty
    exact equivariant_header_source_recurrence vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) ⟨Quotient.mk partition.val vertex⟩
  · rw [if_neg same, if_neg same]
    rfl

end ReducibleFlow.Formal

