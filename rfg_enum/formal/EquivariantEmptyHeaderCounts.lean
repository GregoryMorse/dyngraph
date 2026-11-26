module
public import EmptyEquivariantInventorySupport
public import AcyclicRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p z
variable {V : Type u} {I : Type w} {P : Type p} {X : Type z}

theorem finite_listing_unique_cardinality (listing : FiniteListing X) (point : X)
    (unique : ∀ other, other = point) : finiteCardinality ⟨listing⟩ = 1 := by
  rw [cardinality_from_listing _ listing, finite_listing_unique listing point unique]
  rfl

theorem equivariant_section_empty_count (cells : FiniteListing I) (permutation : LabelIso I I)
    (fiber : I → Type z) (fiberListings : ∀ i, FiniteListing (fiber i))
    (step : ∀ i, fiber i → fiber (permutation.forward i)) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantSectionListing cells permutation fiber fiberListings step⟩ = 1 := by
  let point : EquivariantSection permutation fiber step :=
    ⟨fun i => False.elim (empty i), fun i => False.elim (empty i)⟩
  apply finite_listing_unique_cardinality
    (equivariantSectionListing cells permutation fiber fiberListings step) point
  intro other
  apply Subtype.ext
  funext i
  exact False.elim (empty i)

theorem equivariant_partition_region_empty_count (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (empty : ∀ _ : V, False) :
    EquivariantPartitionRegionNumber vertices partition = 1 :=
  equivariant_section_empty_count (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block))
    (equivariantPartitionRegionStep vertices partition)
    (empty_setoid_quotient empty partition.val)

def emptyEquivariantAcyclicHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) : EquivariantAcyclicHeaderGraph owner tailPermutation headPermutation :=
  ⟨emptyAcyclicHeaderGraph owner, fun _ _ => Iff.rfl⟩

theorem equivariant_acyclic_header_empty_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)
    (emptyEquivariantAcyclicHeaderGraph owner tailPermutation headPermutation)
  intro graph
  apply Subtype.ext
  apply Subtype.ext
  funext tail head
  exact False.elim (empty head)

def emptyEquivariantPoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation :=
  ⟨(emptyAcyclicHeaderGraph owner, fun _ _ => False), ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩

def emptyEquivariantReachablePoolHeaderGraph (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (empty : ∀ _ : I, False) :
    EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation :=
  ⟨emptyEquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation,
    fun head => False.elim (empty head)⟩

theorem equivariant_pool_header_empty_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing I) (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation)
    (emptyEquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation)
  intro graph
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext tail head
    exact False.elim (empty head)
  · funext pool head
    exact False.elim (empty head)

theorem equivariant_reachable_pool_header_empty_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing I) (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation)
    (emptyEquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation empty)
  intro graph
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext tail head
    exact False.elim (empty head)
  · funext pool head
    exact False.elim (empty head)

end ReducibleFlow.Formal

