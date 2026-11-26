module
public import EquivariantQuotientReturnAssemblies
public import EquivariantMarkedPoolReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantQuotientMarkedReturnPopulation (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  {data : EquivariantQuotientReturnPopulation vertices partition //
    ∀ block, marked.val block → (equivariantQuotientSinkPredicate partition data.snd).val block}

abbrev EquivariantQuotientMarkedReachableGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  EquivariantReachableMarkedPoolHeaderGraph (Quotient.mk partition.val) marked.val permutation
    (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation

noncomputable def equivariantQuotientMarkedReachableGraphListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (EquivariantQuotientMarkedReachableGraph partition marked) :=
  equivariantReachableMarkedPoolHeaderGraphListing unitListing vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) marked.val permutation (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation

def equivariantQuotientMarkedReturnPopulationLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    LabelIso (EquivariantQuotientMarkedReturnPopulation vertices partition marked)
      (EquivariantPartitionRegionFamily vertices partition × EquivariantQuotientMarkedReachableGraph partition marked) where
  forward data := (data.val.fst, ⟨⟨data.val.snd.val, data.property⟩, data.val.snd.property⟩)
  backward data := ⟨(data.fst, ⟨data.snd.val.val, data.snd.property⟩), data.snd.val.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Prod.ext rfl (Subtype.ext rfl)

/-- An intersection of missed sink-orbit events is precisely a local
region family paired with a reachable marked-sink header graph. -/
theorem equivariant_quotient_marked_return_population_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    finiteCardinality ⟨subtypeListing (equivariantQuotientReturnPopulationListing vertices partition)
      (fun data => ∀ block, marked.val block → (equivariantQuotientSinkPredicate partition data.snd).val block)⟩ =
      EquivariantPartitionRegionNumber vertices partition *
        finiteCardinality ⟨equivariantQuotientMarkedReachableGraphListing vertices partition marked⟩ := by
  let regions := equivariantPartitionRegionFamilyListing vertices partition
  let graphs := equivariantQuotientMarkedReachableGraphListing vertices partition marked
  let labels := equivariantQuotientMarkedReturnPopulationLabels vertices partition marked
  exact (cardinality_bijection _ ⟨productListing regions graphs⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_product ⟨regions⟩ ⟨graphs⟩ _)

noncomputable def EquivariantQuotientMarkedReturnCoreWeight (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Int :=
  AlternatingSign (InvariantPredicateOrbitSize (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) marked) *
      ((EquivariantPartitionRegionNumber vertices partition *
        finiteCardinality ⟨equivariantQuotientMarkedReachableGraphListing vertices partition marked⟩ : Nat) : Int)

noncomputable def EquivariantQuotientFreeReturnBits (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Nat :=
  2 ^ ((quotientListing vertices (permutationOrbitSetoid permutation)).elements.length -
    InvariantPredicateOrbitSize vertices permutation
      (ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation
        (equivariantPartitionBlockPermutation partition) (fun _ => rfl) marked))

theorem equivariant_quotient_return_assembly_marked_sieve (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    (finiteCardinality ⟨equivariantQuotientReturnAssemblyListing vertices partition⟩ : Int) =
      ((invariantPredicateListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition)).elements.map (fun marked =>
          EquivariantQuotientMarkedReturnCoreWeight vertices partition marked *
            (EquivariantQuotientFreeReturnBits vertices partition marked : Int))).sum := by
  apply (equivariant_tagged_return_assembly_signed_sieve vertices (quotientListing vertices partition.val)
    (equivariantQuotientReturnPopulationListing vertices partition) permutation
    (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val) (fun _ => rfl)
    (fun data => equivariantQuotientSinkPredicate partition data.snd)).trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  rw [equivariant_quotient_marked_return_population_count vertices partition marked]
  rfl

end ReducibleFlow.Formal

