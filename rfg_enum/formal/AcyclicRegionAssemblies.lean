module
public import HeaderSourceSieve
public import RegionBlockCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {C : Type v}

def emptyAcyclicHeaderGraph (owner : V → C) : AcyclicHeaderGraph owner :=
  ⟨fun _ _ => False, (fun _ _ edge => False.elim edge),
    (fun _ _ edge _ => False.elim edge.choose_spec.2)⟩

theorem acyclic_header_empty_heads_count (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (empty : heads.elements.length = 0) :
    finiteCardinality ⟨acyclicHeaderGraphListing tails heads owner⟩ = 1 := by
  have noHead : ∀ c : C, False := by
    intro c
    have member := heads.complete c
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  have count := cardinality_bijection ⟨acyclicHeaderGraphListing tails heads owner⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => emptyAcyclicHeaderGraph owner)
    (fun graph => by
      apply Subtype.ext
      funext tail head
      exact False.elim (noHead head)) (fun value => by cases value; rfl)
  exact count.trans (cardinality_from_listing _ unitListing)

def regionAssemblyHeaderOwner {h : V} (partition : PointedPartition V h)
    (tail : {v : V // v ≠ h}) : PartitionRoot partition :=
  partitionBlock partition tail.val tail.property

abbrev PartitionRegionAssembly {h : V} (partition : PointedPartition V h) :=
  PartitionRegions partition × AcyclicHeaderGraph (regionAssemblyHeaderOwner partition)

noncomputable def partitionRegionAssemblyListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (PartitionRegionAssembly partition) :=
  productListing (partitionRegionListing vertices partition)
    (acyclicHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition))

def RegionAcyclicAssembly (vertices : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} =>
    PartitionRegionAssembly partition.val)

noncomputable def regionAcyclicAssemblyListing (vertices : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing (RegionAcyclicAssembly vertices h k) :=
  sigmaListing (selectedPartitionListing vertices h k)
    (fun partition => partitionRegionAssemblyListing vertices partition.val)

theorem partition_region_assembly_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨acyclicHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨acyclicHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    partition_region_count]

theorem region_acyclic_assembly_count (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ =
      ((selectedPartitionListing vertices h k).elements.map (fun partition =>
        blockWeight StrongRootNumber vertices partition.val *
          finiteCardinality ⟨acyclicHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
            (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val)⟩)).sum := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionRegionAssemblyListing vertices partition.val⟩)
    ⟨regionAcyclicAssemblyListing vertices h k⟩
  refine counted.trans ?_
  apply congrArg List.sum
  exact List.map_congr_left (fun partition _ => partition_region_assembly_count vertices partition.val)

theorem region_acyclic_assembly_zero_blocks (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h 0⟩ =
      finiteCardinality ⟨regionBlockLayerListing vertices h 0⟩ := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h 0)
    (fun partition => ⟨partitionRegionListing vertices partition.val⟩)
    ⟨regionBlockLayerListing vertices h 0⟩
  rw [region_acyclic_assembly_count]
  refine Eq.trans ?_ counted.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have headsEmpty : (partitionRootListing vertices partition.val).elements.length = 0 := partition.property
  rw [acyclic_header_empty_heads_count (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val) headsEmpty,
    Nat.mul_one, partition_region_count]

noncomputable def RegionAcyclicAssemblyNumber (n k : Nat) : Nat :=
  finiteCardinality ⟨regionAcyclicAssemblyListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩

theorem region_acyclic_assembly_number_zero_blocks (n : Nat) :
    RegionAcyclicAssemblyNumber n 0 = RegionBlockNumber n 0 :=
  region_acyclic_assembly_zero_blocks _ _

theorem region_acyclic_assembly_number_empty : RegionAcyclicAssemblyNumber 0 0 = 1 := by
  rw [region_acyclic_assembly_number_zero_blocks, region_block_number_empty]

theorem region_acyclic_assembly_number_nonempty_zero (n : Nat) :
    RegionAcyclicAssemblyNumber (n + 1) 0 = 0 := by
  rw [region_acyclic_assembly_number_zero_blocks, region_block_number_nonempty_zero]

theorem region_acyclic_assembly_empty_of_block_layers (vertices : FiniteListing V) (h : V) (k : Nat)
    (zero : finiteCardinality ⟨regionBlockLayerListing vertices h k⟩ = 0) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ = 0 := by
  have noLayer : ∀ layer : RegionBlockLayer vertices h k, False := by
    intro layer
    have empty : (regionBlockLayerListing vertices h k).elements = [] :=
      List.length_eq_zero_iff.mp ((cardinality_from_listing _ (regionBlockLayerListing vertices h k)).symm.trans zero)
    have member := (regionBlockLayerListing vertices h k).complete layer
    rw [empty] at member
    cases member
  have empty : (regionAcyclicAssemblyListing vertices h k).elements = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun assembly _ => noLayer ⟨assembly.fst, assembly.snd.fst⟩)
  rw [cardinality_from_listing _ (regionAcyclicAssemblyListing vertices h k), empty]
  rfl

theorem region_acyclic_assembly_number_empty_positive (k : Nat) :
    RegionAcyclicAssemblyNumber 0 (k + 1) = 0 :=
  region_acyclic_assembly_empty_of_block_layers _ _ _ (region_block_number_empty_positive k)

theorem region_acyclic_assembly_number_above_size (n k : Nat) (above : n < k) :
    RegionAcyclicAssemblyNumber n k = 0 :=
  region_acyclic_assembly_empty_of_block_layers _ _ _ (region_block_number_above_size n k above)

theorem partition_region_assembly_source_sieve {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (nonempty : Nonempty (PartitionRoot partition)) :
    (finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩ : Int) =
      ((predicateCandidates (partitionRootListing vertices partition).elements).map (fun selected =>
        (if selectionSize (partitionRootListing vertices partition).elements selected = 0 then 0 else
          AlternatingSign (selectionSize (partitionRootListing vertices partition).elements selected + 1)) *
        (finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices partition)
          (partitionRootListing vertices partition)
          (fun assembly head => Source (headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val) head)
          selected⟩ : Int))).sum :=
  source_population_count_sieve (partitionRegionAssemblyListing vertices partition)
    (partitionRootListing vertices partition)
    (fun assembly => headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val)
    (fun assembly => assembly.snd.property.2) nonempty

theorem region_acyclic_assembly_source_sieve (vertices : FiniteListing V) (h : V) (k : Nat)
    (positive : 0 < k) :
    (finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ : Int) =
      ((selectedPartitionListing vertices h k).elements.map (fun partition =>
        ((predicateCandidates (partitionRootListing vertices partition.val).elements).map (fun selected =>
          (if selectionSize (partitionRootListing vertices partition.val).elements selected = 0 then 0 else
            AlternatingSign (selectionSize (partitionRootListing vertices partition.val).elements selected + 1)) *
          (finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices partition.val)
            (partitionRootListing vertices partition.val)
            (fun assembly head => Source
              (headerCondensation (regionAssemblyHeaderOwner partition.val) assembly.snd.val) head)
            selected⟩ : Int))).sum)).sum := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionRegionAssemblyListing vertices partition.val⟩)
    ⟨regionAcyclicAssemblyListing vertices h k⟩
  have cast := congrArg (fun n : Nat => (n : Int)) counted
  refine cast.trans ?_
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have headLength : 0 < (partitionRootListing vertices partition.val).elements.length := by
    change 0 < partitionBlockCount vertices partition.val
    rw [partition.property]
    exact positive
  have nonempty : Nonempty (PartitionRoot partition.val) := by
    cases shape : (partitionRootListing vertices partition.val).elements with
    | nil => simp only [shape, List.length_nil] at headLength; omega
    | cons head tail => exact ⟨head⟩
  exact partition_region_assembly_source_sieve vertices partition.val nonempty

end ReducibleFlow.Formal

