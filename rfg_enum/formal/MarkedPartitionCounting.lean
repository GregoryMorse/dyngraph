module
public import ChainDecoratedPartition
public import MarkedConeNumbers
public import SingleMarkedPi
public import WeightedPartitionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev MarkedConePair (V : Type u) (h : V) :=
  {pair : RootedConeData V h × V //
    AllUpTreeChain pair.fst.fst (assembledFocus (coneStripRoot pair.fst.snd)) pair.snd}

def markedConeToPair {h : V} (data : MarkedRootedConeData V h) : MarkedConePair V h :=
  ⟨(⟨data.fst, data.snd.snd.val⟩, data.snd.fst), data.snd.snd.property⟩

def markedPairToCone {h : V} (data : MarkedConePair V h) : MarkedRootedConeData V h :=
  ⟨data.val.fst.fst, data.val.snd, ⟨data.val.fst.snd, data.property⟩⟩

theorem marked_cone_pair_back {h : V} (data : MarkedRootedConeData V h) :
    markedPairToCone (markedConeToPair data) = data := by
  rcases data with ⟨tree, point, cone⟩
  rfl

theorem marked_cone_pair_forward {h : V} (data : MarkedConePair V h) :
    markedConeToPair (markedPairToCone data) = data := by
  rcases data with ⟨⟨⟨tree, cone⟩, point⟩, chain⟩
  rfl

noncomputable def markedConePairListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (MarkedConePair V h) :=
  subtypeListing (productListing (rootedConeDataListing vertices h) vertices) _

theorem marked_cone_pair_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨markedConePairListing vertices h⟩ =
      MarkedRootedConeNumber vertices.elements.length :=
  (cardinality_bijection ⟨markedConePairListing vertices h⟩ ⟨markedRootedConeListing vertices h⟩
    markedPairToCone markedConeToPair marked_cone_pair_forward marked_cone_pair_back).trans
    (marked_rooted_cone_count_by_size vertices h)

abbrev PartitionMarkedConeChoices {h : V} (partition : PointedPartition V h)
    (atBlock : PartitionRoot partition) :=
  SingleMarkedPi
    (fun c : PartitionRoot partition =>
      RootedConeData (PartitionFiber partition c) (partitionFiberRoot partition c)) atBlock
    (fun cone point => AllUpTreeChain cone.fst (assembledFocus (coneStripRoot cone.snd)) point)

abbrev MarkedPartitionChoices {h : V} (partition : PointedPartition V h) :=
  Sigma (fun c : PartitionRoot partition =>
    PartitionMarkedConeChoices partition c × UpRootFocusAssembly (PartitionRoot partition) c)

abbrev AllMarkedPartitionChoices (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => MarkedPartitionChoices partition)

def chainDecoratedToMarkedChoices {h : V} (data : ChainDecoratedPartition V h) :
    AllMarkedPartitionChoices V h :=
  ⟨data.fst.partition, data.snd.fst,
    (⟨((fun c => ⟨data.fst.trees c, data.fst.cones c⟩), data.snd.snd.val), data.snd.snd.property.2⟩,
      ⟨data.fst.top, data.snd.snd.property.1⟩)⟩

def markedChoicesToChainDecorated {h : V} (data : AllMarkedPartitionChoices V h) :
    ChainDecoratedPartition V h :=
  ⟨partitionChoicesToDecorated ⟨data.fst, data.snd.snd.fst.val.fst, data.snd.snd.snd.val⟩,
    data.snd.fst, ⟨data.snd.snd.fst.val.snd, data.snd.snd.snd.property, data.snd.snd.fst.property⟩⟩

theorem chain_decorated_marked_choices_back {h : V} (data : ChainDecoratedPartition V h) :
    markedChoicesToChainDecorated (chainDecoratedToMarkedChoices data) = data := by
  rcases data with ⟨⟨partition, trees, cones, top⟩, c, point⟩
  rfl

theorem chain_decorated_marked_choices_forward {h : V} (data : AllMarkedPartitionChoices V h) :
    chainDecoratedToMarkedChoices (markedChoicesToChainDecorated data) = data := by
  rcases data with ⟨partition, c, cones, top⟩
  rfl

noncomputable def partitionMarkedConesListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (c : PartitionRoot partition) :
    FiniteListing (PartitionMarkedConeChoices partition c) :=
  subtypeListing (productListing (partitionConesListing vertices partition)
    (partitionFiberListing vertices partition c)) _

noncomputable def markedPartitionChoicesListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (MarkedPartitionChoices partition) :=
  sigmaListing (partitionRootListing vertices partition) (fun c =>
    productListing (partitionMarkedConesListing vertices partition c)
      (upRootFocusListing (partitionRootListing vertices partition) c))

noncomputable def allMarkedPartitionChoicesListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (AllMarkedPartitionChoices V h) :=
  sigmaListing (pointedPartitionListing vertices h) (markedPartitionChoicesListing vertices)

noncomputable def markedPartitionConeWeight {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (c : PartitionRoot partition) : Nat :=
  MarkedRootedConeNumber (partitionFiberListing vertices partition c).elements.length *
    ((subtypeListing (partitionRootListing vertices partition) (fun other => other ≠ c)).elements.map
      (fun other => ConeNumber (partitionFiberListing vertices partition other.val).elements.length)).prod *
    FocusUpRootNumber ((partitionRootListing vertices partition).elements.length - 1)

theorem partition_marked_cones_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (c : PartitionRoot partition) :
    finiteCardinality ⟨partitionMarkedConesListing vertices partition c⟩ =
      MarkedRootedConeNumber (partitionFiberListing vertices partition c).elements.length *
      ((subtypeListing (partitionRootListing vertices partition) (fun other => other ≠ c)).elements.map
        (fun other => ConeNumber (partitionFiberListing vertices partition other.val).elements.length)).prod := by
  have count := single_marked_pi_count (partitionRootListing vertices partition)
    (fun other => rootedConeDataListing (partitionFiberListing vertices partition other)
      (partitionFiberRoot partition other))
    (fun other => starRootedCone (partitionFiberRoot partition other)) c
    (fun cone point => AllUpTreeChain cone.fst (assembledFocus (coneStripRoot cone.snd)) point)
    (markedConePairListing (partitionFiberListing vertices partition c) (partitionFiberRoot partition c))
    ⟨partitionMarkedConesListing vertices partition c⟩
  rw [marked_cone_pair_count] at count
  have factors := congrArg List.prod (List.map_congr_left
    (l := (subtypeListing (partitionRootListing vertices partition) (fun other => other ≠ c)).elements)
    (fun other _ => rooted_cone_count_by_size (partitionFiberListing vertices partition other.val)
      (partitionFiberRoot partition other.val)))
  exact count.trans (congrArg (fun other =>
    MarkedRootedConeNumber (partitionFiberListing vertices partition c).elements.length * other) factors)

theorem marked_partition_block_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (c : PartitionRoot partition) :
    finiteCardinality ⟨productListing (partitionMarkedConesListing vertices partition c)
      (upRootFocusListing (partitionRootListing vertices partition) c)⟩ =
      markedPartitionConeWeight vertices partition c := by
  rw [cardinality_product ⟨partitionMarkedConesListing vertices partition c⟩
    ⟨upRootFocusListing (partitionRootListing vertices partition) c⟩,
    partition_marked_cones_count, up_root_assembly_count_by_size]
  rfl

theorem marked_partition_choices_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨markedPartitionChoicesListing vertices partition⟩ =
      ((partitionRootListing vertices partition).elements.map
        (markedPartitionConeWeight vertices partition)).sum := by
  have rows := cardinality_sigma (partitionRootListing vertices partition)
    (fun c => ⟨productListing (partitionMarkedConesListing vertices partition c)
      (upRootFocusListing (partitionRootListing vertices partition) c)⟩)
    ⟨markedPartitionChoicesListing vertices partition⟩
  exact rows.trans (congrArg (fun weight =>
    ((partitionRootListing vertices partition).elements.map weight).sum)
    (funext (marked_partition_block_count vertices partition)))

/-- Count the actual all-UP-marked graphs by one independently marked
cone, the remaining ordinary cones, and the UP-root top interface.
Every label partition and every possible marked block are included. -/
theorem chain_marked_graph_partition_weighted_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        ((partitionRootListing vertices partition).elements.map
          (markedPartitionConeWeight vertices partition)).sum)).sum := by
  calc
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
        finiteCardinality ⟨chainDecoratedPartitionListing vertices h⟩ :=
      chain_marked_graph_decorated_count vertices h
    _ = finiteCardinality ⟨allMarkedPartitionChoicesListing vertices h⟩ :=
      cardinality_bijection _ _ chainDecoratedToMarkedChoices markedChoicesToChainDecorated
        chain_decorated_marked_choices_back chain_decorated_marked_choices_forward
    _ = ((pointedPartitionListing vertices h).elements.map (fun partition =>
        finiteCardinality ⟨markedPartitionChoicesListing vertices partition⟩)).sum :=
      cardinality_sigma (pointedPartitionListing vertices h)
        (fun partition => ⟨markedPartitionChoicesListing vertices partition⟩)
        ⟨allMarkedPartitionChoicesListing vertices h⟩
    _ = _ := congrArg (fun weight => ((pointedPartitionListing vertices h).elements.map weight).sum)
      (funext (marked_partition_choices_count vertices))

end ReducibleFlow.Formal

