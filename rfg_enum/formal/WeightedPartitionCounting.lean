module
public import ConeLayerBoundary
public import WeightedRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def partitionBlockCount {h : V} (listing : FiniteListing V)
    (partition : PointedPartition V h) : Nat := (partitionRootListing listing partition).elements.length

noncomputable def partitionLayerWeight {h : V} (listing : FiniteListing V)
    (partition : PointedPartition V h) : Nat :=
  ((partitionRootListing listing partition).elements.map (fun c =>
    finiteCardinality ⟨rootedConeDataListing (partitionFiberListing listing partition c)
      (partitionFiberRoot partition c)⟩)).prod

theorem partition_layer_count {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionConesListing listing partition⟩ = partitionLayerWeight listing partition :=
  cardinality_pi (partitionRootListing listing partition)
    (fun c => ⟨rootedConeDataListing (partitionFiberListing listing partition c) (partitionFiberRoot partition c)⟩)
    (fun c => starRootedCone (partitionFiberRoot partition c)) ⟨partitionConesListing listing partition⟩

noncomputable def selectedPartitionListing (listing : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing {partition : PointedPartition V h // partitionBlockCount listing partition = k} :=
  subtypeListing (pointedPartitionListing listing h) _

def SelectedPartitionCones {h : V} (listing : FiniteListing V) (k : Nat) :=
  Sigma (fun partition : {partition : PointedPartition V h // partitionBlockCount listing partition = k} =>
    ∀ c : PartitionRoot partition.val, RootedConeData (PartitionFiber partition.val c) (partitionFiberRoot partition.val c))

noncomputable def selectedPartitionConesListing (listing : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing (SelectedPartitionCones (h := h) listing k) :=
  sigmaListing (selectedPartitionListing listing h k) (fun partition => partitionConesListing listing partition.val)

def layerToSelectedPartition {h : V} (listing : FiniteListing V) (k : Nat)
    (layer : {layer : ConeLayerData V h // coneLayerRootCount listing layer = k}) :
    SelectedPartitionCones (h := h) listing k := ⟨⟨layer.val.fst, layer.property⟩, layer.val.snd⟩

def selectedPartitionToLayer {h : V} (listing : FiniteListing V) (k : Nat)
    (choices : SelectedPartitionCones (h := h) listing k) :
    {layer : ConeLayerData V h // coneLayerRootCount listing layer = k} :=
  ⟨⟨choices.fst.val, choices.snd⟩, choices.fst.property⟩

theorem selected_partition_layer_selected {h : V} (listing : FiniteListing V) (k : Nat)
    (choices : SelectedPartitionCones (h := h) listing k) :
    layerToSelectedPartition listing k (selectedPartitionToLayer listing k choices) = choices := by
  obtain ⟨⟨partition, blocks⟩, cones⟩ := choices
  rfl

theorem layer_selected_partition_layer {h : V} (listing : FiniteListing V) (k : Nat)
    (layer : {layer : ConeLayerData V h // coneLayerRootCount listing layer = k}) :
    selectedPartitionToLayer listing k (layerToSelectedPartition listing k layer) = layer := by
  obtain ⟨⟨partition, cones⟩, blocks⟩ := layer
  rfl

/-- A block-table entry is a sum of the actual independent block-cone
weights, restricted to partitions with exactly k blocks. -/
theorem cone_layer_block_weighted_count (listing : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing listing h k⟩ =
      ((pointedPartitionListing listing h).elements.map (fun partition =>
        if partitionBlockCount listing partition = k then partitionLayerWeight listing partition else 0)).sum := by
  classical
  calc
    finiteCardinality ⟨coneLayerBlockListing listing h k⟩ =
        finiteCardinality ⟨selectedPartitionConesListing listing h k⟩ :=
      cardinality_bijection _ _ (layerToSelectedPartition listing k) (selectedPartitionToLayer listing k)
        (layer_selected_partition_layer listing k) (selected_partition_layer_selected listing k)
    _ = ((selectedPartitionListing listing h k).elements.map
        (fun partition => finiteCardinality ⟨partitionConesListing listing partition.val⟩)).sum :=
      cardinality_sigma (selectedPartitionListing listing h k)
        (fun partition => ⟨partitionConesListing listing partition.val⟩) ⟨selectedPartitionConesListing listing h k⟩
    _ = ((selectedPartitionListing listing h k).elements.map
        (fun partition => partitionLayerWeight listing partition.val)).sum :=
      congrArg List.sum (List.map_congr_left (fun partition _ => partition_layer_count listing partition.val))
    _ = _ := weighted_subtype_sum (pointedPartitionListing listing h)
      (fun partition => partitionBlockCount listing partition = k) (partitionLayerWeight listing)

end ReducibleFlow.Formal

