module
public import RegionAssemblyBinaryCodes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev FreeRegionPoolData (P : Type p) (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionPoolAssembly P partition)

abbrev RegionPoolBinaryEnvelope (P : Type p) (V : Type u) :=
  (V → V → Prop) × ((V → V → Prop) × ((V → V → Prop) × (P → V → Prop)))

def regionPoolBinaryCode {h : V} (data : FreeRegionPoolData P V h) : RegionPoolBinaryEnvelope P V :=
  (pointedOwnerEdgeCode data.fst,
    regionEdgeCode data.fst data.snd.fst,
    partitionHeaderEdgeCode data.fst data.snd.snd.fst.val,
    partitionFeederCode data.fst data.snd.snd.snd)

theorem region_pool_binary_code_injective {h : V} (first second : FreeRegionPoolData P V h)
    (same : regionPoolBinaryCode first = regionPoolBinaryCode second) : first = second := by
  obtain ⟨firstPartition, firstRegions, firstGraph, firstFeeds⟩ := first
  obtain ⟨secondPartition, secondRegions, secondGraph, secondFeeds⟩ := second
  have owners := congrArg Prod.fst same
  have samePartition := pointed_owner_edge_code_injective firstPartition secondPartition owners
  subst secondPartition
  have regions := congrArg (fun code : RegionPoolBinaryEnvelope P V => code.2.1) same
  have sameRegions := region_edge_code_injective firstPartition firstRegions secondRegions regions
  subst secondRegions
  have edges := congrArg (fun code : RegionPoolBinaryEnvelope P V => code.2.2.1) same
  have sameEdges := partition_header_edge_code_injective firstPartition firstGraph.val secondGraph.val edges
  have sameGraphs : firstGraph = secondGraph := Subtype.ext sameEdges
  subst secondGraph
  have feeds := congrArg (fun code : RegionPoolBinaryEnvelope P V => code.2.2.2) same
  have sameFeeds := partition_feeder_code_injective firstPartition firstFeeds secondFeeds feeds
  subst secondFeeds
  rfl

noncomputable def freeRegionPoolDataListing (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) :
    FiniteListing (FreeRegionPoolData P V h) :=
  sigmaListing (pointedPartitionListing vertices h) (partitionPoolAssemblyListing pools vertices)

noncomputable def regionPoolBinaryEnvelopeListing (pools : FiniteListing P) (vertices : FiniteListing V) :
    FiniteListing (RegionPoolBinaryEnvelope P V) :=
  productListing (headerCrossListing vertices vertices)
    (productListing (headerCrossListing vertices vertices)
      (productListing (headerCrossListing vertices vertices) (headerCrossListing pools vertices)))

theorem region_pool_binary_envelope_count (pools : FiniteListing P) (vertices : FiniteListing V) :
    finiteCardinality ⟨regionPoolBinaryEnvelopeListing pools vertices⟩ =
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + pools.elements.length * vertices.elements.length) := by
  rw [cardinality_product ⟨headerCrossListing vertices vertices⟩
    ⟨productListing (headerCrossListing vertices vertices)
      (productListing (headerCrossListing vertices vertices) (headerCrossListing pools vertices))⟩,
    cardinality_product ⟨headerCrossListing vertices vertices⟩
      ⟨productListing (headerCrossListing vertices vertices) (headerCrossListing pools vertices)⟩,
    cardinality_product ⟨headerCrossListing vertices vertices⟩ ⟨headerCrossListing pools vertices⟩]
  simp only [header_cross_predicate_count vertices vertices, header_cross_predicate_count pools vertices,
    ← Nat.pow_add]
  apply congrArg (fun exponent => 2 ^ exponent)
  omega

theorem free_region_pool_data_count_bound (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨freeRegionPoolDataListing pools vertices h⟩ ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + pools.elements.length * vertices.elements.length) := by
  have encoded := cardinality_injection ⟨freeRegionPoolDataListing pools vertices h⟩
    ⟨regionPoolBinaryEnvelopeListing pools vertices⟩ regionPoolBinaryCode region_pool_binary_code_injective
  rw [region_pool_binary_envelope_count] at encoded
  exact encoded

end ReducibleFlow.Formal

