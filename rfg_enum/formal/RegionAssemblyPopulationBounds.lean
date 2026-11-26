module
public import RegionPoolBinaryEnvelope

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

def regionBlockLayerFreeCode (vertices : FiniteListing V) (h : V) (k : Nat)
    (data : RegionBlockLayer vertices h k) : FreeRegionPoolData Unit V h :=
  ⟨data.fst.val, data.snd, emptyAcyclicHeaderGraph (regionAssemblyHeaderOwner data.fst.val), fun _ _ => False⟩

theorem region_block_layer_free_code_injective (vertices : FiniteListing V) (h : V) (k : Nat)
    (first second : RegionBlockLayer vertices h k)
    (same : regionBlockLayerFreeCode vertices h k first = regionBlockLayerFreeCode vertices h k second) : first = second := by
  obtain ⟨⟨firstPartition, firstBound⟩, firstRegions⟩ := first
  obtain ⟨⟨secondPartition, secondBound⟩, secondRegions⟩ := second
  have samePartition : firstPartition = secondPartition := (Sigma.mk.inj same).1
  subst secondPartition
  have contents := eq_of_heq (Sigma.mk.inj same).2
  have sameRegions := congrArg Prod.fst contents
  dsimp only at sameRegions
  subst secondRegions
  rfl

def regionAcyclicAssemblyFreeCode (vertices : FiniteListing V) (h : V) (k : Nat)
    (data : RegionAcyclicAssembly vertices h k) : FreeRegionPoolData Unit V h :=
  ⟨data.fst.val, data.snd.fst, data.snd.snd, fun _ _ => False⟩

theorem region_acyclic_assembly_free_code_injective (vertices : FiniteListing V) (h : V) (k : Nat)
    (first second : RegionAcyclicAssembly vertices h k)
    (same : regionAcyclicAssemblyFreeCode vertices h k first = regionAcyclicAssemblyFreeCode vertices h k second) : first = second := by
  obtain ⟨⟨firstPartition, firstBound⟩, firstRegions, firstGraph⟩ := first
  obtain ⟨⟨secondPartition, secondBound⟩, secondRegions, secondGraph⟩ := second
  have samePartition : firstPartition = secondPartition := (Sigma.mk.inj same).1
  subst secondPartition
  have contents := eq_of_heq (Sigma.mk.inj same).2
  have sameRegions := congrArg Prod.fst contents
  have sameGraphs := congrArg (fun data => data.2.1) contents
  dsimp only at sameRegions sameGraphs
  subst secondRegions
  subst secondGraph
  rfl

def regionReachablePoolAssemblyFreeCode (vertices : FiniteListing V) (h : V) (k : Nat)
    (data : RegionReachablePoolAssembly P vertices h k) : FreeRegionPoolData P V h :=
  ⟨data.fst.val, data.snd.fst, data.snd.snd.val⟩

theorem region_reachable_pool_assembly_free_code_injective (vertices : FiniteListing V) (h : V) (k : Nat)
    (first second : RegionReachablePoolAssembly P vertices h k)
    (same : regionReachablePoolAssemblyFreeCode vertices h k first = regionReachablePoolAssemblyFreeCode vertices h k second) :
    first = second := by
  obtain ⟨⟨firstPartition, firstBound⟩, firstRegions, firstGraph⟩ := first
  obtain ⟨⟨secondPartition, secondBound⟩, secondRegions, secondGraph⟩ := second
  have samePartition : firstPartition = secondPartition := (Sigma.mk.inj same).1
  subst secondPartition
  have contents := eq_of_heq (Sigma.mk.inj same).2
  have sameRegions := congrArg Prod.fst contents
  have sameGraphs : firstGraph = secondGraph := Subtype.ext (congrArg Prod.snd contents)
  dsimp only at sameRegions
  subst secondRegions
  subst secondGraph
  rfl

theorem region_block_layer_population_bound (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionBlockLayerListing vertices h k⟩ ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + vertices.elements.length) := by
  have inject := cardinality_injection ⟨regionBlockLayerListing vertices h k⟩
    ⟨freeRegionPoolDataListing unitListing vertices h⟩ (regionBlockLayerFreeCode vertices h k)
    (region_block_layer_free_code_injective vertices h k)
  have bound := free_region_pool_data_count_bound unitListing vertices h
  simp only [unitListing, List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] at bound
  exact Nat.le_trans inject bound

theorem region_acyclic_assembly_population_bound (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + vertices.elements.length) := by
  have inject := cardinality_injection ⟨regionAcyclicAssemblyListing vertices h k⟩
    ⟨freeRegionPoolDataListing unitListing vertices h⟩ (regionAcyclicAssemblyFreeCode vertices h k)
    (region_acyclic_assembly_free_code_injective vertices h k)
  have bound := free_region_pool_data_count_bound unitListing vertices h
  simp only [unitListing, List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul] at bound
  exact Nat.le_trans inject bound

theorem region_reachable_pool_assembly_population_bound (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + pools.elements.length * vertices.elements.length) := by
  have inject := cardinality_injection ⟨regionReachablePoolAssemblyListing pools vertices h k⟩
    ⟨freeRegionPoolDataListing pools vertices h⟩ (regionReachablePoolAssemblyFreeCode vertices h k)
    (region_reachable_pool_assembly_free_code_injective vertices h k)
  exact Nat.le_trans inject (free_region_pool_data_count_bound pools vertices h)

end ReducibleFlow.Formal

