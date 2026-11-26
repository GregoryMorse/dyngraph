module
public import RegionAssemblyPopulationBounds
public import FixedMarkedSinkPoolCounting
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p w
variable {V : Type u} {P : Type p}

theorem forget_marked_sink_pool_graph_injective {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop)
    (first second : MarkedSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition) marked)
    (same : forgetMarkedSinkPoolGraph first = forgetMarkedSinkPoolGraph second) : first = second := by
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst same)
  · exact congrArg (fun graph : PoolHeaderGraph P (regionAssemblyHeaderOwner partition) => graph.snd) same

def fixedReachableMarkedAssemblyFreeCode (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat)
    (data : FixedReachableMarkedSinkPoolRegionAssembly P vertices h marked k) : FreeRegionPoolData P V h :=
  ⟨data.fst.val.val, data.snd.fst, forgetMarkedSinkPoolGraph data.snd.snd.val⟩

theorem fixed_reachable_marked_assembly_free_code_injective
    (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat)
    (first second : FixedReachableMarkedSinkPoolRegionAssembly P vertices h marked k)
    (same : fixedReachableMarkedAssemblyFreeCode vertices h marked k first =
      fixedReachableMarkedAssemblyFreeCode vertices h marked k second) : first = second := by
  obtain ⟨⟨⟨firstPartition, firstColor⟩, firstBound⟩, firstRegions, firstGraph⟩ := first
  obtain ⟨⟨⟨secondPartition, secondColor⟩, secondBound⟩, secondRegions, secondGraph⟩ := second
  have samePartition : firstPartition = secondPartition := (Sigma.mk.inj same).1
  subst secondPartition
  have contents := eq_of_heq (Sigma.mk.inj same).2
  have sameRegions := congrArg Prod.fst contents
  dsimp only at sameRegions
  have samePool := congrArg Prod.snd contents
  have sameGraphs : firstGraph = secondGraph := Subtype.ext
    (forget_marked_sink_pool_graph_injective firstPartition (fun root => marked root.val) _ _ samePool)
  subst secondRegions
  subst secondGraph
  rfl

theorem fixed_reachable_marked_assembly_population_bound (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat) :
    finiteCardinality ⟨fixedReachableMarkedSinkPoolAssemblyListing pools vertices h marked k⟩ ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + pools.elements.length * vertices.elements.length) := by
  have inject := cardinality_injection ⟨fixedReachableMarkedSinkPoolAssemblyListing pools vertices h marked k⟩
    ⟨freeRegionPoolDataListing pools vertices h⟩ (fixedReachableMarkedAssemblyFreeCode vertices h marked k)
    (fixed_reachable_marked_assembly_free_code_injective vertices h marked k)
  exact Nat.le_trans inject (free_region_pool_data_count_bound pools vertices h)

theorem alternating_sign_nat_abs (n : Nat) : (AlternatingSign n).natAbs = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have recurrence : AlternatingSign (n + 1) = AlternatingSign n * (-1) := by
      simp only [AlternatingSign, Int.pow_succ]
    rw [recurrence, Int.natAbs_mul, ih]
    rfl

theorem unit_weight_signed_sum_bound {A : Type w} (labels : List A) (weight : A → Int)
    (unit : ∀ value, value ∈ labels → (weight value).natAbs = 1) :
    ((labels.map weight).sum).natAbs ≤ labels.length := by
  induction labels with
  | nil => exact Nat.le_refl 0
  | cons first rest ih =>
    have tail := ih (fun value member => unit value (List.mem_cons.mpr (Or.inr member)))
    have triangle := Int.natAbs_add_le (weight first) ((rest.map weight).sum)
    rw [unit first List.mem_cons_self] at triangle
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem fixed_reachable_marked_assembly_signed_bound (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat) :
    (fixedReachableMarkedSinkPoolAssemblyCount pools vertices h marked k).natAbs ≤
      2 ^ (3 * (vertices.elements.length * vertices.elements.length) + pools.elements.length * vertices.elements.length) := by
  have signed := unit_weight_signed_sum_bound (fixedReachableMarkedSinkPoolAssemblyListing pools vertices h marked k).elements
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val marked)
    (by intro assembly _; exact alternating_sign_nat_abs _)
  have population := fixed_reachable_marked_assembly_population_bound pools vertices h marked k
  rw [cardinality_from_listing _ (fixedReachableMarkedSinkPoolAssemblyListing pools vertices h marked k)] at population
  exact Nat.le_trans signed population

end ReducibleFlow.Formal

