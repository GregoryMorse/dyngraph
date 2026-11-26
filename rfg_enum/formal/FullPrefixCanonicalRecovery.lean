module
public import FullPrefixAssemblyRecovery
public import DAGDepthRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- The complete prefix carries the canonical ranks of its recovered
assembly. A different finite vertex listing cannot alter those ranks. -/
theorem full_prefix_assembly_canonical_position (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) (good : LayerPrefixGraphGood plan graph.val)
    (allowed : C → Prop) (portals : ∀ c, ¬ allowed c → ∃ a, plan.focus a = some c)
    (v : Sum C F) :
    (levelAssemblyCanonicalPlan cones frees allowed plan.ret
      (fullPrefixLevelAssembly cones frees plan placed graph good allowed portals)).position v =
        plan.position v := by
  let assembly := fullPrefixLevelAssembly cones frees plan placed graph good allowed portals
  have natural := dag_depth_relabel (optionListing (layerPlacedNodeListing cones frees plan))
    (optionListing (sumListing cones frees)) (layer_prefix_graph_acyclic plan graph)
    (level_assembly_fed_acyclic allowed plan.ret assembly) (fullPrefixAssemblyGraphIso plan placed graph)
    (some ⟨v, placed v⟩)
  change levelAssemblyCanonicalRank cones frees allowed plan.ret assembly (some v) =
    DAGDepth (optionListing (layerPlacedNodeListing cones frees plan))
      (layer_prefix_graph_acyclic plan graph) (some ⟨v, placed v⟩) at natural
  rw [← layer_good_prefix_longest_rank cones frees plan graph good] at natural
  exact natural

theorem layer_prefix_plan_ext {first second : LayerPrefixPlan C F}
    (focus : first.focus = second.focus) (position : first.position = second.position)
    (depth : first.depth = second.depth) (ret : first.ret = second.ret) : first = second := by
  cases first
  cases second
  cases focus
  cases position
  cases depth
  cases ret
  rfl

/-- Once the uniform finite depth cap is fixed, recovery returns the
entire prefix plan, not merely an isomorphic or reordered layering. -/
theorem full_prefix_assembly_canonical_plan_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) (good : LayerPrefixGraphGood plan graph.val)
    (allowed : C → Prop) (portals : ∀ c, ¬ allowed c → ∃ a, plan.focus a = some c)
    (depth : plan.depth = (optionListing (sumListing cones frees)).elements.length) :
    levelAssemblyCanonicalPlan cones frees allowed plan.ret
      (fullPrefixLevelAssembly cones frees plan placed graph good allowed portals) = plan := by
  apply layer_prefix_plan_ext
  · rfl
  · funext v
    exact full_prefix_assembly_canonical_position cones frees plan placed graph good allowed portals v
  · exact depth.symm
  · rfl

end ReducibleFlow.Formal

