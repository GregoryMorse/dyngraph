module
public import LayerPrefixSieve
public import DAGLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def LayerPrefixConeNode (plan : LayerPrefixPlan C F) : Option (LayerPlacedNode plan) → Prop
  | some node => match node.val with
    | .inl _ => True
    | .inr _ => False
  | none => False

theorem layer_prefix_graph_acyclic (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan) :
    Acyclic graph.val := by
  have monotone : ∀ {a b}, Reach graph.val a b →
      layerPrefixVertexRank plan a ≤ layerPrefixVertexRank plan b := by
    intro a b path
    induction path with
    | refl => exact Nat.le_refl _
    | @tail p q _ edge ih =>
      have strict := layer_prefix_edge_strict_rank plan graph p q edge
      omega
  intro a b edge back
  have strict := layer_prefix_edge_strict_rank plan graph a b edge
  have reverse := monotone back
  omega

theorem layer_good_prefix_graph_flow (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (good : LayerPrefixGraphGood plan graph.val) : Flow graph.val none := by
  have placed : ∀ n, ∀ target : LayerPlacedNode plan, plan.position target.val = n →
      Reach graph.val none (some target) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro target depth
      by_cases first : plan.position target.val = 1
      · have only := good target
        rw [if_pos first] at only
        exact reach_edge ((only none).mpr rfl)
      · have targetConditions := good target
        rw [if_neg first] at targetConditions
        obtain ⟨source, previous, edge⟩ := targetConditions.1
        have earlier : plan.position source.val < n := by omega
        exact Reach.tail (ih (plan.position source.val) earlier source rfl) edge
  intro target
  cases target with
  | none => exact Reach.refl
  | some target => exact placed (plan.position target.val) target rfl

theorem layer_good_prefix_no_single_cone (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (good : LayerPrefixGraphGood plan graph.val) :
    NoConeSingletonPredecessor graph.val (LayerPrefixConeNode plan) := by
  intro source cone target ⟨edge, only⟩
  cases source with
  | none => exact cone
  | some source =>
    rcases source with ⟨node, active⟩
    cases node with
    | inr f => exact cone
    | inl c =>
      cases target with
      | none => exact graph.property.1 _ edge
      | some target =>
        by_cases first : plan.position target.val = 1
        · have rootOnly := good target
          rw [if_pos first] at rootOnly
          have impossible := (rootOnly (some ⟨.inl c, active⟩)).mp edge
          cases impossible
        · have targetConditions := good target
          rw [if_neg first] at targetConditions
          exact targetConditions.2 ⟨c, active, edge, only⟩

theorem layer_good_prefix_cone_coverage (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (good : LayerPrefixGraphGood plan graph.val) :
    ConeAvoidCoverage graph.val none (LayerPrefixConeNode plan) := by
  let vertices := optionListing (layerPlacedNodeListing cones frees plan)
  exact (dag_cone_coverage_iff vertices.elements vertices.complete (layer_prefix_graph_acyclic plan graph)).mpr
    ⟨layer_good_prefix_graph_flow plan graph good, layer_good_prefix_no_single_cone plan graph good⟩

theorem layer_prefix_walk_rank_bound (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    {a b : Option (LayerPlacedNode plan)} {xs : List (Option (LayerPlacedNode plan))}
    (walk : Walk graph.val a xs b) :
    layerPrefixVertexRank plan a + xs.length ≤ layerPrefixVertexRank plan b := by
  induction walk with
  | nil => simp
  | @cons a c b xs edge _ ih =>
    have strict := layer_prefix_edge_strict_rank plan graph a c edge
    simp only [List.length_cons]
    omega

theorem layer_good_prefix_rank_attained (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (good : LayerPrefixGraphGood plan graph.val) (target : Option (LayerPlacedNode plan)) :
    ∃ xs, Path graph.val none xs target ∧ xs.length = layerPrefixVertexRank plan target := by
  have placed : ∀ n, ∀ target : LayerPlacedNode plan, plan.position target.val = n →
      ∃ xs, Path graph.val none xs (some target) ∧ xs.length = plan.position target.val := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro target depth
      by_cases first : plan.position target.val = 1
      · have only := good target
        rw [if_pos first] at only
        refine ⟨[none], ?_, by simp only [List.length_singleton]; exact first.symm⟩
        apply acyclic_walk_is_path (layer_prefix_graph_acyclic plan graph)
        exact Walk.cons ((only none).mpr rfl) Walk.nil
      · have targetConditions := good target
        rw [if_neg first] at targetConditions
        obtain ⟨source, previous, edge⟩ := targetConditions.1
        have earlier : plan.position source.val < n := by omega
        obtain ⟨xs, path, size⟩ := ih (plan.position source.val) earlier source rfl
        refine ⟨xs ++ [some source], acyclic_walk_is_path (layer_prefix_graph_acyclic plan graph)
          (walk_append (path_to_walk path) (Walk.cons edge Walk.nil)), ?_⟩
        simp only [List.length_append, List.length_singleton, size]
        exact previous
  cases target with
  | none => exact ⟨[], Path.nil, rfl⟩
  | some target => exact placed (plan.position target.val) target rfl

/-- The assigned layers are the actual longest-path layers of the
constructed graph, not just an arbitrary topological ordering. -/
theorem layer_good_prefix_longest_rank (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (good : LayerPrefixGraphGood plan graph.val) :
    layerPrefixVertexRank plan = DAGDepth (optionListing (layerPlacedNodeListing cones frees plan))
      (layer_prefix_graph_acyclic plan graph) := by
  apply dag_longest_path_rank_unique _ (layer_prefix_graph_acyclic plan graph)
    (layer_good_prefix_graph_flow plan graph good) (layerPrefixVertexRank plan)
  · intro target xs path
    simpa only [layerPrefixVertexRank, Nat.zero_add] using
      layer_prefix_walk_rank_bound plan graph (path_to_walk path)
  · exact layer_good_prefix_rank_attained plan graph good

end ReducibleFlow.Formal

