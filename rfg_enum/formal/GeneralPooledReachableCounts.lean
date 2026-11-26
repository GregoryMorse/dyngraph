module
public import GeneralPooledReachableBijection

@[expose] public section

/-! Every graph-and-feed matrix belongs to exactly one actual reachable-set
fiber, including the empty fiber. All internal and free coordinates are counted. -/
namespace ReducibleFlow.Formal

universe p u
variable {P : Type p} {V : Type u}

noncomputable def generalPooledReachableFiberListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (GeneralPooledReachableFiber P selected) :=
  subtypeListing (generalPooledGraphListing pools vertices) _

noncomputable def generalPooledReachableDataListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (GeneralPooledReachableData P selected) :=
  productListing (generalPooledCfgListing pools (subtypeListing vertices selected))
    (generalRootFreeBitsListing vertices selected)

theorem general_pooled_reachable_fiber_count (pools : FiniteListing P)
    (vertices : FiniteListing V) (selected : V → Prop) :
    finiteCardinality ⟨generalPooledReachableFiberListing pools vertices selected⟩ =
      finiteCardinality ⟨generalPooledCfgListing pools (subtypeListing vertices selected)⟩ *
        2 ^ ((subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1)) := by
  rw [cardinality_bijection _ ⟨generalPooledReachableDataListing pools vertices selected⟩
    generalPooledReachableSplit generalPooledReachableJoin
    general_pooled_reachable_join_split general_pooled_reachable_split_join,
    cardinality_product ⟨generalPooledCfgListing pools (subtypeListing vertices selected)⟩
      ⟨generalRootFreeBitsListing vertices selected⟩, general_root_free_bits_count vertices selected]

def generalPooledReachableTag (graph : GeneralPooledGraph P V) : V → Prop :=
  PoolReached graph.fst.val graph.snd

def generalPooledReachableTagFiberSplit (selected : V → Prop)
    (data : TagFiber (generalPooledReachableTag (P := P)) selected) : GeneralPooledReachableFiber P selected :=
  ⟨data.val, fun v => Iff.of_eq (congrFun data.property v)⟩

def generalPooledReachableTagFiberJoin (selected : V → Prop)
    (graph : GeneralPooledReachableFiber P selected) : TagFiber (generalPooledReachableTag (P := P)) selected :=
  ⟨graph.val, funext (fun v => propext (graph.property v))⟩

theorem general_pooled_reachable_tag_fiber_join_split (selected : V → Prop)
    (data : TagFiber (generalPooledReachableTag (P := P)) selected) :
    generalPooledReachableTagFiberJoin selected (generalPooledReachableTagFiberSplit selected data) = data :=
  Subtype.ext rfl

theorem general_pooled_reachable_tag_fiber_split_join (selected : V → Prop)
    (graph : GeneralPooledReachableFiber P selected) :
    generalPooledReachableTagFiberSplit selected (generalPooledReachableTagFiberJoin selected graph) = graph :=
  Subtype.ext rfl

theorem general_pooled_reachable_whole_subset_sum (pools : FiniteListing P) (vertices : FiniteListing V) :
    2 ^ (vertices.elements.length * (vertices.elements.length + pools.elements.length - 1)) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        finiteCardinality ⟨generalPooledCfgListing pools (subtypeListing vertices selected)⟩ *
          2 ^ ((subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1)))).sum := by
  have whole := general_pooled_graph_cardinality pools vertices
  rw [cardinality_from_listing _ (generalPooledGraphListing pools vertices)] at whole
  have summed := tag_fiber_size_sum (generalPooledGraphListing pools vertices)
    (predicateListing vertices.elements vertices.complete) generalPooledReachableTag
  refine whole.symm.trans (summed.symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have fiber := cardinality_bijection
    ⟨tagFiberListing (generalPooledGraphListing pools vertices) generalPooledReachableTag selected⟩
    ⟨generalPooledReachableFiberListing pools vertices selected⟩
    (generalPooledReachableTagFiberSplit selected) (generalPooledReachableTagFiberJoin selected)
    (general_pooled_reachable_tag_fiber_join_split selected) (general_pooled_reachable_tag_fiber_split_join selected)
  rw [cardinality_from_listing _
    (tagFiberListing (generalPooledGraphListing pools vertices) generalPooledReachableTag selected)] at fiber
  exact fiber.trans (general_pooled_reachable_fiber_count pools vertices selected)

end ReducibleFlow.Formal

