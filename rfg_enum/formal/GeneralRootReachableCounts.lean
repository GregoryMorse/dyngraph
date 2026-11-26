module
public import GeneralRootReachableBijection
public import TaggedPredicateCounting

@[expose] public section

/-! Whole graph cardinalities for unrestricted root-reachable fibers.
Every loopless digraph contributes exactly once to its actual reachable set. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def generalLooplessFreeBitsJoin
    (bits : GeneralRootFreeEdge (fun _ : V => False) → Prop) : GeneralLooplessGraph V := by
  classical
  exact ⟨fun a b => if different : a ≠ b then bits ⟨(a, b), fun empty => empty, different⟩ else False,
    fun v => by
      change ¬ (if different : v ≠ v then bits ⟨(v, v), fun empty => empty, different⟩ else False)
      rw [dite_eq_right (fun different => different rfl)]
      exact False.elim⟩

def generalLooplessFreeBitsSplit (graph : GeneralLooplessGraph V) : GeneralRootFreeEdge (fun _ : V => False) → Prop :=
  fun pair => graph.val pair.val.fst pair.val.snd

theorem general_loopless_free_bits_join_split (graph : GeneralLooplessGraph V) :
    generalLooplessFreeBitsJoin (generalLooplessFreeBitsSplit graph) = graph := by
  classical
  apply Subtype.ext
  funext a b
  change (if different : a ≠ b then graph.val a b else False) = graph.val a b
  by_cases different : a ≠ b
  · rw [dite_eq_left different]
  · rw [dite_eq_right different]
    apply propext
    exact ⟨False.elim, fun edge => graph.property a ((Classical.byContradiction different).symm ▸ edge)⟩

theorem general_loopless_free_bits_split_join (bits : GeneralRootFreeEdge (fun _ : V => False) → Prop) :
    generalLooplessFreeBitsSplit (generalLooplessFreeBitsJoin bits) = bits := by
  classical
  funext pair
  change (if different : pair.val.fst ≠ pair.val.snd then
    bits ⟨(pair.val.fst, pair.val.snd), fun empty => empty, different⟩ else False) = bits pair
  rw [dite_eq_left pair.property.2]
  cases pair with
  | mk pair valid => cases pair; rfl

theorem general_loopless_graph_cardinality (vertices : FiniteListing V) :
    finiteCardinality ⟨generalLooplessGraphListing vertices⟩ = 2 ^ (vertices.elements.length * (vertices.elements.length - 1)) := by
  rw [cardinality_bijection _ ⟨generalRootFreeBitsListing vertices (fun _ => False)⟩
    generalLooplessFreeBitsSplit generalLooplessFreeBitsJoin
    general_loopless_free_bits_join_split general_loopless_free_bits_split_join, general_root_free_bits_count]
  change 2 ^ ((allowedLoopListing vertices (fun _ => False)).elements.length * (vertices.elements.length - 1)) = _
  rw [allowed_none_length]

noncomputable def generalRootReachableFiberListing (vertices : FiniteListing V) (h : V) (selected : V → Prop) :
    FiniteListing (GeneralRootReachableFiber h selected) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def generalRootReachableDataListing (vertices : FiniteListing V) (h : V)
    (selected : V → Prop) (rootSelected : selected h) : FiniteListing (GeneralRootReachableData h selected rootSelected) :=
  productListing (generalRootedCfgListing (subtypeListing vertices selected) ⟨h, rootSelected⟩)
    (generalRootFreeBitsListing vertices selected)

theorem general_root_reachable_fiber_count (vertices : FiniteListing V) (h : V)
    (selected : V → Prop) (rootSelected : selected h) :
    finiteCardinality ⟨generalRootReachableFiberListing vertices h selected⟩ =
      finiteCardinality ⟨generalRootedCfgListing (subtypeListing vertices selected) ⟨h, rootSelected⟩⟩ *
        2 ^ ((subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1)) := by
  rw [cardinality_bijection _ ⟨generalRootReachableDataListing vertices h selected rootSelected⟩
    (generalRootReachableSplit rootSelected) generalRootReachableJoin
    (general_root_reachable_join_split rootSelected) general_root_reachable_split_join,
    cardinality_product ⟨generalRootedCfgListing (subtypeListing vertices selected) ⟨h, rootSelected⟩⟩
      ⟨generalRootFreeBitsListing vertices selected⟩, general_root_free_bits_count]

def GeneralRootContainingSubset (h : V) := {selected : V → Prop // selected h}

noncomputable def generalRootContainingSubsetListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (GeneralRootContainingSubset h) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

def generalRootReachableTag (h : V) (graph : GeneralLooplessGraph V) : GeneralRootContainingSubset h :=
  ⟨Reach graph.val h, Reach.refl⟩

def generalRootReachableTagFiberSplit (h : V) (selected : GeneralRootContainingSubset h)
    (data : TagFiber (generalRootReachableTag h) selected) : GeneralRootReachableFiber h selected.val :=
  ⟨data.val.val, data.val.property, fun v => Iff.of_eq (congrFun (congrArg Subtype.val data.property) v)⟩

def generalRootReachableTagFiberJoin (h : V) (selected : GeneralRootContainingSubset h)
    (graph : GeneralRootReachableFiber h selected.val) : TagFiber (generalRootReachableTag h) selected :=
  ⟨⟨graph.val, graph.property.1⟩, Subtype.ext (funext (fun v => propext (graph.property.2 v)))⟩

theorem general_root_reachable_tag_fiber_join_split (h : V) (selected : GeneralRootContainingSubset h)
    (data : TagFiber (generalRootReachableTag h) selected) :
    generalRootReachableTagFiberJoin h selected (generalRootReachableTagFiberSplit h selected data) = data :=
  Subtype.ext (Subtype.ext rfl)

theorem general_root_reachable_tag_fiber_split_join (h : V) (selected : GeneralRootContainingSubset h)
    (graph : GeneralRootReachableFiber h selected.val) :
    generalRootReachableTagFiberSplit h selected (generalRootReachableTagFiberJoin h selected graph) = graph := Subtype.ext rfl

theorem general_root_reachable_whole_subset_sum (vertices : FiniteListing V) (h : V) :
    2 ^ (vertices.elements.length * (vertices.elements.length - 1)) =
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        finiteCardinality ⟨generalRootedCfgListing (subtypeListing vertices selected.val) ⟨h, selected.property⟩⟩ *
          2 ^ ((subtypeListing vertices (fun v => ¬ selected.val v)).elements.length * (vertices.elements.length - 1)))).sum := by
  have whole := general_loopless_graph_cardinality vertices
  rw [cardinality_from_listing _ (generalLooplessGraphListing vertices)] at whole
  have summed := tag_fiber_size_sum (generalLooplessGraphListing vertices)
    (generalRootContainingSubsetListing vertices h) (generalRootReachableTag h)
  refine whole.symm.trans (summed.symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have fiber := cardinality_bijection
    ⟨tagFiberListing (generalLooplessGraphListing vertices) (generalRootReachableTag h) selected⟩
    ⟨generalRootReachableFiberListing vertices h selected.val⟩
    (generalRootReachableTagFiberSplit h selected) (generalRootReachableTagFiberJoin h selected)
    (general_root_reachable_tag_fiber_join_split h selected) (general_root_reachable_tag_fiber_split_join h selected)
  rw [cardinality_from_listing _ (tagFiberListing (generalLooplessGraphListing vertices) (generalRootReachableTag h) selected)] at fiber
  exact fiber.trans (general_root_reachable_fiber_count vertices h selected.val selected.property)

end ReducibleFlow.Formal

