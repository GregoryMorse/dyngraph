module
public import GeneralEntryExitReachableBijection

@[expose] public section

/-! Every original exit-coreachable graph belongs to exactly one actual
entry-reached fiber. Entire fiber products are counted, with both endpoints. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def GeneralEntryExitSubset (h t : V) := {selected : V → Prop // selected h ∧ selected t}

noncomputable def generalEntryExitSubsetListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (GeneralEntryExitSubset h t) := subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def generalEntryExitReachableFiberListing (vertices : FiniteListing V)
    (h t : V) (selected : V → Prop) : FiniteListing (GeneralEntryExitReachableFiber h t selected) :=
  subtypeListing (generalCoreachableCfgListing vertices t) _

noncomputable def generalEntryExitReachableDataListing (vertices : FiniteListing V)
    (h t : V) (selected : V → Prop) (entrySelected : selected h) (exitSelected : selected t) :
    FiniteListing (GeneralEntryExitReachableData h t selected entrySelected exitSelected) :=
  productListing (generalEntryExitCfgListing (subtypeListing vertices selected) ⟨h, entrySelected⟩ ⟨t, exitSelected⟩)
    (generalPooledCoCfgListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v)))

theorem general_entry_exit_reachable_fiber_count (vertices : FiniteListing V)
    (h t : V) (selected : V → Prop) (entrySelected : selected h) (exitSelected : selected t) :
    finiteCardinality ⟨generalEntryExitReachableFiberListing vertices h t selected⟩ =
      finiteCardinality ⟨generalEntryExitCfgListing (subtypeListing vertices selected) ⟨h, entrySelected⟩ ⟨t, exitSelected⟩⟩ *
        GeneralPooledCfgNumber (subtypeListing vertices selected).elements.length
          (subtypeListing vertices (fun v => ¬ selected v)).elements.length := by
  rw [cardinality_bijection _ ⟨generalEntryExitReachableDataListing vertices h t selected entrySelected exitSelected⟩
    (generalEntryExitReachableSplit entrySelected exitSelected) generalEntryExitReachableJoin
    (general_entry_exit_reachable_join_split entrySelected exitSelected) general_entry_exit_reachable_split_join,
    cardinality_product ⟨generalEntryExitCfgListing (subtypeListing vertices selected) ⟨h, entrySelected⟩ ⟨t, exitSelected⟩⟩
      ⟨generalPooledCoCfgListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v))⟩,
    general_pooled_co_cfg_count (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v))]

def generalEntryExitReachableTag (h : V) {t : V} (graph : GeneralCoreachableCfg V t) : GeneralEntryExitSubset h t :=
  ⟨Reach graph.val h, Reach.refl, graph.property.2 h⟩

def generalEntryExitTagFiberSplit (h t : V) (selected : GeneralEntryExitSubset h t)
    (data : TagFiber (generalEntryExitReachableTag h (t := t)) selected) : GeneralEntryExitReachableFiber h t selected.val :=
  ⟨data.val, fun v => Iff.of_eq (congrFun (congrArg Subtype.val data.property) v)⟩

def generalEntryExitTagFiberJoin (h t : V) (selected : GeneralEntryExitSubset h t)
    (graph : GeneralEntryExitReachableFiber h t selected.val) : TagFiber (generalEntryExitReachableTag h (t := t)) selected :=
  ⟨graph.val, Subtype.ext (funext (fun v => propext (graph.property v)))⟩

theorem general_entry_exit_tag_fiber_join_split (h t : V) (selected : GeneralEntryExitSubset h t)
    (data : TagFiber (generalEntryExitReachableTag h (t := t)) selected) :
    generalEntryExitTagFiberJoin h t selected (generalEntryExitTagFiberSplit h t selected data) = data := Subtype.ext rfl

theorem general_entry_exit_tag_fiber_split_join (h t : V) (selected : GeneralEntryExitSubset h t)
    (graph : GeneralEntryExitReachableFiber h t selected.val) :
    generalEntryExitTagFiberSplit h t selected (generalEntryExitTagFiberJoin h t selected graph) = graph := Subtype.ext rfl

theorem general_entry_exit_whole_subset_sum (vertices : FiniteListing V) (h t : V) :
    GeneralRootedCfgNumber vertices.elements.length =
      ((generalEntryExitSubsetListing vertices h t).elements.map (fun selected =>
        finiteCardinality ⟨generalEntryExitCfgListing (subtypeListing vertices selected.val)
          ⟨h, selected.property.1⟩ ⟨t, selected.property.2⟩⟩ *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length)).sum := by
  have whole := general_coreachable_cfg_count vertices t
  rw [cardinality_from_listing _ (generalCoreachableCfgListing vertices t)] at whole
  have summed := tag_fiber_size_sum (generalCoreachableCfgListing vertices t)
    (generalEntryExitSubsetListing vertices h t) (generalEntryExitReachableTag h)
  refine whole.symm.trans (summed.symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have fiber := cardinality_bijection
    ⟨tagFiberListing (generalCoreachableCfgListing vertices t) (generalEntryExitReachableTag h) selected⟩
    ⟨generalEntryExitReachableFiberListing vertices h t selected.val⟩
    (generalEntryExitTagFiberSplit h t selected) (generalEntryExitTagFiberJoin h t selected)
    (general_entry_exit_tag_fiber_join_split h t selected) (general_entry_exit_tag_fiber_split_join h t selected)
  rw [cardinality_from_listing _ (tagFiberListing (generalCoreachableCfgListing vertices t)
    (generalEntryExitReachableTag h) selected)] at fiber
  exact fiber.trans (general_entry_exit_reachable_fiber_count vertices h t selected.val selected.property.1 selected.property.2)

end ReducibleFlow.Formal

