module
public import FiniteWeightedTableSupport
public import LayerRefinedProductionCycleTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_cycle_class_child_support (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh) pickedReturn summary) :
    ∀ entry, entry ∈ layerRefinedProductionClassChildTable cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal summary guard → entry.fst.val.fst.olderCones first = false := by
  intro entry member
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
  exact layer_refined_cache_cycle_next_older_false focus cache valid.plain first next edge back older
    chosen fresh row.val.fst.fst pickedReturn

theorem layer_refined_cycle_incoming_child_support [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn) :
    ∀ entry, entry ∈ layerRefinedProductionIncomingChildTable cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal → entry.fst.val.fst.olderCones first = false := by
  dsimp only [layerRefinedProductionIncomingChildTable]
  apply weighted_table_bind_preserves_key_property (J := LayerRefinedProductionDescendingChild cones focus ownerWidth cache)
    (property := fun child => child.val.fst.olderCones first = false)
  intro source
  exact layer_refined_cycle_class_child_support cones focus ownerWidth cache valid first next edge back older
    chosen fresh pickedReturn legal source.val.fst _

theorem layer_refined_cycle_record_child_support [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache)) :
    ∀ entry, entry ∈ layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record →
      entry.fst.val.fst.olderCones first = false := by
  dsimp only [layerRefinedProductionRecordChildTable]
  split
  · intro entry member
    obtain rfl := List.mem_singleton.mp member
    exact layer_refined_cache_cycle_next_older_false focus cache valid.plain first next edge back older
      record.val.fst.fst record.val.snd.val [] record.val.fst.snd
  · letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
    unfold layerRefinedProductionCompactIncomingChildTable
    apply weighted_table_compact_preserves_key_property (K := LayerRefinedProductionDescendingChild cones focus ownerWidth cache)
      (property := fun child => child.val.fst.olderCones first = false)
    exact layer_refined_cycle_incoming_child_support cones focus ownerWidth cache valid first next edge back older
      record.val.fst.fst record.val.snd.val record.val.fst.snd
      (layer_plain_cache_record_legal cones focus (layerRefinedProductionCachePlain cache) record)

/-- Every ACTUAL compiled request, including any signed coefficient,
retains the cycle mask after native coalescing and zero removal. -/
theorem layer_refined_cycle_pruned_child_support [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first) (older : cache.olderCones first = false) :
    ∀ entry, entry ∈ layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid →
      entry.fst.val.fst.olderCones first = false := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionPrunedChildTable
  apply weighted_table_compact_preserves_key_property (K := LayerRefinedProductionDescendingChild cones focus ownerWidth cache)
    (property := fun child => child.val.fst.olderCones first = false)
  unfold layerRefinedProductionPrunedRawChildTable
  apply weighted_table_bind_preserves_key_property (J := LayerRefinedProductionDescendingChild cones focus ownerWidth cache)
    (property := fun child => child.val.fst.olderCones first = false)
  intro record
  split
  · exact layer_refined_cycle_record_child_support cones focus ownerWidth cache valid first next edge back older record
  · intro entry member; cases member

end ReducibleFlow.Formal

