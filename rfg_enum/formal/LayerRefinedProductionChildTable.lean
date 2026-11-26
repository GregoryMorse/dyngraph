module
public import LayerRefinedProductionIncomingSupport
public import LayerRefinedProductionCacheKey

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Pure refined child data: the entire canonical degree/shot class
dictionary and all three emitted output-key offsets. -/
def layerRefinedProductionClassTransition (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (outcome : LayerRefinedProductionClassKey) :
    LayerRefinedProductionCacheData C × (Nat × Nat × Bool) :=
  (layerRefinedProductionCacheNext cache chosen fresh outcome.fst pickedReturn,
    (summary.direct, outcome.snd, summary.returnDirect != 0))

/-- Each concrete class entry carries the child owner-domain guard
and the strict placement decrease. These proofs erase in executable code. -/
def layerRefinedProductionClassChild (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary)
    (entry : {entry : LayerRefinedProductionClassKey × Int //
      entry ∈ layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn}) :
    LayerRefinedProductionDescendingChild cones focus ownerWidth cache := by
  have previousBound : summary.previousTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.previousTargets (Nat.le_add_right _ _)
  have olderBound : summary.olderTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.olderTargets (Nat.le_add_right _ _)
  exact ⟨layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary entry.val.fst,
    layer_refined_production_fixed_child_table_valid cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal summary.previousTargets summary.olderTargets
      summary.previousReturn summary.olderReturn previousBound olderBound
      guard.previousReturn guard.olderReturn entry.val entry.property,
    layer_refined_production_cache_next_decreases cones focus cache chosen fresh entry.val.fst.fst
      pickedReturn legal⟩

def layerRefinedProductionClassChildTable (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
    summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn).attach.map
    (fun entry =>
      (layerRefinedProductionClassChild cones focus ownerWidth cache valid chosen fresh pickedReturn
        legal summary guard entry, entry.val.snd))

/-- Attaching erased safety proofs retains every signed class weight
and every observation of the full child cache and key offset. -/
theorem layer_refined_production_class_child_table_observation
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary)
    (observe : (LayerRefinedProductionCacheData C × (Nat × Nat × Bool)) → Int) :
    weightedTableObservation
      (layerRefinedProductionClassChildTable cones focus ownerWidth cache valid chosen fresh
        pickedReturn legal summary guard) (fun child => observe child.val) =
    weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
      (fun outcome => observe (layerRefinedProductionClassTransition cache chosen fresh pickedReturn
        summary outcome)) := by
  let table := layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
    summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn
  have mapped := congrArg (fun entries : List (LayerRefinedProductionClassKey × Int) =>
      (entries.map (fun entry => entry.snd * observe
        (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary entry.fst))).sum)
    (List.attach_map_subtype_val table)
  unfold layerRefinedProductionClassChildTable weightedTableObservation
  rw [List.map_map]
  simpa only [List.map_map, Function.comp_def, layerRefinedProductionClassChild] using mapped

/-- Full noninitial numeric incoming/class dictionary at one legal
selection. Every emitted child is valid and strictly smaller. -/
def layerRefinedProductionIncomingChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  let incoming := layerPlainProductionIncomingTable cones focus (layerRefinedProductionCachePlain cache)
    chosen fresh pickedReturn
  weightedTableBind (incoming.attach.map (fun entry => (entry, entry.val.snd))) (fun entry =>
    layerRefinedProductionClassChildTable cones focus ownerWidth cache valid chosen fresh pickedReturn
      legal entry.val.fst
      (layer_plain_production_incoming_table_guard cones focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn entry.val entry.property))

theorem layer_refined_production_incoming_child_table_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (observe : (LayerRefinedProductionCacheData C × (Nat × Nat × Bool)) → Int) :
    weightedTableObservation
      (layerRefinedProductionIncomingChildTable cones focus ownerWidth cache valid chosen fresh
        pickedReturn legal) (fun child => observe child.val) =
    weightedTableObservation
      (layerPlainProductionIncomingTable cones focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn)
      (fun summary => weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
        (fun outcome => observe (layerRefinedProductionClassTransition cache chosen fresh pickedReturn
          summary outcome))) := by
  let incoming := layerPlainProductionIncomingTable cones focus (layerRefinedProductionCachePlain cache)
    chosen fresh pickedReturn
  unfold layerRefinedProductionIncomingChildTable
  rw [weighted_table_bind_observation]
  unfold weightedTableObservation
  rw [List.map_map]
  have replaced := congrArg List.sum (List.map_congr_left
    (l := incoming.attach) (fun entry _ => congrArg (fun total => entry.val.snd * total)
      (layer_refined_production_class_child_table_observation cones focus ownerWidth cache valid
        chosen fresh pickedReturn legal entry.val.fst
        (layer_plain_production_incoming_table_guard cones focus (layerRefinedProductionCachePlain cache)
          chosen fresh pickedReturn entry.val entry.property) observe)))
  refine replaced.trans ?_
  have mapped := congrArg (fun entries : List (LayerPlainRegimeSummary × Int) =>
    (entries.map (fun entry => entry.snd * weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        entry.fst.previousTargets entry.fst.olderTargets entry.fst.previousReturn entry.fst.olderReturn)
      (fun outcome => observe (layerRefinedProductionClassTransition cache chosen fresh pickedReturn
        entry.fst outcome)))).sum) (List.attach_map_subtype_val incoming)
  simpa only [List.map_map, Function.comp_def, weightedTableObservation] using mapped

/-- Equal complete child-cache/offset pairs are coalesced before
recursion, using the proved finite-field equality for refined caches. -/
def layerRefinedProductionCompactIncomingChildTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth cache) :=
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  weightedTableCompact (layerRefinedProductionIncomingChildTable cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal)

theorem layer_refined_production_compact_incoming_child_table_observation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (observe : (LayerRefinedProductionCacheData C × (Nat × Nat × Bool)) → Int) :
    weightedTableObservation
      (layerRefinedProductionCompactIncomingChildTable cones focus ownerWidth cache valid chosen fresh
        pickedReturn legal) (fun child => observe child.val) =
    weightedTableObservation
      (layerPlainProductionIncomingTable cones focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn)
      (fun summary => weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
        (fun outcome => observe (layerRefinedProductionClassTransition cache chosen fresh pickedReturn
          summary outcome))) := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  unfold layerRefinedProductionCompactIncomingChildTable
  rw [weighted_table_compact_observation]
  exact layer_refined_production_incoming_child_table_observation cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal observe

end ReducibleFlow.Formal

