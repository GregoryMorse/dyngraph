module
public import LayerRefinedProductionChildTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_production_class_transition_offset
    (cache : LayerRefinedProductionCacheData C) (chosen : C → Bool) (fresh : Nat)
    (pickedReturn : Bool) (summary : LayerPlainRegimeSummary)
    (outcome : LayerRefinedProductionClassKey) :
    (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary outcome).snd =
      (summary.direct, outcome.snd, layerDegreePositiveBit summary.returnDirect) := by
  apply congrArg (fun bit : Bool => (summary.direct, outcome.snd, bit))
  apply Bool.eq_iff_iff.mpr
  simp [layerDegreePositiveBit]

/-- Canonicalization at the child owner domain preserves the exact
new-shot increment for every numerical class emission. -/
theorem layer_refined_production_fixed_child_stored_shots
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary) :
    WeightedTableKeyProperty (fun key => layerRefinedProductionClassShots key.fst =
      layerRefinedProductionClassShots cache.olderPhysical + key.snd)
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn) := by
  have previousBound : summary.previousTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.previousTargets (Nat.le_add_right _ _)
  have olderBound : summary.olderTargets ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn :=
    Nat.le_trans guard.olderTargets (Nat.le_add_right _ _)
  unfold layerRefinedProductionFixedChildClassTable
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  have bounded := layer_refined_production_class_emission_fixed_child_bound cones focus ownerWidth
    cache valid chosen fresh pickedReturn legal summary.previousTargets summary.olderTargets
    summary.previousReturn summary.olderReturn previousBound olderBound guard.previousReturn
    guard.olderReturn entry member
  have shots := layer_refined_production_cache_class_stored_shots cones focus ownerWidth cache valid
    summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn entry member
  change layerRefinedProductionClassShots
    (layerRefinedProductionCanonicalClasses
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) entry.fst.fst) =
      layerRefinedProductionClassShots cache.olderPhysical + entry.fst.snd
  rw [layer_refined_production_canonical_shots _ _ bounded]
  exact shots

theorem layer_refined_production_class_child_table_stored_shots
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (summary : LayerPlainRegimeSummary)
    (guard : LayerProductionIncomingGuard ((cones.elements.filter chosen).length + fresh)
      pickedReturn summary) :
    WeightedTableKeyProperty (fun child =>
      layerRefinedProductionClassShots child.val.fst.olderPhysical =
        layerRefinedProductionClassShots cache.olderPhysical + child.val.snd.snd.fst)
      (layerRefinedProductionClassChildTable cones focus ownerWidth cache valid chosen fresh pickedReturn
        legal summary guard) := by
  intro entry member
  obtain ⟨original, _, equal⟩ := List.mem_map.mp member
  subst entry
  exact layer_refined_production_fixed_child_stored_shots cones focus ownerWidth cache valid chosen
    fresh pickedReturn legal summary guard original.val original.property

/-- The complete incoming/class dictionary carries the exact stored
shot balance on every child, independently of the signed coefficient. -/
theorem layer_refined_production_incoming_child_table_stored_shots [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn) :
    WeightedTableKeyProperty (fun child =>
      layerRefinedProductionClassShots child.val.fst.olderPhysical =
        layerRefinedProductionClassShots cache.olderPhysical + child.val.snd.snd.fst)
      (layerRefinedProductionIncomingChildTable cones focus ownerWidth cache valid chosen fresh
        pickedReturn legal) := by
  unfold layerRefinedProductionIncomingChildTable
  apply weighted_table_bind_key_property
  intro original _
  exact layer_refined_production_class_child_table_stored_shots cones focus ownerWidth cache valid
    chosen fresh pickedReturn legal original.fst.val.fst
    (layer_plain_production_incoming_table_guard cones focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn original.fst.val original.fst.property)

/-- Parent-relative and child-relative indegree queries commute with
every compiled output offset, including Boolean OR on return-direct. -/
theorem layer_refined_production_compact_child_relative_query_shift [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus (layerRefinedProductionCachePlain cache)
      chosen fresh pickedReturn)
    (entry : LayerRefinedProductionDescendingChild cones focus ownerWidth cache × Int)
    (member : entry ∈ layerRefinedProductionCompactIncomingChildTable cones focus ownerWidth
      cache valid chosen fresh pickedReturn legal) (key : Nat × Nat × Bool) :
    layerRefinedRelativeQuery (layerRefinedProductionClassShots cache.olderPhysical)
      (layerPlainKeyShift entry.fst.val.snd key) =
    layerPlainKeyShift (entry.fst.val.snd.fst, 0, entry.fst.val.snd.snd.snd)
      (layerRefinedRelativeQuery
        (layerRefinedProductionClassShots entry.fst.val.fst.olderPhysical) key) := by
  letI := layerRefinedProductionDescendingChildDecidableEq cones focus ownerWidth cache
  have supported := weighted_table_compact_key_property _ _
    (layer_refined_production_incoming_child_table_stored_shots cones focus ownerWidth cache valid
      chosen fresh pickedReturn legal)
  have shots := supported entry member
  rw [shots]
  exact layer_refined_relative_query_shift _ _ _ _ key

end ReducibleFlow.Formal

