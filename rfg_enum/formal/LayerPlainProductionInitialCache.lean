module
public import LayerPlainProductionZeroDegreeReturn

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

noncomputable def layerPlainProductionInitialActualValue (cones : FiniteListing C)
    (state : LayerPlainCountState C) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    LayerTrackedValues (LayerPlainCountFree state) :=
  layerRawTrackedNext cones (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected
    (layerRootOnlyConfiguration (LayerNextProfiles (layerPlainCountPlan state) selected.val))
    (layerPlainCountValues state)

noncomputable def layerPlainProductionInitialActualSuccessor (cones : FiniteListing C)
    (state : LayerPlainCountState C) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    LayerPlainCountState C :=
  layerPlainCountStateOfPlan (layerPlainCountFreeListing state) (layerSelectionSuccessor (layerPlainCountPlan state) selected)
    (layerPlainProductionInitialActualValue cones state selected)

theorem layer_plain_initial_actual_degree_zero (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    ∀ f, (layerPlainProductionInitialActualValue cones state selected).degree f = 0 := by
  intro f
  unfold layerPlainProductionInitialActualValue
  rw [layer_plain_root_only_degree, layer_plain_count_initial_degree_zero state guard first f]

theorem layer_plain_initial_actual_population_guard (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    LayerNumericPlainPopulationGuard (layerPlainProductionInitialActualSuccessor cones state selected).populations :=
  layer_plain_zero_degree_population_guard _ _ _
    (layer_plain_initial_actual_degree_zero cones state guard first selected)

theorem layer_plain_initial_actual_occupied (cones : FiniteListing C)
    (state : LayerPlainCountState C) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    LayerPlainCountOccupied (layerPlainProductionInitialActualSuccessor cones state selected) :=
  layer_plain_actual_nonempty_successor_occupied _ _ selected _

theorem layer_plain_initial_actual_previous_physical (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    (layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected)).previousPhysical =
      layerFreshSelectedCount (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected.val :=
  layer_plain_zero_degree_previous_population _ _ selected _
    (layer_plain_initial_actual_degree_zero cones state guard first selected)

theorem layer_plain_initial_actual_older_physical (cones : FiniteListing C)
    (state : LayerPlainCountState C) (first : state.depth = 0)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (bit : Bool) :
    (layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected)).olderPhysical bit = 0 := by
  dsimp only [layerPlainProductionCacheData, layerPlainPhysicalPopulation]
  apply layer_plain_depth_one_older_population_zero (layerPlainProductionInitialActualSuccessor cones state selected) ?_ false bit
  dsimp only [layerPlainProductionInitialActualSuccessor, layerPlainCountStateOfPlan,
    layerSelectionSuccessor, layerPrefixNextPlan, layerPlainCountPlan]
  omega

theorem layer_plain_initial_actual_unplaced_physical (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    (layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected)).unplacedPhysical =
      (layerPlainProductionCacheData state).unplacedPhysical -
        layerFreshSelectedCount (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected.val := by
  have result := layer_plain_initial_unplaced_subtraction (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) first selected (layerPlainCountValues state)
    (layerPlainProductionInitialActualValue cones state selected)
    (layer_plain_count_initial_degree_zero state guard first)
    (layer_plain_initial_actual_degree_zero cones state guard first selected)
  rw [layer_plain_count_state_roundtrip] at result
  exact result

theorem layer_plain_initial_actual_return_status (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state)) :
    (layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected)).returnStatus =
      if layerSelectionReturnBit (layerPlainCountPlan state) selected.val then 2
        else (layerPlainProductionCacheData state).returnStatus := by
  have result := layer_plain_zero_degree_initial_return_update (layerPlainCountFreeListing state)
    (layerPlainCountPlan state) first selected (layerPlainCountValues state)
    (layerPlainProductionInitialActualValue cones state selected)
    (layer_plain_count_initial_degree_zero state guard first)
    (layer_plain_initial_actual_degree_zero cones state guard first selected)
  rw [layer_plain_count_state_roundtrip] at result
  dsimp only [layerPlainProductionCacheData, layerPlainProductionInitialActualSuccessor]
  exact result

theorem layer_plain_initial_cone_cohort {F : Type} (plan : LayerPrefixPlan C F)
    (first : plan.depth = 0) (selected : LayerNextSelection plan) (c : C) :
    layerPlacementCohort (layerSelectionSuccessor plan selected) (.inl c) =
      if selected.val (.inl c) then .previous else .unplaced := by
  have oldZero : plan.position (.inl c) = 0 := by
    have bounded := plan.bounded (.inl c)
    omega
  by_cases hit : selected.val (.inl c) <;>
    simp [layerPlacementCohort, layerSelectionSuccessor, layerPrefixNextPlan, layerPlacementNextPosition,
      first, oldZero, hit]

/-- All six fields of the root-only actual successor are the literal
numeric CacheNext transition with an empty older physical emission. -/
theorem layer_plain_initial_actual_cache_exact (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (same : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected) =
      layerPlainProductionCacheNext (layerPlainProductionCacheData state) chosen
        (layerFreshSelectedCount (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected.val)
        (fun _ => 0) (layerSelectionReturnBit (layerPlainCountPlan state) selected.val) := by
  apply layer_plain_production_cache_data_ext
  all_goals dsimp only [layerPlainProductionCacheNext]
  · funext c
    change decide (layerPlacementCohort (layerSelectionSuccessor (layerPlainCountPlan state) selected) (.inl c) =
      .previous) = chosen c
    rw [layer_plain_initial_cone_cohort _ first selected c]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases hit : selected.val (.inl c)
    · simp [hit, (same c).mpr hit]
    · have noBit : chosen c ≠ true := fun yes => hit ((same c).mp yes)
      simp [hit, noBit]
  · funext c
    have unplaced := layer_plain_count_initial_positions_zero state first (.inl c)
    have masks := (layer_plain_production_cone_unplaced state c).mp unplaced
    change decide (layerPlacementCohort (layerSelectionSuccessor (layerPlainCountPlan state) selected) (.inl c) =
      .older) = ((layerPlainProductionCacheData state).previousCones c ||
        (layerPlainProductionCacheData state).olderCones c)
    rw [layer_plain_initial_cone_cohort _ first selected c]
    by_cases hit : selected.val (.inl c) <;> simp [hit, masks.1, masks.2]
  · exact layer_plain_initial_actual_previous_physical cones state guard first selected
  · funext bit
    exact layer_plain_initial_actual_older_physical cones state first selected bit
  · exact layer_plain_initial_actual_unplaced_physical cones state guard first selected
  · exact layer_plain_initial_actual_return_status cones state guard first selected

theorem layer_plain_initial_actual_record_cache (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (first : state.depth = 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    layerPlainProductionCacheData (layerPlainProductionInitialActualSuccessor cones state selected) =
      layerPlainProductionCacheNext (layerPlainProductionCacheData state) chosen fresh (fun _ => 0) pickedReturn := by
  have conesMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.fst) keyMatch
  have returnMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  have freshMatch := congrArg (fun key : LayerRawSelectionParameter C => key.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch returnMatch freshMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) := by
    intro c
    exact (Iff.of_eq (congrFun conesMatch c)).symm
  rw [layer_plain_initial_actual_cache_exact cones state guard first selected chosen bits]
  rw [returnMatch, freshMatch]

end ReducibleFlow.Formal

