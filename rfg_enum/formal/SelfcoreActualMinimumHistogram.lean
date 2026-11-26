module
public import SelfcorePhysicalHistogramUpdate
public import TowerCanonicalHistogramScalar

@[expose] public section

/-! The actual original-arc minimum signature supplies the independent physical
histogram assignment, its complete source weight and its native scalar count. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def selfcoreActualMinimumRows (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d+1)) :=
  subtypeListing (towerAncestorPhysicalChildren state d frame)
    (fun a => ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b)

noncomputable def selfcoreActualMinimumAssignment (state : MarkedStrongState.{u}) (d : Nat)
    (frame : TowerPhysicalAncestorFrame state (d+1))
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) : Fin (d+1) :=
  Classical.choose ((tower_physical_minimum_prefix state frame a.val.val (d+1) (by omega)).mpr a.property)

theorem selfcore_actual_minimum_assignment_recovers_original_signature
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (a : {a : {v // frame.region (d+1) v} // ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b}) :
    towerPhysicalMinimumExit state frame a.val.val=some (selfcoreActualMinimumAssignment state d frame a) :=
  (Classical.choose_spec ((tower_physical_minimum_prefix state frame a.val.val (d+1) (by omega)).mpr a.property)).1

theorem selfcore_actual_minimum_WHOLE_physical_histogram
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) :
    selfcorePhysicalHistogram (selfcoreActualMinimumRows state d frame) (d+1)
      (selfcoreActualMinimumAssignment state d frame)=
      (finListing (d+1)).elements.map (towerAncestorHistogram state d frame) := by
  unfold selfcorePhysicalHistogram
  apply congrArg (fun f => List.map f (finListing (d+1)).elements)
  funext i
  have counted := selection_size_listing (selfcoreActualMinimumRows state d frame)
    (fun a => selfcoreActualMinimumAssignment state d frame a=i)
  change (tagFiberListing _ _ i).elements.length=_
  rw [show (tagFiberListing (selfcoreActualMinimumRows state d frame)
    (selfcoreActualMinimumAssignment state d frame) i).elements.length=
    selectionSize (selfcoreActualMinimumRows state d frame).elements
      (fun a => selfcoreActualMinimumAssignment state d frame a=i) from counted]
  have predicate : (fun a => selfcoreActualMinimumAssignment state d frame a=i)=
      subsetRestriction (fun a : {v // frame.region (d+1) v} => ∃ b, ¬ frame.region (d+1) b ∧ state.relation a.val b)
        (fun a => towerPhysicalMinimumExit state frame a.val=some i) := by
    funext a
    apply propext
    have recovered := selfcore_actual_minimum_assignment_recovers_original_signature state d frame a
    exact ⟨fun same => recovered.trans (congrArg some same),
      fun found => Option.some.inj (recovered.symm.trans found)⟩
  rw [predicate]
  exact contained_selection_size (towerAncestorPhysicalChildren state d frame) (by
    intro a found
    exact (tower_physical_minimum_prefix state frame a.val (d+1) (by omega)).mp ⟨i,found,i.isLt⟩)

theorem selfcore_actual_minimum_WHOLE_counted_source_histogram_option
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) :
    ((finListing (d+1)).elements.map (towerAncestorHistogram state d frame),
      finiteCardinality ⟨colorPopulationAssignmentListing (selfcoreActualMinimumRows state d frame)
        (finListing (d+1)) (selfcoreActualMinimumAssignment state d frame)⟩)∈
      standaloneValidHeaderSelfcoreHistOptions (selfcoreActualMinimumRows state d frame).elements.length (d+1) := by
  have member := selfcore_physical_histogram_WHOLE_counted_option_in_actual_iterator
    (selfcoreActualMinimumRows state d frame) (d+1) (by omega) (selfcoreActualMinimumAssignment state d frame)
  rw [selfcore_actual_minimum_WHOLE_physical_histogram] at member
  exact member

theorem selfcore_actual_minimum_histogram_native_scalar_and_shot
    (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation) (q : MarkedLevelVertex (block.returnState state))
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q) :
    let histogram := selfcorePhysicalHistogram (selfcoreActualMinimumRows state d frame) (d+1)
      (selfcoreActualMinimumAssignment state d frame)
    (finiteCardinality ⟨markedTowerPlacementDataListing (block.returnState state) loopless q
      (some (markedLevelLabel (block.returnState state) none))⟩ : Int)=
      standaloneSelfcoreLift (levelActualNonReturnDegree (markedLevelVertices (block.returnState state))
        (markedLevelRelation (block.returnState state)) (some (markedLevelLabel (block.returnState state) none)) q)
        histogram.dropLast.sum (histogram.getLastD 0) ∧
    (levelActualReturnShot (markedLevelRelation (block.returnState state))
      (some (markedLevelLabel (block.returnState state) none)) q=true ↔ 0<histogram.dropLast.sum) := by
  dsimp only
  rw [selfcore_actual_minimum_WHOLE_physical_histogram]
  have split : (finListing (d+1)).elements.map (towerAncestorHistogram state d frame)=
      (finListing d).elements.map (fun i => towerAncestorHistogram state d frame i.castSucc)++
        [towerAncestorHistogram state d frame (Fin.last d)] := by
    simp only [finListing,List.finRange_succ_last,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
  rw [split,List.dropLast_concat,List.getLastD_concat]
  have free := tower_histogram_native_free_join state block loopless q d frame parentRegion childRegion
  have mandatory := tower_histogram_native_mandatory_join state block loopless q different fat d frame parentRegion childRegion
  have count := standalone_selfcore_lift_whole_tower_fiber (block.returnState state) loopless q
    (some (markedLevelLabel (block.returnState state) none))
  rw [selection_size_listing,selection_size_listing,← free,← mandatory] at count
  have shot := marked_tower_above_population_shot (block.returnState state) loopless q
    (some (markedLevelLabel (block.returnState state) none))
  rw [← free] at shot
  exact ⟨count,shot.symm⟩

end ReducibleFlow.Formal

