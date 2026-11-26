module
public import SelfcoreOriginalNodeParentMinimumTags

@[expose] public section

/-! Actual M current/retained shooter sum, on the extracted original graph.
Retained physical coordinates are identified through the actual native port. -/
namespace ReducibleFlow.Formal
open Classical
section
variable
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r →
      a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=node.region)
    (childRegion : frame.region (d+1)=originalTowerChildRegion state node q)
    (previous : List (List Nat × Nat))

noncomputable def selfcoreOriginalNodeMActualSumShooterLabels :
  LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state))
      (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1)
    {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} // (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d})
    {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none} := by
  let h := markedLevelLabel (node.returnState state) (node.returnState state).header
  let r := markedLevelLabel (node.returnState state) none
  let noFresh : r≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  let targets := markedLevelVertices (node.returnState state)
  let body := subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  let primitive := selfcoreOriginalNodeMPhysicalPrimitive state node valid q fat
  let returned := selfcoreOriginalNodeMChildReturn state node loopless q
  let assignment := selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion
  let graph := selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton
  let childReturn := selfcore_original_node_M_canonical_child_return_ALL_native_cells state node loopless q singleton
  let shots := selfcore_original_node_M_native_carrier_ALL_minimum_physical_return_shots
    state node loopless q singleton different fat d frame parentRegion childRegion
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    q r noFresh body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).2.2 assignment shots previous
  let matrix := selfcoreOriginalNodeMExtractedRawMatrix state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  exact selfcoreIndependentCountedReturnStepShooterLabels h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned
    d assignment previous guarded matrix

theorem selfcore_original_node_M_sum_ALL_retained_native_physical_coordinates
    (source : {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} // (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}) :
  ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source)).val.val=
    .inr source.val.val := rfl

theorem selfcore_original_node_M_sum_ALL_retained_original_inverse_coordinates
    (source : {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} // (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}) :
  (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward
    (some ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source)).val)=
      source.val.val.val := by
  change (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState state))
    (markedLevelEntry (node.returnState state)) (fun a => (marked_level_entry_spec (node.returnState state) a).1) q singleton).backward
    ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source)).val.val=source.val.val.val
  rw [selfcore_original_node_M_sum_ALL_retained_native_physical_coordinates]
  rfl

theorem selfcore_original_node_M_sum_ALL_retained_original_minimum_tags
    (source : {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} // (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}) :
  selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source))=
    selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion) source := by
  let nativeSource := (selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source)
  let parent := (selfcoreOriginalNodeNativeParentShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward nativeSource
  have inverse := selfcore_original_node_native_parent_shooters_ALL_inverse_coordinates
    state node valid loopless q singleton different fat d frame parentRegion childRegion previous nativeSource
  have physical := selfcore_original_node_M_sum_ALL_retained_original_inverse_coordinates
    state node valid loopless q singleton different fat d frame parentRegion childRegion previous source
  have sameOption : some parent.val=source.val.val.val := inverse.symm.trans physical
  rcases source with ⟨⟨⟨original,member⟩,eligible⟩,retained⟩
  cases original with
  | none => cases sameOption
  | some a =>
    have same : parent.val=a := Option.some.inj sameOption
    let child := (selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d frame parentRegion childRegion).forward
      (⟨⟨some a,member⟩,eligible⟩ : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none})
    have childCoordinate : child.val.val=a.val := rfl
    have samePhysical : child.val.val=parent.val.val := childCoordinate.trans (congrArg Subtype.val same).symm
    have tags := selfcore_original_parent_child_minimum_tags_ALL_same_physical_sources
      state node d frame parentRegion parent child samePhysical
    apply Fin.ext
    have values := congrArg (fun i : Fin (d+1) => i.val) tags
    exact values

noncomputable def selfcoreOriginalNodeMActualCurrentMinimumAssignment
    (source : Fin (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state))
      (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) : Fin d :=
  selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inl source))

theorem selfcore_original_node_M_WHOLE_current_retained_assignment_actual_transition
    (source : {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
  selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source=
    Sum.elim (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
      (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion))
      ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source) := by
  let labels := selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let getter := selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  have original := labels.right_inverse source
  cases found : labels.backward source with
  | inl current =>
    rw [found] at original
    exact (congrArg getter original).symm
  | inr retained =>
    rw [found] at original
    have tags := selfcore_original_node_M_sum_ALL_retained_original_minimum_tags
      state node valid loopless q singleton different fat d frame parentRegion childRegion previous retained
    exact (congrArg getter original).symm.trans tags

theorem selfcore_original_node_M_WHOLE_actual_minimum_histogram_transition :
  selfcorePhysicalHistogram (subtypeListing (subtypeListing
    (sumListing (subtypeListing (markedLevelVertices (node.returnState state)) (fun a => a≠q)) (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)))
    (fun a => a≠selfcoreNativeOneChildEntry q (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) (markedLevelLabel (node.returnState state) none)))
    (fun a => (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none)) d (selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)=
    List.zipWith (·+·)
      (selfcorePhysicalHistogram (finListing (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state))
      (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) d (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous))
      (selfcorePhysicalHistogram
        (subtypeListing (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q))
          (fun a => (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none))
        (d+1) (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion)).dropLast := by
  let h := markedLevelLabel (node.returnState state) (node.returnState state).header
  let r := markedLevelLabel (node.returnState state) none
  let noFresh : r≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  let targets := markedLevelVertices (node.returnState state)
  let body := subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  let primitive := selfcoreOriginalNodeMPhysicalPrimitive state node valid q fat
  let returned := selfcoreOriginalNodeMChildReturn state node loopless q
  let assignment := selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion
  let graph := selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton
  let childReturn := selfcore_original_node_M_canonical_child_return_ALL_native_cells state node loopless q singleton
  let shots := selfcore_original_node_M_native_carrier_ALL_minimum_physical_return_shots
    state node loopless q singleton different fat d frame parentRegion childRegion
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    q r noFresh body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).2.2 assignment shots previous
  let matrix := selfcoreOriginalNodeMExtractedRawMatrix state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let sources := subtypeListing (subtypeListing
    (sumListing (subtypeListing (markedLevelVertices (node.returnState state)) (fun a => a≠q)) (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)))
    (fun a => a≠selfcoreNativeOneChildEntry q (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) (markedLevelLabel (node.returnState state) none)))
    (fun a => (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none)
  have assignments : (selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)=
      (fun a => Sum.elim (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous) (selfcorePhysicalReverseRetainedAssignment d assignment)
        ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward a)) := by
    funext a
    exact selfcore_original_node_M_WHOLE_current_retained_assignment_actual_transition
      state node valid loopless q singleton different fat d frame parentRegion childRegion previous a
  rw [assignments]
  exact selfcore_independent_counted_return_step_WHOLE_actual_native_histogram h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned
    d assignment previous guarded matrix (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

end
end ReducibleFlow.Formal

