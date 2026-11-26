module
public import SelfcoreOriginalNodeMSourcePinnedMinimum

@[expose] public section

/-! The literal counted M producer shooter join commutes with the WHOLE
pinned graph port, including its exact current-row numeric permutation. -/
namespace ReducibleFlow.Formal
open Classical
public def sumCurrent {A B C : Type} (labels : LabelIso A B) : LabelIso (Sum A C) (Sum B C) where
  forward := fun a => match a with | .inl a => .inl (labels.forward a) | .inr a => .inr a
  backward := fun a => match a with | .inl a => .inl (labels.backward a) | .inr a => .inr a
  left_inverse := by intro a; cases a with
    | inl a => exact congrArg Sum.inl (labels.left_inverse a)
    | inr a => rfl
  right_inverse := by intro a; cases a with
    | inl a => exact congrArg Sum.inl (labels.right_inverse a)
    | inr a => rfl
section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)

    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))


public noncomputable abbrev N := (subtypeListing targets (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
public noncomputable abbrev newPrimitive := selfcoreMSourcePinnedFinPrimitive targets h child r childDifferent returnDifferent returnNotChild primitive

noncomputable def selfcoreMSourceLiteralSumCodeLabels :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d})
      (Sum (Fin (flatMarkedPhysicalMSourceKey (finListing (N h child r targets))
        (newPrimitive h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val
        ⟨1,by (try dsimp only [N]); omega⟩ ⟨2,by (try dsimp only [N]); omega⟩).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :=
  sumCurrent (selfcoreMSourceCurrentCoordinates targets h child r childDifferent returnDifferent returnNotChild primitive)

noncomputable def selfcoreMSourceLiteralPinnedShooterLabels :=
  selfcoreIndependentCountedReturnStepShooterLabels
    (⟨0,by (try dsimp only [N]); omega⟩ : Fin (N h child r targets)) ⟨1,by (try dsimp only [N]); omega⟩ ⟨2,by (try dsimp only [N]); omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (N h child r targets)) body point
    (newPrimitive h child r childDifferent returnDifferent returnNotChild targets primitive) returned d assignment previous
    (selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted)
    ((selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix)

theorem selfcore_counted_M_literal_ALL_current_shooter_coordinates
    (current : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1) :
    ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inl current)).val.val=
    selfcoreNativeOneChildEntry child point ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward current).val := rfl

theorem selfcore_counted_M_literal_ALL_retained_shooter_coordinates
    (source : {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inr source)).val.val=
    .inr source.val.val := rfl

theorem selfcore_M_source_literal_shooter_join_ALL_physical_coordinates
    (code : Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    (selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward
      (some ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward code).val)=
    some ((selfcoreMSourceLiteralPinnedShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward
      ((selfcoreMSourceLiteralSumCodeLabels h child r childDifferent returnDifferent returnNotChild targets point primitive returned d assignment).forward code)).val := by
  let count := N h child r targets
  let nh : Fin count := ⟨0,by dsimp only [count,N]; omega⟩
  let nc : Fin count := ⟨1,by dsimp only [count,N]; omega⟩
  let nr : Fin count := ⟨2,by dsimp only [count,N]; omega⟩
  have ncd : nc≠nh := by intro same; have v := congrArg Fin.val same; simp [nc,nh] at v
  have nrd : nh≠nr := by intro same; have v := congrArg Fin.val same; simp [nh,nr] at v
  have nrc : nr≠nc := by intro same; have v := congrArg Fin.val same; simp [nr,nc] at v
  let np := newPrimitive h child r childDifferent returnDifferent returnNotChild targets primitive
  let ng := selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted
  let nm := (selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix
  let physical := selfcoreMSourceExpandedCarrierLabels (C := C) targets h child r childDifferent returnDifferent returnNotChild
  let oldLabels := selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newLabels := selfcoreIndependentCountedReturnStepShooterLabels nh nc nr ncd nrd nrc (finListing count) body point np returned d assignment previous ng nm
  let numeric := selfcoreMSourceCurrentCoordinates targets h child r childDifferent returnDifferent returnNotChild primitive
  cases code with
  | inl current =>
    apply congrArg some
    apply Subtype.ext
    change physical.forward ((oldLabels.forward (.inl current)).val.val)=
      ((newLabels.forward (.inl (numeric.forward current))).val.val)
    rw [selfcore_counted_M_literal_ALL_current_shooter_coordinates,selfcore_counted_M_literal_ALL_current_shooter_coordinates]
    have coordinates := selfcore_M_source_current_coordinates_ALL_physical_shooters targets h child r childDifferent returnDifferent returnNotChild primitive current
    have entries := selfcore_M_source_expanded_carrier_ALL_entries targets h child r childDifferent returnDifferent returnNotChild point
      ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward current).val
    exact entries.trans (congrArg (selfcoreNativeOneChildEntry nc point) coordinates.symm)
  | inr retained =>
    apply congrArg some
    apply Subtype.ext
    change physical.forward ((oldLabels.forward (.inr retained)).val.val)=((newLabels.forward (.inr retained)).val.val)
    rw [selfcore_counted_M_literal_ALL_retained_shooter_coordinates,selfcore_counted_M_literal_ALL_retained_shooter_coordinates]
    rfl

theorem selfcore_M_source_literal_shooter_labels_ALL_forward
    (code : Sum (Fin (flatMarkedPhysicalMSourceKey (finListing (N h child r targets))
        (newPrimitive h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val
        ⟨1,by (try dsimp only [N]); omega⟩ ⟨2,by (try dsimp only [N]); omega⟩).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    (selfcoreReturnIsoShooterLabels (selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix) (selfcore_M_source_WHOLE_actual_return_fresh_coordinate h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix)).forward
      ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward
        ((selfcoreMSourceLiteralSumCodeLabels h child r childDifferent returnDifferent returnNotChild targets point primitive returned d assignment).backward code))=
    (selfcoreMSourceLiteralPinnedShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward code := by
  let codes := selfcoreMSourceLiteralSumCodeLabels h child r childDifferent returnDifferent returnNotChild targets point primitive returned d assignment
  let iso := selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let fresh := selfcore_M_source_WHOLE_actual_return_fresh_coordinate h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let source := (selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (codes.backward code)
  have physical := selfcore_return_iso_shooter_ALL_forward_physical_coordinates iso fresh source
  have joined := selfcore_M_source_literal_shooter_join_ALL_physical_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix (codes.backward code)
  change iso.forward (some source.val)=some ((selfcoreMSourceLiteralPinnedShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (codes.forward (codes.backward code))).val at joined
  rw [codes.right_inverse] at joined
  exact Subtype.ext (Option.some.inj (physical.symm.trans joined))

end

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

noncomputable def selfcoreOriginalNodeMSourceLiteralShooterLabels :
    LabelIso (Sum (Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1)
      ({a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}))
      {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none} := by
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
  dsimp only [selfcoreLiteralMLevelKey,selfcoreOriginalNodeMSourceLiteralLevel,selfcoreOriginalNodeMSourcePinnedNativeReturn]
  exact selfcoreMSourceLiteralPinnedShooterLabels h q r different (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned d assignment previous guarded matrix

theorem selfcore_original_node_M_source_literal_sum_ALL_forward
    (source : Sum (Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) ({a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d})) :
    ((selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward source).val.val=
    ((selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward source).val.val := by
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
  have actual := selfcore_M_source_literal_shooter_labels_ALL_forward h q r different (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned d assignment previous guarded matrix source
  exact congrArg (fun a => a.val.val) actual

theorem selfcore_original_node_M_literal_producer_ALL_actual_minimum_getters
    (source : Sum (Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) ({a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d})) :
    selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
      ((selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward source)=
    Sum.elim (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
      (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion)) source := by
  let labels := selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let literal := selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let getter := selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  have actual := selfcore_original_node_M_source_pinned_WHOLE_minimum_assignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous (labels.forward source)
  rw [labels.left_inverse] at actual
  have rows : labels.forward source=literal.forward source :=
    Subtype.ext (Subtype.ext (selfcore_original_node_M_source_literal_sum_ALL_forward state node valid loopless q singleton different fat d frame parentRegion childRegion previous source))
  exact (congrArg getter rows).symm.trans actual

theorem selfcore_original_node_M_literal_producer_WHOLE_actual_minimum_assignment
    (source : {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
    selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source=
    Sum.elim (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
      (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion))
      ((selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source) := by
  let labels := selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let getter := selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  have actual := selfcore_original_node_M_literal_producer_ALL_actual_minimum_getters state node valid loopless q singleton different fat d frame parentRegion childRegion previous (labels.backward source)
  exact (congrArg getter (labels.right_inverse source)).symm.trans actual

end

end ReducibleFlow.Formal


