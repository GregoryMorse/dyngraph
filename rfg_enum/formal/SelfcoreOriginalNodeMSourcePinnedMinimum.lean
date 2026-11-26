module
public import SelfcoreMSourceWholePhysicalIso

@[expose] public section

/-! Actual original-node minimum signatures on the fully source-pinned M
return graph. Every tag is transported from its original physical getter. -/
namespace ReducibleFlow.Formal
open Classical
public def currentSumLabels {A B C : Type} (labels : LabelIso A B) : LabelIso (Sum A C) (Sum B C) where
  forward := fun a => match a with | .inl a => .inl (labels.forward a) | .inr a => .inr a
  backward := fun a => match a with | .inl a => .inl (labels.backward a) | .inr a => .inr a
  left_inverse := by intro a; cases a with
    | inl a => exact congrArg Sum.inl (labels.left_inverse a)
    | inr a => rfl
  right_inverse := by intro a; cases a with
    | inl a => exact congrArg Sum.inl (labels.right_inverse a)
    | inr a => rfl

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


public noncomputable def sourceArity (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state)) :=
  (subtypeListing (markedLevelVertices (node.returnState state)) (fun a =>
    a≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ a≠q ∧ a≠markedLevelLabel (node.returnState state) none)).elements.length+3

public noncomputable def sourcePoint (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state)) : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
  ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩

noncomputable def selfcoreOriginalNodeMSourcePinnedNativeReturn :
    SelfcoreTowerReturnGraph
      {a : SelfcoreNativeOneChildCarrier (Fin (sourceArity state node q)) (⟨1,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q)) (SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) // a≠selfcoreNativeOneChildEntry (⟨1,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q)) (sourcePoint state node q) (⟨2,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q))}
      ⟨selfcoreNativeOneChildEntry (⟨1,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q)) (sourcePoint state node q) (⟨0,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q)),by
        intro same
        have equal := congrArg (selfcoreNativeOneChildLabel (⟨1,by dsimp only [sourceArity]; omega⟩ : Fin (sourceArity state node q))) same
        rw [selfcore_native_one_child_ALL_entries_exact,selfcore_native_one_child_ALL_entries_exact] at equal
        have value := congrArg Fin.val equal
        simp at value⟩ :=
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
  selfcoreMSourcePinnedActualReturnStep h q r different (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned d assignment previous guarded matrix

noncomputable def selfcoreOriginalNodeMNativeToSourcePinnedGraphIso :
    GraphIso (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val
      (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val := by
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
  exact selfcoreMSourceWholeReturnedGraphIso h q r different (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned d assignment previous guarded matrix

noncomputable def selfcoreOriginalNodeMToSourcePinnedGraphIso :=
  (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).trans
    (selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

theorem selfcore_original_node_M_source_pinned_ENTIRE_graph_ALL_edges (a b) :
    (node.returnState state).relation a b ↔
    (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val
      ((selfcoreOriginalNodeMToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward a)
      ((selfcoreOriginalNodeMToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward b) :=
  (selfcoreOriginalNodeMToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).edge_iff a b

theorem selfcore_original_node_M_native_to_source_pinned_fresh :
    (selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward none=none := rfl

noncomputable def selfcoreOriginalNodeMSourcePinnedParentRows :=
  selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
    (selfcore_original_node_M_native_to_source_pinned_fresh state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

noncomputable def selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment
    (source : {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) : Fin d :=
  selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
    ((selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source)

theorem selfcore_original_node_M_source_pinned_ALL_minimum_getters
    (source : {a // (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
    selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
      ((selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward source)=
    selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source := by
  change selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
    ((selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward
      ((selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward source))=_
  rw [LabelIso.left_inverse]

public noncomputable def sourceNumericCurrentLabels : LabelIso (Fin (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state)) (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) (Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) :=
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
  selfcoreMSourceCurrentCoordinates targets h q r different
      (selfcore_original_node_physical_return_header_different state node) noFresh primitive

noncomputable def selfcoreOriginalNodeMSourcePinnedCurrentCodeLabels :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state)) (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) ({a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}))
      (Sum (Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) ({a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d})) :=
  currentSumLabels (C := {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
    (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
    (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d})
    (sourceNumericCurrentLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

noncomputable def selfcoreOriginalNodeMSourcePinnedSumShooterLabels :=
  (selfcoreOriginalNodeMSourcePinnedCurrentCodeLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).symm.trans
    ((selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).trans
      (selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous))

theorem selfcore_original_node_M_source_pinned_ALL_retained_minimum_tags
    (source : {a : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none} //
      (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion a).val<d}) :
    selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous
      ((selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward (.inr source))=
    selfcorePhysicalReverseRetainedAssignment d
      (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion) source := by
  exact (selfcore_original_node_M_source_pinned_ALL_minimum_getters state node valid loopless q singleton different fat d frame parentRegion childRegion previous _).trans
    (selfcore_original_node_M_sum_ALL_retained_original_minimum_tags state node valid loopless q singleton different fat d frame parentRegion childRegion previous source)

noncomputable def selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment (source : Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) : Fin d :=
  Sum.elim (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
    (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion))
    ((selfcoreOriginalNodeMSourcePinnedCurrentCodeLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward (.inl source))

theorem selfcore_original_node_M_source_pinned_WHOLE_minimum_assignment
    (source : {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
    selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source=
    Sum.elim (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
      (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion))
      ((selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous).backward source) := by
  let codes := selfcoreOriginalNodeMSourcePinnedCurrentCodeLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let oldLabels := selfcoreOriginalNodeMActualSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let rows := selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  let newLabels := selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  have actual := selfcore_original_node_M_WHOLE_current_retained_assignment_actual_transition state node valid loopless q singleton different fat d frame parentRegion childRegion previous (rows.backward source)
  have coordinates : codes.backward (newLabels.backward source)=oldLabels.backward (rows.backward source) :=
    codes.left_inverse _
  rw [← coordinates] at actual
  change selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous source=
    Sum.elim (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
      (selfcorePhysicalReverseRetainedAssignment d (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion))
      (newLabels.backward source)
  cases seen : newLabels.backward source with
  | inl current =>
    rw [seen] at actual
    exact actual
  | inr retained =>
    rw [seen] at actual
    exact actual


theorem selfcore_original_node_M_source_pinned_WHOLE_current_histogram :
    selfcorePhysicalHistogram (finListing (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) d
      (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)=
    selfcorePhysicalHistogram (finListing (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state)) (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) d
      (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous) :=
  selfcore_physical_histogram_ALL_label_transport (finListing (flatMarkedPhysicalMSourceKey (markedLevelVertices (node.returnState state)) (markedLevelRelation (node.returnState state)) q (markedLevelLabel (node.returnState state) none)).1) (finListing (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1)
    (sourceNumericCurrentLabels state node valid loopless q singleton different fat d frame parentRegion childRegion previous) d (selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)

theorem selfcore_original_node_M_source_pinned_WHOLE_actual_histogram_transition
    (listing : FiniteListing {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none}) :
    selfcorePhysicalHistogram listing d (selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)=
    List.zipWith (·+·)
      (selfcorePhysicalHistogram (finListing (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) d (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous))
      (selfcorePhysicalHistogram (subtypeListing (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q))
      (fun a => (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none)) (d+1)
        (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d frame parentRegion childRegion)).dropLast := by
  let oldListing := (subtypeListing (subtypeListing
    (sumListing (subtypeListing (markedLevelVertices (node.returnState state)) (fun a => a≠q)) (subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)))
    (fun a => a≠selfcoreNativeOneChildEntry q (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) (markedLevelLabel (node.returnState state) none)))
    (fun a => (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val (some a) none))
  have transport := selfcore_physical_histogram_ALL_label_transport oldListing listing
    (selfcoreOriginalNodeMSourcePinnedParentRows state node valid loopless q singleton different fat d frame parentRegion childRegion previous) d
    (selfcoreOriginalNodeNativeParentMinimumAssignment state node valid loopless q singleton different fat d frame parentRegion childRegion previous)
  have actual := selfcore_original_node_M_WHOLE_actual_minimum_histogram_transition state node valid loopless q singleton different fat d frame parentRegion childRegion previous
  rw [← selfcore_original_node_M_source_pinned_WHOLE_current_histogram] at actual
  exact transport.trans actual

end
end ReducibleFlow.Formal

