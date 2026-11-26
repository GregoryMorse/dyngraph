module
public import SelfcoreNativeChainTaggedIsoComposition

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem backwardSame {A B : Type} (first second : LabelIso A B)
    (forward : ∀ a,first.forward a=second.forward a) (b : B) : first.backward b=second.backward b :=
  label_iso_injective first ((first.right_inverse b).trans
    ((forward (second.backward b)).trans (second.right_inverse b)).symm)

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid) (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame state (remaining.length+2))
    (parentRegion : frame.region (remaining.length+1)=node.region)
    (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
    (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)

noncomputable def selfcoreOriginalNodeMLiteralChildState : SelfcoreNativeChainState (remaining.length+2) where
  carrier := SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q
  vertices := subtypeListing (node.returnState state).vertices (fun a => markedLevelLabel (node.returnState state) a=q)
  point := ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  mark := mark
  returned := selfcoreOriginalNodeMChildReturn state node loopless q
  assignment := selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat (remaining.length+1) frame parentRegion childRegion

noncomputable def selfcoreOriginalNodeMLiteralExtractedChoice :
    selfcoreLiteralNativeChainChoice (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining
      (selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parentRegion childRegion mark) := by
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
  let assignment := selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat (remaining.length+1) frame parentRegion childRegion
  let graph := selfcoreOriginalNodeMCanonicalGraph state node loopless q singleton
  let childReturn := selfcore_original_node_M_canonical_child_return_ALL_native_cells state node loopless q singleton
  let shots := selfcore_original_node_M_native_carrier_ALL_minimum_physical_return_shots
    state node loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    q r noFresh body point primitive.val.val.val returned graph childReturn (remaining.length+1)
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).2.2 assignment shots (remaining.map selfcoreLiteralMLevelFrame)
  let matrix := selfcoreOriginalNodeMExtractedRawMatrix state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)

  let nm := (selfcoreMSourcePinnedIncidenceLabels targets h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh primitive
    (fun a => ¬ (assignment a).val<remaining.length+1)).forward matrix
  let current := selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  refine ⟨current,⟨nm,?_⟩⟩
  have accepted := selfcore_M_source_pinned_actual_reverse_guard h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned
    (remaining.length+1) assignment (remaining.map selfcoreLiteralMLevelFrame) guarded
  let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
  have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
    (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
  change standaloneValidHeaderSelfcoreReverseGuard
    (([(selfcoreLiteralMLevelKey level).1,bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩)],
      (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
    (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
      (fun a => (assignment a).val<remaining.length+1))=true at accepted
  change (selfcoreLiteralMLevelKey level).2.1=
    bitValue (levelActualReturnShot level.graph.val.val.val (some ⟨2,by omega⟩) ⟨1,by omega⟩) at shotKey
  rw [← shotKey] at accepted
  exact accepted

theorem selfcore_original_node_literal_choice_ALL_current_minimum_getters
    (source : Fin (selfcoreLiteralMLevelKey (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat)).1) :
    (selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining frame parentRegion childRegion mark).fst source=
      selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat
        (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) source := rfl

theorem selfcore_original_node_literal_child_ALL_minimum_getters
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) :
    (selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parentRegion childRegion mark).assignment source=
      selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat (remaining.length+1) frame parentRegion childRegion source := rfl

theorem selfcore_original_node_literal_actual_advance_ENTIRE_pinned_return :
    (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining (selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parentRegion childRegion mark) (selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining frame parentRegion childRegion mark)).returned.graph.val=(selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).graph.val := by
  dsimp only [selfcoreLiteralNativeChainAdvance,selfcoreOriginalNodeMLiteralChildState,
    selfcoreOriginalNodeMLiteralExtractedChoice,selfcoreOriginalNodeMSourceLiteralLevel,
    selfcoreOriginalNodeMSourcePinnedNativeReturn,selfcoreMSourcePinnedActualReturnStep]

theorem selfcore_original_node_literal_actual_advance_ALL_parent_minimum_getters
    (source : {a // (selfcoreOriginalNodeMSourcePinnedNativeReturn state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).graph.val (some a) none}) :
    (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining (selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parentRegion childRegion mark) (selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining frame parentRegion childRegion mark)).assignment source=
      selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) source := by
  let sums := selfcoreOriginalNodeMSourcePinnedSumShooterLabels state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let literal := selfcoreOriginalNodeMSourceLiteralShooterLabels state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  have forwards : ∀ code,sums.forward code=literal.forward code := by
    intro code
    apply Subtype.ext
    apply Subtype.ext
    exact selfcore_original_node_M_source_literal_sum_ALL_forward state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) code
  have backwards := backwardSame sums literal forwards source
  have recovered := selfcore_original_node_M_source_pinned_WHOLE_minimum_assignment state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) source
  let assignment := Sum.elim (selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame))
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1)
      (selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat (remaining.length+1) frame parentRegion childRegion))
  have result := (congrArg assignment backwards).symm.trans recovered.symm
  dsimp only [selfcoreLiteralNativeChainAdvance,selfcoreOriginalNodeMLiteralChildState,
    selfcoreOriginalNodeMLiteralExtractedChoice]
  exact result

end
end ReducibleFlow.Formal

