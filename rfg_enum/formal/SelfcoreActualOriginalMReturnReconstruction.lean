module
public import SelfcoreActualOriginalMPrimitive

@[expose] public section

/-! Actual extracted M return steps reconstruct the ENTIRE original augmented
parent graph with explicit inverse physical coordinates, not an assumed graph. -/
namespace ReducibleFlow.Formal
open Classical
section
variable
    (state : MarkedStrongState.{0}) (block : MarkedPeelBlock state) (valid : state.AllMarksValid)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (block.returnState state) a=r →
      a=markedLevelEntry (block.returnState state) r)
    (different : q≠markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q)
    (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (parentRegion : frame.region d=block.region)
    (childRegion : frame.region (d+1)=markedTowerReturnPhysicalChild state block q)
    (previous : List (List Nat × Nat))

noncomputable def selfcoreActualOriginalMNativeReturn :
  SelfcoreTowerReturnGraph
    {a : SelfcoreNativeOneChildCarrier (MarkedLevelVertex (block.returnState state)) q
      (SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q) //
      a≠selfcoreNativeOneChildEntry q
        (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
          SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
        (markedLevelLabel (block.returnState state) none)}
    ⟨selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
      (markedLevelLabel (block.returnState state) (block.returnState state).header),by
      intro same
      have equal := congrArg (selfcoreNativeOneChildLabel q) same
      rw [selfcore_native_one_child_ALL_entries_exact,selfcore_native_one_child_ALL_entries_exact] at equal
      exact marked_level_return_header_different state block equal⟩ :=

  let h := markedLevelLabel (block.returnState state) (block.returnState state).header
  let r := markedLevelLabel (block.returnState state) none
  let noFresh : r≠q := by
    have unmarked := ((markedLevelPhysicalReturnSpec state block).proper _ rfl).2
    intro same
    apply unmarked
    change MarkedLevelRoots (block.returnState state) r
    rw [same]
    exact fat.2
  let targets := markedLevelVertices (block.returnState state)
  let body := subtypeListing (block.returnState state).vertices (fun a => markedLevelLabel (block.returnState state) a=q)
  let point : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q :=
    ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
  let primitive := selfcoreActualOriginalMPrimitive state block valid q fat
  let returned := selfcoreActualOriginalMChildReturn state block loopless q
  let assignment := selfcoreActualOriginalMMinimumAssignment state block loopless q different fat d frame parentRegion childRegion
  let graph := selfcoreActualOriginalMCanonicalGraph state block loopless q singleton
  let childReturn := selfcore_actual_original_M_canonical_child_return_ALL_native_cells state block loopless q singleton
  let shots := selfcore_actual_original_M_native_carrier_ALL_minimum_physical_return_shots
    state block loopless q singleton different fat d frame parentRegion childRegion
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    q r noFresh body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).2.2 assignment shots previous
  let matrix := selfcoreActualOriginalMExtractedRawMatrix state block valid loopless q singleton different fat d frame parentRegion childRegion previous
  selfcoreIndependentCountedReturnStep h q r different
    (marked_level_return_header_different state block) noFresh targets body point primitive returned
    d assignment previous guarded matrix

noncomputable def selfcoreActualOriginalMNativeReturnGraphIso :
  GraphIso (block.returnState state).relation
    (selfcoreActualOriginalMNativeReturn state block valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val := by
  let h := markedLevelLabel (block.returnState state) (block.returnState state).header
  let r := markedLevelLabel (block.returnState state) none
  let noFresh : r≠q := by
    have unmarked := ((markedLevelPhysicalReturnSpec state block).proper _ rfl).2
    intro same
    apply unmarked
    change MarkedLevelRoots (block.returnState state) r
    rw [same]
    exact fat.2
  let targets := markedLevelVertices (block.returnState state)
  let body := subtypeListing (block.returnState state).vertices (fun a => markedLevelLabel (block.returnState state) a=q)
  let point : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q :=
    ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
  let primitive := selfcoreActualOriginalMPrimitive state block valid q fat
  let returned := selfcoreActualOriginalMChildReturn state block loopless q
  let assignment := selfcoreActualOriginalMMinimumAssignment state block loopless q different fat d frame parentRegion childRegion
  let graph := selfcoreActualOriginalMCanonicalGraph state block loopless q singleton
  let childReturn := selfcore_actual_original_M_canonical_child_return_ALL_native_cells state block loopless q singleton
  let shots := selfcore_actual_original_M_native_carrier_ALL_minimum_physical_return_shots
    state block loopless q singleton different fat d frame parentRegion childRegion
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    q r noFresh body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val q r).2.2 assignment shots previous
  let matrix := selfcoreActualOriginalMExtractedRawMatrix state block valid loopless q singleton different fat d frame parentRegion childRegion previous
  let entryIn := selfcore_native_one_child_ALL_entries_exact q point
  let vertices := sumListing (subtypeListing targets (fun a => a≠q)) body
  let nativeLevel := selfcorePrimitiveMNativeLevel h q r different
    (marked_level_return_header_different state block) noFresh primitive
  let exitFrame := selfcoreIndependentCountedMOriginalFrame h q r targets body point primitive returned d assignment previous guarded
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h q r different
    (marked_level_return_header_different state block) noFresh targets body point primitive returned d assignment previous guarded).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn
    (selfcoreTowerExitMatricesToReturnChoices exitFrame matrices)
  have physical := selfcoreNativeExpandedReturnIso entryIn h r (fun a => a=q) nativeLevel data
    (selfcore_native_one_child_ALL_other_cells_are_singletons q point r noFresh)
  change GraphIso (singleEntryInflationRelation data)
    (selfcoreActualOriginalMNativeReturn state block valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val at physical
  let original := selfcoreOriginalMGraphInLiteralFrame h q r noFresh targets body point primitive returned
    d assignment previous guarded graph childReturn shots
  have recovered := selfcore_independent_M_original_extract_assemble_ALL_graph_edges h q r different
    (marked_level_return_header_different state block) noFresh targets body point primitive returned
    d assignment previous guarded original
  change singleEntryInflationRelation data=graph.val at recovered
  let adapted : GraphIso graph.val
      (selfcoreActualOriginalMNativeReturn state block valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val := {
    forward := physical.forward
    backward := physical.backward
    left_inverse := physical.left_inverse
    right_inverse := physical.right_inverse
    edge_iff := by
      intro a b
      have edge := physical.edge_iff a b
      have cells := congrFun (congrFun recovered a) b
      exact (Iff.of_eq cells).symm.trans edge }
  exact GraphIso.trans
    (selfcoreCanonicalOneChildPhysicalGraphIso (markedLevelLabel (block.returnState state))
      (markedLevelEntry (block.returnState state)) (fun a => (marked_level_entry_spec (block.returnState state) a).1)
      q singleton (block.returnState state).relation) adapted

theorem selfcore_actual_original_M_return_reconstruction_ALL_physical_coordinates
    (v : (block.returnState state).carrier) :
  (selfcoreActualOriginalMNativeReturnGraphIso state block valid loopless q singleton different fat d frame parentRegion childRegion previous).forward v=
    levelReturnEncode (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
      (markedLevelLabel (block.returnState state) none)) ((selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (block.returnState state))
      (markedLevelEntry (block.returnState state)) (fun a => (marked_level_entry_spec (block.returnState state) a).1) q singleton).forward v) := rfl

theorem selfcore_actual_original_M_return_reconstruction_original_fresh_return :
  (selfcoreActualOriginalMNativeReturnGraphIso state block valid loopless q singleton different fat d frame parentRegion childRegion previous).forward none=none := by
  let point : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q :=
    ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
  let returned := selfcoreNativeOneChildEntry q point (markedLevelLabel (block.returnState state) none)
  have entry := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun a => (marked_level_entry_spec (block.returnState state) a).1) q singleton
    (markedLevelLabel (block.returnState state) none)
  rw [marked_tower_return_entry_fresh state block] at entry
  have coordinate := selfcore_actual_original_M_return_reconstruction_ALL_physical_coordinates
    state block valid loopless q singleton different fat d frame parentRegion childRegion previous none
  exact coordinate.trans ((congrArg (levelReturnEncode returned) entry).trans (level_return_encode_return returned))

theorem selfcore_actual_original_M_return_reconstruction_original_header :
  Option.map Subtype.val
    ((selfcoreActualOriginalMNativeReturnGraphIso state block valid loopless q singleton different fat d frame parentRegion childRegion previous).forward
      (block.returnState state).header)=
    some (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q)
      (markedLevelLabel (block.returnState state) (block.returnState state).header)) := by
  let point : SelfcoreTowerCell (markedLevelLabel (block.returnState state)) q :=
    ⟨markedLevelEntry (block.returnState state) q,(marked_level_entry_spec (block.returnState state) q).1⟩
  let returned := selfcoreNativeOneChildEntry q point (markedLevelLabel (block.returnState state) none)
  let root := selfcoreNativeOneChildEntry q point
    (markedLevelLabel (block.returnState state) (block.returnState state).header)
  have entry := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (block.returnState state)) (markedLevelEntry (block.returnState state))
    (fun a => (marked_level_entry_spec (block.returnState state) a).1) q singleton
    (markedLevelLabel (block.returnState state) (block.returnState state).header)
  rw [marked_level_entry_root] at entry
  have coordinate := selfcore_actual_original_M_return_reconstruction_ALL_physical_coordinates
    state block valid loopless q singleton different fat d frame parentRegion childRegion previous (block.returnState state).header
  have physical := coordinate.trans (congrArg (levelReturnEncode returned) entry)
  have different : root≠returned := by
    intro same
    have equal := congrArg (selfcoreNativeOneChildLabel q) same
    change selfcoreNativeOneChildLabel q (selfcoreNativeOneChildEntry q point _)=
      selfcoreNativeOneChildLabel q (selfcoreNativeOneChildEntry q point _) at equal
    rw [selfcore_native_one_child_ALL_entries_exact,selfcore_native_one_child_ALL_entries_exact] at equal
    exact marked_level_return_header_different state block equal
  have decoded := congrArg (Option.map Subtype.val) physical
  have encoded : Option.map Subtype.val (levelReturnEncode returned root)=some root := by
    simp only [levelReturnEncode,dite_eq_left different,Option.map_some]
  exact decoded.trans encoded

end
end ReducibleFlow.Formal

