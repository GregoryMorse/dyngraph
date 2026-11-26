module
public import SelfcoreOriginalNodeMRawExtraction

@[expose] public section

/-! At ANY original hierarchy node, extracted native M steps reconstruct its
ENTIRE augmented graph with both inverse maps and every physical coordinate.
Global minimum tags are retained; no top-header escape premise is used. -/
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

noncomputable def selfcoreOriginalNodeMNativeReturn :
  SelfcoreTowerReturnGraph
    {a : SelfcoreNativeOneChildCarrier (MarkedLevelVertex (node.returnState state)) q
      (SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) //
      a≠selfcoreNativeOneChildEntry q
        (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
          SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
        (markedLevelLabel (node.returnState state) none)}
    ⟨selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      (markedLevelLabel (node.returnState state) (node.returnState state).header),by
      intro same
      have equal := congrArg (selfcoreNativeOneChildLabel q) same
      rw [selfcore_native_one_child_ALL_entries_exact,selfcore_native_one_child_ALL_entries_exact] at equal
      exact selfcore_original_node_physical_return_header_different state node equal⟩ :=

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
  selfcoreIndependentCountedReturnStep h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned
    d assignment previous guarded matrix

noncomputable def selfcoreOriginalNodeMNativeReturnGraphIso :
  GraphIso (node.returnState state).relation
    (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val := by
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
  let entryIn := selfcore_native_one_child_ALL_entries_exact q point
  let vertices := sumListing (subtypeListing targets (fun a => a≠q)) body
  let nativeLevel := selfcorePrimitiveMNativeLevel h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh primitive
  let exitFrame := selfcoreIndependentCountedMOriginalFrame h q r targets body point primitive returned d assignment previous guarded
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned d assignment previous guarded).forward matrix
  let data := selfcoreTowerReturnChoicesToInflationData vertices entryIn
    (selfcoreTowerExitMatricesToReturnChoices exitFrame matrices)
  have physical := selfcoreNativeExpandedReturnIso entryIn h r (fun a => a=q) nativeLevel data
    (selfcore_native_one_child_ALL_other_cells_are_singletons q point r noFresh)
  change GraphIso (singleEntryInflationRelation data)
    (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val at physical
  let original := selfcoreOriginalMGraphInLiteralFrame h q r noFresh targets body point primitive returned
    d assignment previous guarded graph childReturn shots
  have recovered := selfcore_independent_M_original_extract_assemble_ALL_graph_edges h q r different
    (selfcore_original_node_physical_return_header_different state node) noFresh targets body point primitive returned
    d assignment previous guarded original
  change singleEntryInflationRelation data=graph.val at recovered
  let adapted : GraphIso graph.val
      (selfcoreOriginalNodeMNativeReturn state node valid loopless q singleton different fat d frame parentRegion childRegion previous).graph.val := {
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
    (selfcoreCanonicalOneChildPhysicalGraphIso (markedLevelLabel (node.returnState state))
      (markedLevelEntry (node.returnState state)) (fun a => (marked_level_entry_spec (node.returnState state) a).1)
      q singleton (node.returnState state).relation) adapted

theorem selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates
    (v : (node.returnState state).carrier) :
  (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward v=
    levelReturnEncode (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      (markedLevelLabel (node.returnState state) none)) ((selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState state))
      (markedLevelEntry (node.returnState state)) (fun a => (marked_level_entry_spec (node.returnState state) a).1) q singleton).forward v) := rfl

theorem selfcore_original_node_M_return_reconstruction_original_fresh_return :
  (selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward none=none := by
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  let returned := selfcoreNativeOneChildEntry q point (markedLevelLabel (node.returnState state) none)
  have entry := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun a => (marked_level_entry_spec (node.returnState state) a).1) q singleton
    (markedLevelLabel (node.returnState state) none)
  rw [selfcore_original_node_physical_return_entry_fresh state node] at entry
  have coordinate := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates
    state node valid loopless q singleton different fat d frame parentRegion childRegion previous none
  exact coordinate.trans ((congrArg (levelReturnEncode returned) entry).trans (level_return_encode_return returned))

theorem selfcore_original_node_M_return_reconstruction_original_header :
  Option.map Subtype.val
    ((selfcoreOriginalNodeMNativeReturnGraphIso state node valid loopless q singleton different fat d frame parentRegion childRegion previous).forward
      (node.returnState state).header)=
    some (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩ :
        SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)
      (markedLevelLabel (node.returnState state) (node.returnState state).header)) := by
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  let returned := selfcoreNativeOneChildEntry q point (markedLevelLabel (node.returnState state) none)
  let root := selfcoreNativeOneChildEntry q point
    (markedLevelLabel (node.returnState state) (node.returnState state).header)
  have entry := selfcore_canonical_one_child_physical_ALL_original_entries_exact
    (markedLevelLabel (node.returnState state)) (markedLevelEntry (node.returnState state))
    (fun a => (marked_level_entry_spec (node.returnState state) a).1) q singleton
    (markedLevelLabel (node.returnState state) (node.returnState state).header)
  rw [marked_level_entry_root] at entry
  have coordinate := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates
    state node valid loopless q singleton different fat d frame parentRegion childRegion previous (node.returnState state).header
  have physical := coordinate.trans (congrArg (levelReturnEncode returned) entry)
  have different : root≠returned := by
    intro same
    have equal := congrArg (selfcoreNativeOneChildLabel q) same
    change selfcoreNativeOneChildLabel q (selfcoreNativeOneChildEntry q point _)=
      selfcoreNativeOneChildLabel q (selfcoreNativeOneChildEntry q point _) at equal
    rw [selfcore_native_one_child_ALL_entries_exact,selfcore_native_one_child_ALL_entries_exact] at equal
    exact selfcore_original_node_physical_return_header_different state node equal
  have decoded := congrArg (Option.map Subtype.val) physical
  have encoded : Option.map Subtype.val (levelReturnEncode returned root)=some root := by
    simp only [levelReturnEncode,dite_eq_left different,Option.map_some]
  exact decoded.trans encoded

end
end ReducibleFlow.Formal

