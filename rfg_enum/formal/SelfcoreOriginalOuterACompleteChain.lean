module
public import SelfcoreCountedAChildWholePhysicalIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public def nodeReturnEqualityIso (state : MarkedStrongState.{0})
    (loopless : Loopless state.relation) (first second : OriginalTowerReturnNode state)
    (same : first=second) :
    GraphIso (selfcoreOriginalNodePhysicalReturnAlphabet state loopless first).graph.val
      (selfcoreOriginalNodePhysicalReturnAlphabet state loopless second).graph.val := by
  cases same
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

public theorem nodeReturnEqualityIsoFresh (state : MarkedStrongState.{0})
    (loopless : Loopless state.relation) (first second : OriginalTowerReturnNode state)
    (same : first=second) : (nodeReturnEqualityIso state loopless first second same).forward none=none := by
  cases same
  rfl

public theorem nodeReturnEqualityIsoEntry (state : MarkedStrongState.{0})
    (loopless : Loopless state.relation) (first second : OriginalTowerReturnNode state)
    (same : first=second) :
    (nodeReturnEqualityIso state loopless first second same).forward (some first.entry)=some second.entry := by
  cases same
  rfl

public theorem nodeReturnEqualityIsoSome (state : MarkedStrongState.{0})
    (loopless : Loopless state.relation) (first second : OriginalTowerReturnNode state)
    (same : first=second) (a : {v // first.region v}) (b : {v // second.region v}) (values : a.val=b.val) :
    (nodeReturnEqualityIso state loopless first second same).forward (some a)=some b := by
  cases same
  have equal : a=b := Subtype.ext values
  cases equal
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

noncomputable def selfcoreOriginalOuterACompleteNativeChild :=
  selfcoreLiteralNativeChainProduce
    (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
    (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion)
    (selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterACompleteChildGraphIso :
    GraphIso (selfcoreOriginalOuterAChildReturn state loopless m terminal least).graph.val
      (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).returned.graph.val :=
  (nodeReturnEqualityIso state loopless
    (originalTowerLevelChildNode state (markedLevelLabel state m)
      (selfcore_original_outer_A_marked_child_proper state m terminal least))
    (selfcoreOriginalAncestorNode state frame 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega))
    (selfcore_original_outer_A_FIRST_actual_node_is_original_child state m terminal least frame finalRegion).symm).trans
    (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph

theorem selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates :
    (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward none=none ∧
    (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward
      (some (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
        SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m)))=
      some (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).point := by
  let first := originalTowerLevelChildNode state (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
  let second := selfcoreOriginalAncestorNode state frame 1 (by omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)
  let same : first=second := (selfcore_original_outer_A_FIRST_actual_node_is_original_child state m terminal least frame finalRegion).symm
  have fresh := nodeReturnEqualityIsoFresh state loopless first second same
  have root := nodeReturnEqualityIsoEntry state loopless first second same
  let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
  constructor
  · exact (congrArg recovered.graph.forward fresh).trans recovered.fresh
  · exact (congrArg recovered.graph.forward root).trans recovered.root

theorem selfcore_original_outer_A_COMPLETE_child_original_mark_coordinate :
    (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward
      (some (⟨m,rfl⟩ : SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m)))=
      some (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).mark := by
  let first := originalTowerLevelChildNode state (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
  let second := selfcoreOriginalAncestorNode state frame 1 (by omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)
  let same : first=second := (selfcore_original_outer_A_FIRST_actual_node_is_original_child state m terminal least frame finalRegion).symm
  let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
  have point := nodeReturnEqualityIsoSome state loopless first second same ⟨m,rfl⟩
    (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)).mark rfl
  exact (congrArg recovered.graph.forward point).trans recovered.mark

noncomputable def selfcoreOriginalOuterACompleteExtractedMatrix :=
  (selfcoreCountedAChildMatrixLabels (selfcoreReturnIsoShooterLabels
    (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion)
    (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates state loopless shape valid m marked marks terminal least frame finalRegion).1)).forward
    (selfcoreOriginalOuterAExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterACompleteNativeGraph :=
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  selfcoreIndependentCountedAGraph (markedLevelLabel state state.header) (markedLevelLabel state m)
    (markedLevelVertices state) child.vertices child.point
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked) child.returned
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    (selfcoreOriginalOuterACompleteExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)

noncomputable def selfcoreOriginalOuterACompleteWholeGraphIso :
    GraphIso state.relation
      (selfcoreOriginalOuterACompleteNativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val := by
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  let iso := selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  have coordinates := selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates state loopless shape valid m marked marks terminal least frame finalRegion
  let substituted := selfcoreCountedAChildWholeNativeGraphIso
    (markedLevelLabel state state.header) (markedLevelLabel state m) (markedLevelVertices state)
    (subtypeListing state.vertices (fun a => markedLevelLabel state a=markedLevelLabel state m))
    (⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩ :
      SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (selfcoreOriginalOuterAPhysicalPrimitive state valid m marked)
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    (selfcoreOriginalOuterAExtractedMatrix state loopless shape valid m marked marks terminal least frame finalRegion)
    child.vertices child.point child.returned iso coordinates.1 coordinates.2
  exact (selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).trans substituted

theorem selfcore_original_outer_A_COMPLETE_whole_code_ALL_original_edges (a b : state.carrier) :
    state.relation a b ↔
      (selfcoreOriginalOuterACompleteNativeGraph state loopless shape valid m marked marks terminal least frame finalRegion).val
        ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a)
        ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward b) :=
  (selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).edge_iff a b

theorem selfcore_original_outer_A_COMPLETE_whole_code_BOTH_physical_inverse_maps :
    (∀ a,(selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward
      ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a)=a) ∧
    (∀ b,(selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward
      ((selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).backward b)=b) :=
  ⟨(selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).left_inverse,
    (selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).right_inverse⟩

theorem selfcore_original_outer_A_COMPLETE_whole_code_original_header_coordinate :
    (selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward state.header=
      selfcoreNativeOneChildEntry (markedLevelLabel state m)
        (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).point
        (markedLevelLabel state state.header) := by
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  let iso := selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  have coordinates := selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates state loopless shape valid m marked marks terminal least frame finalRegion
  let point : SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m) :=
    ⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩
  change (selfcoreCountedMChildExpandedCarrierLabels (markedLevelLabel state m) point
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least) child.point child.returned iso coordinates.1).forward
    ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward state.header)=_
  rw [selfcore_original_outer_A_actual_matrix_original_header_coordinate]
  exact selfcore_counted_M_child_expanded_ALL_entries (markedLevelLabel state m) point
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least) child.point child.returned iso coordinates.1 coordinates.2 _

theorem selfcore_original_outer_A_COMPLETE_whole_code_original_mark_coordinate :
    (selfcoreOriginalOuterACompleteWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward m=
      (.inr (selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion).mark) := by
  let child := selfcoreOriginalOuterACompleteNativeChild state loopless shape valid m marked marks terminal least frame finalRegion
  let iso := selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  have coordinates := selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates state loopless shape valid m marked marks terminal least frame finalRegion
  let point : SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m) :=
    ⟨markedLevelEntry state (markedLevelLabel state m),(marked_level_entry_spec state (markedLevelLabel state m)).1⟩
  change (selfcoreCountedMChildExpandedCarrierLabels (markedLevelLabel state m) point
    (selfcoreOriginalOuterAChildReturn state loopless m terminal least) child.point child.returned iso coordinates.1).forward
    ((selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward m)=_
  rw [selfcore_original_outer_A_actual_matrix_original_mark_coordinate]
  change Sum.inr ((selfcoreReturnIsoWholeBodyLabels iso coordinates.1).forward ⟨m,rfl⟩)=Sum.inr child.mark
  apply congrArg Sum.inr
  apply Option.some.inj
  exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso coordinates.1 ⟨m,rfl⟩).symm.trans
    (selfcore_original_outer_A_COMPLETE_child_original_mark_coordinate state loopless shape valid m marked marks terminal least frame finalRegion)

end
end ReducibleFlow.Formal

