module
public import SelfcoreOriginalTerminalTaggedStateIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public theorem shooterTrans {A B C : Type}
    {E : Option A → Option A → Prop} {F : Option B → Option B → Prop} {G : Option C → Option C → Prop}
    (first : GraphIso E F) (second : GraphIso F G)
    (firstFresh : first.forward none=none) (secondFresh : second.forward none=none)
    (fresh : (first.trans second).forward none=none) (a : {a : A // E (some a) none}) :
    (selfcoreReturnIsoShooterLabels (first.trans second) fresh).forward a=
      (selfcoreReturnIsoShooterLabels second secondFresh).forward
        ((selfcoreReturnIsoShooterLabels first firstFresh).forward a) := by
  have whole := selfcore_return_iso_shooter_ALL_forward_physical_coordinates (first.trans second) fresh a
  have one := selfcore_return_iso_shooter_ALL_forward_physical_coordinates first firstFresh a
  have two := selfcore_return_iso_shooter_ALL_forward_physical_coordinates second secondFresh
    ((selfcoreReturnIsoShooterLabels first firstFresh).forward a)
  apply Subtype.ext
  apply Option.some.inj
  exact whole.symm.trans ((congrArg second.forward one).trans two)

public theorem rootFromFresh {A B : Type} {a : A} {b : B}
    (first : SelfcoreTowerReturnGraph A a) (second : SelfcoreTowerReturnGraph B b)
    (iso : GraphIso first.graph.val second.graph.val) (fresh : iso.forward none=none) :
    iso.forward (some a)=some b := by
  have coordinate := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh a
  have edge := (iso.edge_iff none (some a)).mp ((first.returnRow a).mpr rfl)
  rw [fresh,coordinate] at edge
  exact coordinate.trans (congrArg some ((second.returnRow _).mp edge))

noncomputable def SelfcoreNativeChainStateIso.trans {parts : Nat}
    {first second third : SelfcoreNativeChainState parts}
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third) :
    SelfcoreNativeChainStateIso first third := by
  have fresh : (one.graph.trans two.graph).forward none=none :=
    (congrArg two.graph.forward one.fresh).trans two.fresh
  refine ⟨one.graph.trans two.graph,fresh,
    (congrArg two.graph.forward one.root).trans two.root,
    (congrArg two.graph.forward one.mark).trans two.mark,?_⟩
  intro a
  have rows := shooterTrans one.graph two.graph one.fresh two.fresh fresh a
  exact (congrArg third.assignment rows).trans
    ((two.minimum ((selfcoreReturnIsoShooterLabels one.graph one.fresh).forward a)).trans (one.minimum a))

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
    (localLoopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame state (remaining.length+2))
    (parentRegion : frame.region (remaining.length+1)=node.region)
    (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
    (mark : {a : state.carrier // node.region a})
    (member : markedLevelLabel (node.returnState state) (some mark)=q)

public noncomputable def childMark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q := ⟨some mark,member⟩

noncomputable def selfcoreOriginalNodeMActualAdvance :=
  selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining
    (selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining frame parentRegion childRegion
      (childMark state node q mark member))
    (selfcoreOriginalNodeMLiteralExtractedChoice state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion
      (childMark state node q mark member))

noncomputable def selfcoreOriginalNodeMParentActualAdvanceGraphIso :
    GraphIso (node.returnState state).relation
      (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).returned.graph.val := by
  dsimp only [selfcoreOriginalNodeMActualAdvance,selfcoreLiteralNativeChainAdvance,
    selfcoreOriginalNodeMLiteralChildState,selfcoreOriginalNodeMLiteralExtractedChoice]
  exact selfcoreOriginalNodeMToSourcePinnedGraphIso state node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)

theorem selfcore_original_node_M_parent_actual_advance_fresh :
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward none=none := by
  have original := selfcore_original_node_M_return_reconstruction_original_fresh_return state node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  change (selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward
      ((selfcoreOriginalNodeMNativeReturnGraphIso state node valid localLoopless q singleton different fat
        (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward none)=none
  rw [original]
  rfl

include loopless in
theorem selfcore_original_node_M_parent_actual_advance_root :
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward
      (some node.entry)=some (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).point :=
  rootFromFresh (selfcoreOriginalNodePhysicalReturnAlphabet state loopless node)
    (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).returned
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
    (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)

theorem selfcore_original_node_M_parent_actual_advance_mark :
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward (some mark)=some (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).mark := by
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q :=
    ⟨markedLevelEntry (node.returnState state) q,(marked_level_entry_spec (node.returnState state) q).1⟩
  let r := markedLevelLabel (node.returnState state) none
  have noFresh : r≠q := by
    intro same
    obtain ⟨a,marked,found⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (found.trans same.symm)
    rw [fresh] at marked
    exact marked
  let oldMark : {a : SelfcoreNativeOneChildCarrier (MarkedLevelVertex (node.returnState state)) q
      (SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) // a≠selfcoreNativeOneChildEntry q point r} :=
    ⟨.inr (childMark state node q mark member),by
      intro same
      have labels := congrArg (selfcoreNativeOneChildLabel q) same
      change q=selfcoreNativeOneChildLabel q (selfcoreNativeOneChildEntry q point r) at labels
      rw [selfcore_native_one_child_ALL_entries_exact] at labels
      exact noFresh labels.symm⟩
  let first := selfcoreOriginalNodeMNativeReturnGraphIso state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let second := selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  have coordinate := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) (some mark)
  have labelEq : (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState state))
      (markedLevelEntry (node.returnState state)) (fun a => (marked_level_entry_spec (node.returnState state) a).1) q singleton).forward (some mark)=
      .inr (childMark state node q mark member) := by
    simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_left member]
    rfl
  have firstMark : first.forward (some mark)=some oldMark :=
    coordinate.trans ((congrArg (levelReturnEncode (selfcoreNativeOneChildEntry q point r)) labelEq).trans
      (level_return_encode_survivor _ oldMark))
  change second.forward (first.forward (some mark))=some (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).mark
  rw [firstMark]
  rfl

public theorem parentShooterJoin
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
      (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)).forward source=
    (selfcoreOriginalNodeMSourcePinnedParentRows state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward
      ((selfcoreOriginalNodeNativeParentShooterLabels state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward source) := by
  let first := selfcoreOriginalNodeMNativeReturnGraphIso state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let second := selfcoreOriginalNodeMNativeToSourcePinnedGraphIso state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let firstFresh := selfcore_original_node_M_return_reconstruction_original_fresh_return state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let secondFresh := selfcore_original_node_M_native_to_source_pinned_fresh state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let firstRows := selfcoreReturnIsoShooterLabels first firstFresh
  let secondRows := selfcoreReturnIsoShooterLabels second secondFresh
  let rows := selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member) (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
  have one := selfcore_return_iso_shooter_ALL_forward_physical_coordinates first firstFresh source
  have two := selfcore_return_iso_shooter_ALL_forward_physical_coordinates second secondFresh (firstRows.forward source)
  have whole := selfcore_return_iso_shooter_ALL_forward_physical_coordinates
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
    (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member) source
  have composed : (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward
    (some source.val)=second.forward (first.forward (some source.val)) := rfl
  have joined : rows.forward source=secondRows.forward (firstRows.forward source) :=
    Subtype.ext (Option.some.inj (whole.symm.trans (composed.trans ((congrArg second.forward one).trans two))))
  exact joined

public theorem parentMinimumLegacy
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).assignment ((selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member) (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)).forward source)=
      selfcoreOriginalNodeParentMinimumAssignment state node (remaining.length+1) frame parentRegion source := by
  let firstRows := selfcoreOriginalNodeNativeParentShooterLabels state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  let rows := selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
    (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)
  have joined := parentShooterJoin state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member source
  have actual := selfcore_original_node_literal_actual_advance_ALL_parent_minimum_getters
    state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion
      (childMark state node q mark member) (rows.forward source)
  have middle := selfcore_original_node_M_source_pinned_ALL_minimum_getters state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) (firstRows.forward source)
  have original : selfcoreOriginalNodeNativeParentMinimumAssignment state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) (firstRows.forward source)=
      selfcoreOriginalNodeParentMinimumAssignment state node (remaining.length+1) frame parentRegion source := by
    exact congrArg (selfcoreOriginalNodeParentMinimumAssignment state node (remaining.length+1) frame parentRegion)
      (firstRows.left_inverse source)
  exact actual.trans ((congrArg
    (selfcoreOriginalNodeMSourcePinnedParentMinimumAssignment state node valid localLoopless q singleton different fat (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)) joined).trans
      (middle.trans original))

theorem selfcore_original_node_M_parent_actual_advance_ALL_minimum_getters
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).assignment ((selfcoreReturnIsoShooterLabels (selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member) (selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member)).forward source)=
      selfcoreOriginalNodeFrameMinimumAssignment state node frame (remaining.length+1) (by omega) parentRegion source :=
  (parentMinimumLegacy state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member source).trans
    (selfcore_original_node_frame_minimum_successor_exact state node (remaining.length+1) frame parentRegion source).symm

noncomputable def selfcoreOriginalNodeMParentActualAdvanceTaggedIso :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark)
      (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member) :=
  ⟨selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member,
    selfcore_original_node_M_parent_actual_advance_fresh state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member,
    selfcore_original_node_M_parent_actual_advance_root state loopless node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member,
    selfcore_original_node_M_parent_actual_advance_mark state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member,
    selfcore_original_node_M_parent_actual_advance_ALL_minimum_getters state node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member⟩

end
end ReducibleFlow.Formal

