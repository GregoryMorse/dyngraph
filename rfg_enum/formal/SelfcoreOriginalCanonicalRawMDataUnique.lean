module
public import SelfcoreOriginalMCurrentRowFrameNaturality

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- Actual unrelabeled extraction at one original node; no correctness fields. -/
noncomputable def selfcoreOriginalMarkedRawMData
    (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid) (loopless : Loopless (node.returnState state).relation)
    (m : state.carrier) (inside : node.region m)
    (singleton : ∀ r,r≠markedLevelLabel (node.returnState state) (some ⟨m,inside⟩) →
      ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
    (different : markedLevelLabel (node.returnState state) (some ⟨m,inside⟩)≠
      markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) (markedLevelLabel (node.returnState state) (some ⟨m,inside⟩)))
    (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame state (remaining.length+2))
    (parent : frame.region (remaining.length+1)=node.region)
    (child : frame.region (remaining.length+2)=originalTowerChildRegion state node
      (markedLevelLabel (node.returnState state) (some ⟨m,inside⟩))) :
    (level : SelfcoreLiteralMLevel) × (inner : SelfcoreNativeChainState (remaining.length+2)) ×
      selfcoreLiteralNativeChainChoice level remaining inner :=
  let q := markedLevelLabel (node.returnState state) (some ⟨m,inside⟩)
  let mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q := ⟨some ⟨m,inside⟩,rfl⟩
  ⟨selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat,
    selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining frame parent child mark,
    selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining frame parent child mark⟩

theorem selfcore_original_marked_raw_M_data_node_prefix_congruence
    (state : MarkedStrongState.{0}) (firstNode secondNode : OriginalTowerReturnNode state) (nodes : firstNode=secondNode)
    (firstValid : (firstNode.returnState state).AllMarksValid) (secondValid : (secondNode.returnState state).AllMarksValid)
    (firstLoopless : Loopless (firstNode.returnState state).relation) (secondLoopless : Loopless (secondNode.returnState state).relation)
    (m : state.carrier) (firstInside : firstNode.region m) (secondInside : secondNode.region m)
    (firstSingleton : ∀ r,r≠markedLevelLabel (firstNode.returnState state) (some ⟨m,firstInside⟩) →
      ∀ a,markedLevelLabel (firstNode.returnState state) a=r → a=markedLevelEntry (firstNode.returnState state) r)
    (secondSingleton : ∀ r,r≠markedLevelLabel (secondNode.returnState state) (some ⟨m,secondInside⟩) →
      ∀ a,markedLevelLabel (secondNode.returnState state) a=r → a=markedLevelEntry (secondNode.returnState state) r)
    (firstDifferent : markedLevelLabel (firstNode.returnState state) (some ⟨m,firstInside⟩)≠
      markedLevelLabel (firstNode.returnState state) (firstNode.returnState state).header)
    (secondDifferent : markedLevelLabel (secondNode.returnState state) (some ⟨m,secondInside⟩)≠
      markedLevelLabel (secondNode.returnState state) (secondNode.returnState state).header)
    (firstFat : MarkedLevelFatChild (firstNode.returnState state) (markedLevelLabel (firstNode.returnState state) (some ⟨m,firstInside⟩)))
    (secondFat : MarkedLevelFatChild (secondNode.returnState state) (markedLevelLabel (secondNode.returnState state) (some ⟨m,secondInside⟩)))
    (remaining : List SelfcoreLiteralMLevel) (first second : TowerPhysicalAncestorFrame state (remaining.length+2))
    (firstParent : first.region (remaining.length+1)=firstNode.region)
    (secondParent : second.region (remaining.length+1)=secondNode.region)
    (firstChild : first.region (remaining.length+2)=originalTowerChildRegion state firstNode
      (markedLevelLabel (firstNode.returnState state) (some ⟨m,firstInside⟩)))
    (secondChild : second.region (remaining.length+2)=originalTowerChildRegion state secondNode
      (markedLevelLabel (secondNode.returnState state) (some ⟨m,secondInside⟩)))
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    selfcoreOriginalMarkedRawMData state firstNode firstValid firstLoopless m firstInside firstSingleton firstDifferent firstFat remaining first firstParent firstChild=
      selfcoreOriginalMarkedRawMData state secondNode secondValid secondLoopless m secondInside secondSingleton secondDifferent secondFat remaining second secondParent secondChild := by
  cases nodes
  let q := markedLevelLabel (firstNode.returnState state) (some ⟨m,firstInside⟩)
  let mark : SelfcoreTowerCell (markedLevelLabel (firstNode.returnState state)) q := ⟨some ⟨m,firstInside⟩,rfl⟩
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state firstNode firstLoopless q firstDifferent firstFat
    (remaining.length+1) first second firstParent secondParent firstChild secondChild common
  have states : selfcoreOriginalNodeMLiteralChildState state firstNode firstLoopless q firstDifferent firstFat remaining first firstParent firstChild mark=
      selfcoreOriginalNodeMLiteralChildState state firstNode firstLoopless q firstDifferent firstFat remaining second secondParent secondChild mark := by
    dsimp only [selfcoreOriginalNodeMLiteralChildState]
    rw [assignments]
  have choices := selfcore_original_M_ENTIRE_literal_choice_common_frames state firstNode firstValid firstLoopless q firstSingleton firstDifferent firstFat
    remaining first second firstParent secondParent firstChild secondChild mark common
  unfold selfcoreOriginalMarkedRawMData
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Sigma.ext states choices)

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (finalRegion : frame.region depth=terminal.region)
  (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)

noncomputable def selfcoreOriginalCanonicalRawMData :
    (level : SelfcoreLiteralMLevel) × (inner : SelfcoreNativeChainState (remaining.length+2)) ×
      selfcoreLiteralNativeChainChoice level remaining inner := by
  let i := remaining.length+1
  let node := selfcoreOriginalAncestorNode state frame i (by omega) (by dsimp only [i]; omega)
  have inside : node.region m := tower_ancestor_frame_nested state frame i depth (by dsimp only [i]; omega) (by omega) m
    (finalRegion.symm ▸ least.2.1)
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega)
  have localLoopless : Loopless (node.returnState state).relation := by
    intro a edge
    cases a with
    | none => exact edge
    | some a => exact loopless a.val edge
  exact selfcoreOriginalMarkedRawMData state node
    (selfcore_original_ancestor_ALL_actual_marked_validity state valid m marked terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega))
    localLoopless m inside
    (selfcore_original_ancestor_ALL_other_cells_singleton state shape m marks terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega))
    (selfcore_original_ancestor_selected_child_proper state m terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega))
    (selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega))
    remaining (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) rfl
    (selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i (by omega) (by dsimp only [i]; omega)).symm

end

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region) (secondEnd : second.region secondDepth=secondTerminal.region)
  (remaining : List SelfcoreLiteralMLevel)
  (firstBound : remaining.length+2≤firstDepth) (secondBound : remaining.length+2≤secondDepth)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_ENTIRE_raw_M_data_independent_extraction_exact :
    selfcoreOriginalCanonicalRawMData state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd remaining firstBound=
      selfcoreOriginalCanonicalRawMData state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd remaining secondBound := by
  have terminals := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  have regions := firstEnd.trans ((congrArg OriginalTowerReturnNode.region terminals).trans secondEnd.symm)
  have nodes := selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd (remaining.length+1) (by omega) (by omega) (by omega)
  unfold selfcoreOriginalCanonicalRawMData
  dsimp only
  apply selfcore_original_marked_raw_M_data_node_prefix_congruence _ _ _ nodes
  intro j bound
  exact (tower_ancestor_same_terminal_prefix state first second regions j (by omega) (by omega)).1

end
end ReducibleFlow.Formal

