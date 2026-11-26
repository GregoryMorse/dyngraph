module
public import SelfcoreOriginalMExtractionFrameNaturality

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
theorem selfcore_original_M_matrix_target_transport_mask_congruence
    {R S C : Type} (labels : LabelIso R S) (first second : C → Prop) (masks : first=second)
    (firstMatrix : ExitLiftEdges R C first) (secondMatrix : ExitLiftEdges R C second)
    (matrices : HEq firstMatrix secondMatrix) :
    HEq ((selfcoreMSourceIncidenceTargetLabels labels first).forward firstMatrix)
      ((selfcoreMSourceIncidenceTargetLabels labels second).forward secondMatrix) := by
  cases masks
  cases eq_of_heq matrices
  rfl

theorem selfcore_original_M_literal_choice_components_congruence
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2)) (states : first=second)
    (firstChoice : selfcoreLiteralNativeChainChoice level remaining first)
    (secondChoice : selfcoreLiteralNativeChainChoice level remaining second)
    (current : firstChoice.fst=secondChoice.fst) (matrix : HEq firstChoice.snd.val secondChoice.snd.val) :
    HEq firstChoice secondChoice := by
  cases states
  apply heq_of_eq
  apply Sigma.ext current
  exact heq_of_eq (Subtype.ext (eq_of_heq matrix))

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
  (valid : (node.returnState state).AllMarksValid)
  (loopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (d : Nat) (first second : TowerPhysicalAncestorFrame state (d+1))
  (firstParent : first.region d=node.region) (secondParent : second.region d=node.region)
  (firstChild : first.region (d+1)=originalTowerChildRegion state node q)
  (secondChild : second.region (d+1)=originalTowerChildRegion state node q)
  (previous : List (List Nat × Nat))
  (common : ∀ j,j≤d+1 → first.region j=second.region j)

include common in
theorem selfcore_original_M_parent_ENTIRE_minimum_assignment_common_frames :
    selfcoreOriginalNodeParentMinimumAssignment state node d first firstParent=
      selfcoreOriginalNodeParentMinimumAssignment state node d second secondParent := by
  funext source
  exact (selfcore_original_node_frame_minimum_successor_exact state node d first firstParent source).symm.trans
    ((selfcore_original_node_frame_minimum_ALL_common_prefixes state node first second d (by omega) (by omega)
      firstParent secondParent (fun j bound => common j (by omega)) source).trans
      (selfcore_original_node_frame_minimum_successor_exact state node d second secondParent source))

include common in
theorem selfcore_original_M_source_pinned_ENTIRE_current_assignment_common_frames :
    selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d first firstParent firstChild previous=
      selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment state node valid loopless q singleton different fat d second secondParent secondChild previous := by
  have parents := selfcore_original_M_parent_ENTIRE_minimum_assignment_common_frames state node d first second firstParent secondParent common
  funext source
  unfold selfcoreOriginalNodeMSourcePinnedCurrentMinimumAssignment
  change selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d first firstParent firstChild previous _=
    selfcoreOriginalNodeMActualCurrentMinimumAssignment state node valid loopless q singleton different fat d second secondParent secondChild previous _
  unfold selfcoreOriginalNodeMActualCurrentMinimumAssignment selfcoreOriginalNodeNativeParentMinimumAssignment
  rw [parents]
  apply congrArg (selfcoreOriginalNodeParentMinimumAssignment state node d second secondParent)
  apply Subtype.ext
  apply Subtype.ext
  rfl

end

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
  (valid : (node.returnState state).AllMarksValid) (loopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (remaining : List SelfcoreLiteralMLevel)
  (first second : TowerPhysicalAncestorFrame state (remaining.length+2))
  (firstParent : first.region (remaining.length+1)=node.region)
  (secondParent : second.region (remaining.length+1)=node.region)
  (firstChild : first.region (remaining.length+2)=originalTowerChildRegion state node q)
  (secondChild : second.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)

include different fat in
theorem selfcore_original_M_ENTIRE_literal_choice_common_frames
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    HEq (selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining first firstParent firstChild mark)
      (selfcoreOriginalNodeMLiteralExtractedChoice state node valid loopless q singleton different fat remaining second secondParent secondChild mark) := by
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state node loopless q different fat
    (remaining.length+1) first second firstParent secondParent firstChild secondChild common
  have states : selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining first firstParent firstChild mark=
      selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining second secondParent secondChild mark := by
    dsimp only [selfcoreOriginalNodeMLiteralChildState]
    rw [assignments]
  apply selfcore_original_M_literal_choice_components_congruence _ _ _ _ states
  · exact selfcore_original_M_source_pinned_ENTIRE_current_assignment_common_frames state node valid loopless q singleton different fat
      (remaining.length+1) first second firstParent secondParent firstChild secondChild (remaining.map selfcoreLiteralMLevelFrame) common
  · have matrices := selfcore_original_M_ENTIRE_raw_matrix_common_frames state node loopless q different fat (remaining.length+1)
      first second firstParent secondParent firstChild secondChild valid singleton (remaining.map selfcoreLiteralMLevelFrame) common
    unfold selfcoreOriginalNodeMLiteralExtractedChoice
    dsimp only
    apply selfcore_original_M_matrix_target_transport_mask_congruence
    · exact congrArg (fun f => fun a => ¬ (f a).val<remaining.length+1) assignments
    · exact matrices

end
end ReducibleFlow.Formal

