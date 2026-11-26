module
public import SelfcoreOriginalCanonicalNativeStepFactorization

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_reconstruction_cast_target_congruence {n : Nat}
    (s₁ s₂ a₁ a₂ b₁ b₂ : SelfcoreNativeChainState n)
    (sources : s₁=s₂) (olds : a₁=a₂) (news : b₁=b₂)
    (firstEq : a₁=b₁) (secondEq : a₂=b₂)
    (first : SelfcoreNativeChainStateIso s₁ a₁) (second : SelfcoreNativeChainStateIso s₂ a₂)
    (isos : HEq first second) :
    HEq (selfcoreReconstructionCastTarget s₁ a₁ b₁ firstEq first)
      (selfcoreReconstructionCastTarget s₂ a₂ b₂ secondEq second) := by
  cases sources
  cases olds
  cases news
  cases eq_of_heq isos
  rfl

theorem selfcore_reconstruction_cast_source_congruence {n : Nat}
    (a₁ a₂ b₁ b₂ t₁ t₂ : SelfcoreNativeChainState n)
    (olds : a₁=a₂) (news : b₁=b₂) (targets : t₁=t₂)
    (firstEq : a₁=b₁) (secondEq : a₂=b₂)
    (first : SelfcoreNativeChainStateIso a₁ t₁) (second : SelfcoreNativeChainStateIso a₂ t₂)
    (isos : HEq first second) :
    HEq (selfcoreReconstructionCastSource a₁ b₁ t₁ firstEq first)
      (selfcoreReconstructionCastSource a₂ b₂ t₂ secondEq second) := by
  cases olds
  cases news
  cases targets
  cases eq_of_heq isos
  rfl

theorem selfcore_reconstruction_tagged_iso_trans_congruence {n : Nat}
    (s₁ s₂ m₁ m₂ t₁ t₂ : SelfcoreNativeChainState n)
    (sources : s₁=s₂) (middles : m₁=m₂) (targets : t₁=t₂)
    (firstLeft : SelfcoreNativeChainStateIso s₁ m₁) (secondLeft : SelfcoreNativeChainStateIso s₂ m₂)
    (lefts : HEq firstLeft secondLeft)
    (firstRight : SelfcoreNativeChainStateIso m₁ t₁) (secondRight : SelfcoreNativeChainStateIso m₂ t₂)
    (rights : HEq firstRight secondRight) : HEq (firstLeft.trans firstRight) (secondLeft.trans secondRight) := by
  cases sources
  cases middles
  cases targets
  cases eq_of_heq lefts
  cases eq_of_heq rights
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
  (localLoopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (nextChild : next.region=originalTowerChildRegion state node q)
  (remaining : List SelfcoreLiteralMLevel) {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstBound : remaining.length+2≤firstDepth) (secondBound : remaining.length+2≤secondDepth)
  (firstParent : first.region (remaining.length+1)=node.region)
  (secondParent : second.region (remaining.length+1)=node.region)
  (firstChild : first.region (remaining.length+2)=originalTowerChildRegion state node q)
  (secondChild : second.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : {a : state.carrier // node.region a}) (member : markedLevelLabel (node.returnState state) (some mark)=q)
  (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j)

include common in
theorem selfcore_original_canonical_ENTIRE_next_state_common_frames :
    selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining first firstBound firstChild mark member=
      selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining second secondBound secondChild mark member := by
  apply selfcore_original_node_physical_state_common_frame_prefix_exact state loopless next first second
    (remaining.length+2) firstBound secondBound (firstChild.trans nextChild.symm) (secondChild.trans nextChild.symm) common

include common in
theorem selfcore_original_canonical_ENTIRE_literal_child_common_frames :
    selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining
      (selfcoreOriginalAncestorFramePrefix state first (remaining.length+2) firstBound) firstParent firstChild ⟨some mark,member⟩=
    selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining
      (selfcoreOriginalAncestorFramePrefix state second (remaining.length+2) secondBound) secondParent secondChild ⟨some mark,member⟩ := by
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state node localLoopless q different fat
    (remaining.length+1) (selfcoreOriginalAncestorFramePrefix state first (remaining.length+2) firstBound)
    (selfcoreOriginalAncestorFramePrefix state second (remaining.length+2) secondBound)
    firstParent secondParent firstChild secondChild common
  dsimp only [selfcoreOriginalNodeMLiteralChildState]
  rw [assignments]

include common in
theorem selfcore_original_canonical_ENTIRE_parent_to_raw_common_frames :
    HEq (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat
      remaining first firstBound firstParent firstChild mark member)
      (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat
      remaining second secondBound secondParent secondChild mark member) := by
  let fp := selfcoreOriginalAncestorFramePrefix state first (remaining.length+2) firstBound
  let sp := selfcoreOriginalAncestorFramePrefix state second (remaining.length+2) secondBound
  have olds := selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node fp sp
    (remaining.length+1) (by omega) (by omega) firstParent secondParent (fun j bound => common j (by omega)) mark
  have news := selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node first second
    (remaining.length+1) (by omega) (by omega) firstParent secondParent (fun j bound => common j (by omega)) mark
  have targets := selfcore_original_M_ENTIRE_actual_advance_common_frames state node localLoopless q different fat remaining
    fp sp firstParent secondParent firstChild secondChild valid singleton mark member common
  have isos := selfcore_original_M_parent_ENTIRE_tagged_iso_common_frames state node localLoopless q different fat remaining
    fp sp firstParent secondParent firstChild secondChild valid singleton loopless mark member common
  unfold selfcoreOriginalCanonicalParentToRawAdvanceIso
  dsimp only
  exact selfcore_reconstruction_cast_source_congruence _ _ _ _ _ _ olds news targets _ _ _ _ isos

variable (firstInner secondInner : SelfcoreNativeChainState (remaining.length+2)) (inners : firstInner=secondInner)
  (firstRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining first firstBound firstChild mark member) firstInner)
  (secondRecovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining second secondBound secondChild mark member) secondInner)
  (recoveries : HEq firstRecovered secondRecovered)

include common inners recoveries in
theorem selfcore_original_canonical_ENTIRE_child_to_inner_common_frames :
    HEq (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining
      first firstBound firstParent firstChild mark member firstInner firstRecovered)
    (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining
      second secondBound secondParent secondChild mark member secondInner secondRecovered) := by
  let fp := selfcoreOriginalAncestorFramePrefix state first (remaining.length+2) firstBound
  let sp := selfcoreOriginalAncestorFramePrefix state second (remaining.length+2) secondBound
  have sources := selfcore_original_canonical_ENTIRE_literal_child_common_frames state node localLoopless q different fat remaining
    first second firstBound secondBound firstParent secondParent firstChild secondChild mark member common
  have middles := selfcore_original_canonical_ENTIRE_next_state_common_frames state loopless node q fat next nextChild remaining
    first second firstBound secondBound firstChild secondChild mark member common
  have olds := selfcore_original_M_adjacent_ENTIRE_physical_state_common_frames state node localLoopless q different fat next nextChild
    remaining fp sp firstChild secondChild ⟨some mark,member⟩ common
  have isos := selfcore_original_M_adjacent_ENTIRE_tagged_iso_common_frames state node localLoopless q different fat next nextChild
    remaining fp sp firstParent secondParent firstChild secondChild ⟨some mark,member⟩ common
  unfold selfcoreOriginalCanonicalChildToInnerIso
  dsimp only
  apply selfcore_reconstruction_tagged_iso_trans_congruence _ _ _ _ _ _ sources middles inners
  · exact selfcore_reconstruction_cast_target_congruence _ _ _ _ _ _ sources olds middles _ _ _ _ isos
  · exact recoveries

include common inners recoveries in
theorem selfcore_original_canonical_ENTIRE_actual_native_step_common_frames :
    HEq (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild
      remaining first firstBound firstParent firstChild mark member firstInner firstRecovered)
    (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild
      remaining second secondBound secondParent secondChild mark member secondInner secondRecovered) := by
  rw [selfcore_original_canonical_ENTIRE_native_step_transport_factorization,
    selfcore_original_canonical_ENTIRE_native_step_transport_factorization]
  have parents := selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node first second
    (remaining.length+1) (by omega) (by omega) firstParent secondParent (fun j bound => common j (by omega)) mark
  have children := selfcore_original_canonical_ENTIRE_literal_child_common_frames state node localLoopless q different fat remaining
    first second firstBound secondBound firstParent secondParent firstChild secondChild mark member common
  have choices := selfcore_original_M_ENTIRE_literal_choice_common_frames state node valid localLoopless q singleton different fat remaining
    (selfcoreOriginalAncestorFramePrefix state first (remaining.length+2) firstBound)
    (selfcoreOriginalAncestorFramePrefix state second (remaining.length+2) secondBound)
    firstParent secondParent firstChild secondChild ⟨some mark,member⟩ common
  have childIsos := selfcore_original_canonical_ENTIRE_child_to_inner_common_frames state loopless node localLoopless q different fat next nextChild remaining
    first second firstBound secondBound firstParent secondParent firstChild secondChild mark member common
    firstInner secondInner inners firstRecovered secondRecovered recoveries
  have parentIsos := selfcore_original_canonical_ENTIRE_parent_to_raw_common_frames state loopless node valid localLoopless q singleton different fat remaining
    first second firstBound secondBound firstParent secondParent firstChild secondChild mark member common
  exact selfcore_reconstruction_ENTIRE_transported_step_congruence _ _ _ _ _ _ _ _ parents children inners _ _ choices _ _ childIsos _ _ parentIsos

end
end ReducibleFlow.Formal

