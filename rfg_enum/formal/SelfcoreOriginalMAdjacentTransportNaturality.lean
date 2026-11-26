module
public import SelfcoreOriginalCanonicalRawMDataUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_reconstruction_graph_iso_forward_ext
    {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (first second : GraphIso E F) (forward : first.forward=second.forward) : first=second := by
  have backward : first.backward=second.backward := by
    funext b
    apply iso_injective first
    rw [first.right_inverse,forward,second.right_inverse]
  cases first
  cases second
  cases forward
  cases backward
  rfl

theorem selfcore_reconstruction_tagged_iso_forward_ext
    {n : Nat} {source target : SelfcoreNativeChainState n}
    (first second : SelfcoreNativeChainStateIso source target)
    (forward : first.graph.forward=second.graph.forward) : first=second := by
  have graphs := selfcore_reconstruction_graph_iso_forward_ext first.graph second.graph forward
  cases first
  cases second
  cases graphs
  rfl

theorem selfcore_reconstruction_tagged_iso_state_transport_ext
    {n : Nat} (firstSource secondSource firstTarget secondTarget : SelfcoreNativeChainState n)
    (sources : firstSource=secondSource) (targets : firstTarget=secondTarget)
    (first : SelfcoreNativeChainStateIso firstSource firstTarget)
    (second : SelfcoreNativeChainStateIso secondSource secondTarget)
    (forward : HEq first.graph.forward second.graph.forward) : HEq first second := by
  cases sources
  cases targets
  exact heq_of_eq (selfcore_reconstruction_tagged_iso_forward_ext first second (eq_of_heq forward))

theorem selfcore_reconstruction_literal_advance_state_choice_congruence
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2)) (states : first=second)
    (firstChoice : selfcoreLiteralNativeChainChoice level remaining first)
    (secondChoice : selfcoreLiteralNativeChainChoice level remaining second) (choices : HEq firstChoice secondChoice) :
    selfcoreLiteralNativeChainAdvance level remaining first firstChoice=
      selfcoreLiteralNativeChainAdvance level remaining second secondChoice := by
  cases states
  cases eq_of_heq choices
  rfl

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
  (loopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (region : next.region=originalTowerChildRegion state node q)
  (remaining : List SelfcoreLiteralMLevel)
  (first second : TowerPhysicalAncestorFrame state (remaining.length+2))
  (firstParent : first.region (remaining.length+1)=node.region)
  (secondParent : second.region (remaining.length+1)=node.region)
  (firstChild : first.region (remaining.length+2)=originalTowerChildRegion state node q)
  (secondChild : second.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)

include different fat in
theorem selfcore_original_M_adjacent_ENTIRE_physical_state_common_frames
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    selfcoreOriginalNodeMAdjacentPhysicalChainState state node loopless q different fat next region
      (remaining.length+1) first firstChild mark=
    selfcoreOriginalNodeMAdjacentPhysicalChainState state node loopless q different fat next region
      (remaining.length+1) second secondChild mark := by
  have assignments : selfcoreOriginalNodeFrameMinimumAssignment state next first (remaining.length+2) (by omega)
      (firstChild.trans region.symm)=
    selfcoreOriginalNodeFrameMinimumAssignment state next second (remaining.length+2) (by omega)
      (secondChild.trans region.symm) := by
    funext source
    exact selfcore_original_node_frame_minimum_ALL_common_prefixes state next first second (remaining.length+2)
      (by omega) (by omega) (firstChild.trans region.symm) (secondChild.trans region.symm) common source
  dsimp only [selfcoreOriginalNodeMAdjacentPhysicalChainState]
  rw [assignments]

include different fat in
theorem selfcore_original_M_adjacent_ENTIRE_tagged_iso_common_frames
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    HEq (selfcoreOriginalNodeMAdjacentTaggedStateIso state node loopless q different fat next region
      remaining first firstParent firstChild mark)
    (selfcoreOriginalNodeMAdjacentTaggedStateIso state node loopless q different fat next region
      remaining second secondParent secondChild mark) := by
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state node loopless q different fat
    (remaining.length+1) first second firstParent secondParent firstChild secondChild common
  have sources : selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining first firstParent firstChild mark=
      selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining second secondParent secondChild mark := by
    dsimp only [selfcoreOriginalNodeMLiteralChildState]
    rw [assignments]
  have targets := selfcore_original_M_adjacent_ENTIRE_physical_state_common_frames state node loopless q different fat next region
    remaining first second firstChild secondChild mark common
  apply selfcore_reconstruction_tagged_iso_state_transport_ext _ _ _ _ sources targets
  rfl

variable (valid : (node.returnState state).AllMarksValid)
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (ambientLoopless : Loopless state.relation)
  (originalMark : {a : state.carrier // node.region a})
  (member : markedLevelLabel (node.returnState state) (some originalMark)=q)

include different fat in
theorem selfcore_original_M_ENTIRE_actual_advance_common_frames
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    selfcoreOriginalNodeMActualAdvance state node valid loopless q singleton different fat remaining first firstParent firstChild originalMark member=
      selfcoreOriginalNodeMActualAdvance state node valid loopless q singleton different fat remaining second secondParent secondChild originalMark member := by
  let childMark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q := ⟨some originalMark,member⟩
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state node loopless q different fat
    (remaining.length+1) first second firstParent secondParent firstChild secondChild common
  have states : selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining first firstParent firstChild childMark=
      selfcoreOriginalNodeMLiteralChildState state node loopless q different fat remaining second secondParent secondChild childMark := by
    dsimp only [selfcoreOriginalNodeMLiteralChildState]
    rw [assignments]
  have choices := selfcore_original_M_ENTIRE_literal_choice_common_frames state node valid loopless q singleton different fat
    remaining first second firstParent secondParent firstChild secondChild childMark common
  exact selfcore_reconstruction_literal_advance_state_choice_congruence _ _ _ _ states _ _ choices

include different fat in
theorem selfcore_original_M_parent_ENTIRE_tagged_iso_common_frames
    (common : ∀ j,j≤remaining.length+2 → first.region j=second.region j) :
    HEq (selfcoreOriginalNodeMParentActualAdvanceTaggedIso state ambientLoopless node valid loopless q singleton different fat
      remaining first firstParent firstChild originalMark member)
    (selfcoreOriginalNodeMParentActualAdvanceTaggedIso state ambientLoopless node valid loopless q singleton different fat
      remaining second secondParent secondChild originalMark member) := by
  have sources := selfcore_original_node_physical_state_common_frame_prefix_exact state ambientLoopless node first second
    (remaining.length+1) (by omega) (by omega) firstParent secondParent
    (fun j bound => common j (by omega)) originalMark
  have targets := selfcore_original_M_ENTIRE_actual_advance_common_frames state node loopless q different fat remaining
    first second firstParent secondParent firstChild secondChild valid singleton originalMark member common
  apply selfcore_reconstruction_tagged_iso_state_transport_ext _ _ _ _ sources targets
  rfl

end
end ReducibleFlow.Formal

