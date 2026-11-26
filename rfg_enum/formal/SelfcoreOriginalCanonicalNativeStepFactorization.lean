module
public import SelfcoreOriginalMAdjacentTransportNaturality

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

def selfcoreReconstructionCastSource {n : Nat} (first second target : SelfcoreNativeChainState n)
    (same : first=second) (iso : SelfcoreNativeChainStateIso first target) : SelfcoreNativeChainStateIso second target := by
  cases same
  exact iso

def selfcoreReconstructionCastTarget {n : Nat} (source first second : SelfcoreNativeChainState n)
    (same : first=second) (iso : SelfcoreNativeChainStateIso source first) : SelfcoreNativeChainStateIso source second := by
  cases same
  exact iso

/-- Exact choice transport and complete parent graph transport of the native step. -/
noncomputable def selfcoreReconstructionTransportedStep (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (parent : SelfcoreNativeChainState (remaining.length+1))
    (child inner : SelfcoreNativeChainState (remaining.length+2))
    (raw : selfcoreLiteralNativeChainChoice level remaining child)
    (childToInner : SelfcoreNativeChainStateIso child inner)
    (parentToRaw : SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance level remaining child raw)) :
    (choice : selfcoreLiteralNativeChainChoice level remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance level remaining inner choice) :=
  ⟨(selfcoreNativeChainIsoChoiceLabels level remaining child inner childToInner).forward raw,
    parentToRaw.trans (selfcoreNativeChainIsoAdvance level remaining child inner childToInner raw)⟩

theorem selfcore_reconstruction_ENTIRE_transported_step_congruence
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (firstParent secondParent : SelfcoreNativeChainState (remaining.length+1))
    (firstChild secondChild firstInner secondInner : SelfcoreNativeChainState (remaining.length+2))
    (parents : firstParent=secondParent) (children : firstChild=secondChild) (inners : firstInner=secondInner)
    (firstRaw : selfcoreLiteralNativeChainChoice level remaining firstChild)
    (secondRaw : selfcoreLiteralNativeChainChoice level remaining secondChild) (raw : HEq firstRaw secondRaw)
    (firstChildIso : SelfcoreNativeChainStateIso firstChild firstInner)
    (secondChildIso : SelfcoreNativeChainStateIso secondChild secondInner) (childIsos : HEq firstChildIso secondChildIso)
    (firstParentIso : SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainAdvance level remaining firstChild firstRaw))
    (secondParentIso : SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainAdvance level remaining secondChild secondRaw))
    (parentIsos : HEq firstParentIso secondParentIso) :
    HEq (selfcoreReconstructionTransportedStep level remaining firstParent firstChild firstInner firstRaw firstChildIso firstParentIso)
      (selfcoreReconstructionTransportedStep level remaining secondParent secondChild secondInner secondRaw secondChildIso secondParentIso) := by
  cases parents
  cases children
  cases inners
  cases eq_of_heq raw
  cases eq_of_heq childIsos
  cases eq_of_heq parentIsos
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
  (remaining : List SelfcoreLiteralMLevel) {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (bounded : remaining.length+2≤depth)
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : {a : state.carrier // node.region a}) (member : markedLevelLabel (node.returnState state) (some mark)=q)

noncomputable def selfcoreOriginalCanonicalChildToInnerIso
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner) :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion ⟨some mark,member⟩) inner := by
  let prefixFrame := selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded
  let childMark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q := ⟨some mark,member⟩
  let child := selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining prefixFrame parentRegion childRegion childMark
  let adjacent := selfcoreOriginalNodeMAdjacentPhysicalChainState state node localLoopless q different fat next nextChild
    (remaining.length+1) prefixFrame childRegion childMark
  let physicalNext := selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member
  have nextEq : adjacent=physicalNext := selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state
    state loopless node localLoopless q different fat next nextChild (remaining.length+1) prefixFrame childRegion frame bounded
    (childRegion.trans nextChild.symm) (by intro j before; rfl) childMark
  let adjacentIso := selfcoreOriginalNodeMAdjacentTaggedStateIso state node localLoopless q different fat next nextChild
    remaining prefixFrame parentRegion childRegion childMark
  exact (selfcoreReconstructionCastTarget child adjacent physicalNext nextEq adjacentIso).trans recovered

noncomputable def selfcoreOriginalCanonicalParentToRawAdvanceIso :
    SelfcoreNativeChainStateIso
      (selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark)
      (selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member) := by
  let prefixFrame := selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded
  let oldParent := selfcoreOriginalNodePhysicalChainState state loopless node prefixFrame (remaining.length+1) (by omega) parentRegion mark
  let parent := selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark
  let rawAdvance := selfcoreOriginalNodeMActualAdvance state node valid localLoopless q singleton different fat remaining prefixFrame parentRegion childRegion mark member
  have parents : oldParent=parent := selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node prefixFrame frame
    (remaining.length+1) (by omega) (by omega) parentRegion parentRegion (by intro j before; rfl) mark
  exact selfcoreReconstructionCastSource oldParent parent rawAdvance parents
    (selfcoreOriginalNodeMParentActualAdvanceTaggedIso state loopless node valid localLoopless q singleton different fat
      remaining prefixFrame parentRegion childRegion mark member)

variable (inner : SelfcoreNativeChainState (remaining.length+2))
  (recovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner)

theorem selfcore_original_canonical_ENTIRE_native_step_transport_factorization :
    selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild
      remaining frame bounded parentRegion childRegion mark member inner recovered=
    selfcoreReconstructionTransportedStep (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining
      (selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark)
      (selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion ⟨some mark,member⟩) inner
      (selfcoreOriginalNodeMLiteralExtractedChoice state node valid localLoopless q singleton different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion ⟨some mark,member⟩)
      (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered)
      (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member) := by
  rfl

end
end ReducibleFlow.Formal

