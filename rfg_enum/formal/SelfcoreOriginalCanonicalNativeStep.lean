module
public import SelfcoreOriginalNodeMParentTaggedIso

@[expose] public section

/-! The concrete canonical reconstruction step extracts its literal choice
from original arcs, then substitutes a recovered inner tagged state. -/
namespace ReducibleFlow.Formal
open Classical

public def castLeft {parts : Nat} (first second target : SelfcoreNativeChainState parts)
    (same : first=second) (iso : SelfcoreNativeChainStateIso first target) : SelfcoreNativeChainStateIso second target := by
  cases same
  exact iso

public def castRight {parts : Nat} (source first second : SelfcoreNativeChainState parts)
    (same : first=second) (iso : SelfcoreNativeChainStateIso source first) : SelfcoreNativeChainStateIso source second := by
  cases same
  exact iso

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
  (mark : {a : state.carrier // node.region a})
  (member : markedLevelLabel (node.returnState state) (some mark)=q)

noncomputable def selfcoreOriginalCanonicalNextState : SelfcoreNativeChainState (remaining.length+2) :=
  selfcoreOriginalNodePhysicalChainState state loopless next frame (remaining.length+2) bounded
    (childRegion.trans nextChild.symm)
    ((selfcoreOriginalNodeMAdjacentBodyLabels state node q fat next nextChild).forward ⟨some mark,member⟩)

noncomputable def selfcoreOriginalCanonicalNativeStep
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner) :
    (choice : selfcoreLiteralNativeChainChoice (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner) ×
      SelfcoreNativeChainStateIso
        (selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark)
        (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner choice) := by
  let prefixFrame := selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded
  let childMark : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q := ⟨some mark,member⟩
  let child := selfcoreOriginalNodeMLiteralChildState state node localLoopless q different fat remaining prefixFrame parentRegion childRegion childMark
  let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
  let originalChoice := selfcoreOriginalNodeMLiteralExtractedChoice state node valid localLoopless q singleton different fat remaining prefixFrame parentRegion childRegion childMark
  let adjacent := selfcoreOriginalNodeMAdjacentPhysicalChainState state node localLoopless q different fat next nextChild
    (remaining.length+1) prefixFrame childRegion childMark
  let physicalNext := selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member
  have nextEq : adjacent=physicalNext :=
    selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state state loopless node localLoopless q different fat next nextChild
      (remaining.length+1) prefixFrame childRegion frame bounded (childRegion.trans nextChild.symm)
      (by intro j before; rfl) childMark
  let oldAdjacentIso := selfcoreOriginalNodeMAdjacentTaggedStateIso state node localLoopless q different fat next nextChild remaining
    prefixFrame parentRegion childRegion childMark
  let childToNext := castRight child adjacent physicalNext nextEq oldAdjacentIso
  let childToInner := childToNext.trans recovered
  let labels := selfcoreNativeChainIsoChoiceLabels level remaining child inner childToInner
  let choice := labels.forward originalChoice
  let oldParent := selfcoreOriginalNodePhysicalChainState state loopless node prefixFrame (remaining.length+1) (by omega) parentRegion mark
  let physicalParent := selfcoreOriginalNodePhysicalChainState state loopless node frame (remaining.length+1) (by omega) parentRegion mark
  have parentEq : oldParent=physicalParent :=
    selfcore_original_node_physical_state_common_frame_prefix_exact state loopless node prefixFrame frame (remaining.length+1)
      (by omega) (by omega) parentRegion parentRegion (by intro j before; rfl) mark
  let oldProduced := selfcoreLiteralNativeChainAdvance level remaining child originalChoice
  let parentToOld := selfcoreOriginalNodeMParentActualAdvanceTaggedIso state loopless node valid localLoopless q singleton different fat
    remaining prefixFrame parentRegion childRegion mark member
  let parentToProduced := castLeft oldParent physicalParent oldProduced parentEq parentToOld
  let producedToNew := selfcoreNativeChainIsoAdvance level remaining child inner childToInner originalChoice
  exact ⟨choice,parentToProduced.trans producedToNew⟩

variable (inner : SelfcoreNativeChainState (remaining.length+2))
  (recovered : SelfcoreNativeChainStateIso (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner)

theorem selfcore_original_canonical_native_step_ALL_edges (a b) :
    (node.returnState state).relation a b ↔ (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).fst).returned.graph.val
      ((selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.forward a) ((selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.forward b) :=
  (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.edge_iff a b

theorem selfcore_original_canonical_native_step_root_original_mark_fresh :
    (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.forward none=none ∧
    (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.forward (some node.entry)=some (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).fst).point ∧
    (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph.forward (some mark)=some (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).fst).mark :=
  ⟨(selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.fresh,(selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.root,(selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.mark⟩

theorem selfcore_original_canonical_native_step_ALL_original_minimum_getters
    (source : {a : {v : state.carrier // node.region v} // (node.returnState state).relation (some a) none}) :
    (selfcoreLiteralNativeChainAdvance (selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat) remaining inner (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).fst).assignment ((selfcoreReturnIsoShooterLabels (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.graph (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.fresh).forward source)=
      selfcoreOriginalNodeFrameMinimumAssignment state node frame (remaining.length+1) (by omega) parentRegion source :=
  (selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).snd.minimum source

end
end ReducibleFlow.Formal

