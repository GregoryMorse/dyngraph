module

public import LNF.Reducible.SourceDfsCallerOptionalRollback

public section

/-! Actual _make_overlay dictionary/list allocation and returned five-value
    tuple. Closure tokens use the existing logical local-function erasure;
    their physical layout is not asserted. Freshness is relative to the
    actual call-entry heap, not all objects sharing a private owner label. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceLnfOverlayLayout where
  heads : Nat
  committed : Nat
  tuple : Nat
  effToken : Nat
  findToken : Nat
  collapseToken : Nat
  headers : Nat
  intervals : Nat

@[expose] def sourceLnfOverlayTuple (layout : SourceLnfOverlayLayout) : List Value :=
  [.reference layout.heads, .reference layout.committed, .local layout.effToken,
    .local layout.findToken, .local layout.collapseToken]

inductive SourceMakeLnfOverlayRun (layout : SourceLnfOverlayLayout) (before : OwnedHeap) : OwnedHeap → Prop where
  | make {headed listed after : OwnedHeap}
      (heads : allocateOwned before layout.heads (.privateStorage 50) (.dictionary (fun _ => none) []) = some headed)
      (committed : allocateOwned headed layout.committed (.privateStorage 51) (.array []) = some listed)
      (tuple : allocateOwned listed layout.tuple (.privateStorage 52) (.array (sourceLnfOverlayTuple layout)) = some after) :
      SourceMakeLnfOverlayRun layout before after

structure SourceLnfOverlayMemory (origin : Heap) (state : OwnedHeap) (layout : SourceLnfOverlayLayout) : Prop where
  live : StorageLive state
  headsFresh : origin layout.heads = none
  committedFresh : origin layout.committed = none
  tupleFresh : origin layout.tuple = none
  headsOwned : state.owners layout.heads = some (.privateStorage 50)
  committedOwned : state.owners layout.committed = some (.privateStorage 51)
  tupleOwned : state.owners layout.tuple = some (.privateStorage 52)
  headsTyped : ∃ entries order, state.heap layout.heads = some (.dictionary entries order)
  committedTyped : ∃ values, state.heap layout.committed = some (.array values)
  tupleTyped : state.heap layout.tuple = some (.array (sourceLnfOverlayTuple layout))

theorem sourceAllocation_originalFresh {origin : Heap} {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (frame : ExistingObjectFrame origin before.heap) (run : allocateOwned before address role object = some after) : origin address = none := by
  cases typed : origin address with
  | none => rfl
  | some previous =>
    have current := (frame _ _ typed).trans typed
    rw [allocateOwned_fresh run] at current
    cases current

theorem sourceMakeLnfOverlay_existingFrame {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    (run : SourceMakeLnfOverlayRun layout before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | make heads committed tuple =>
    exact existingObjects_trans (allocateOwned_existingObjects heads)
      (existingObjects_trans (allocateOwned_existingObjects committed) (allocateOwned_existingObjects tuple))

theorem sourceMakeLnfOverlay_memory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    (live : StorageLive before) (run : SourceMakeLnfOverlayRun layout before after) : SourceLnfOverlayMemory before.heap after layout := by
  cases run with
  | make heads committed tuple =>
    have headedLive := allocateOwned_live live heads
    have listedLive := allocateOwned_live headedLive committed
    have first := allocateOwned_existingObjects heads
    have second := allocateOwned_existingObjects committed
    have headTyped := (allocateOwned_new_role heads).2
    have headListFrame := allocateOwned_old_frame headedLive (allocateOwned_new_role heads).1 committed
    have headFinalFrame := allocateOwned_old_frame listedLive (headListFrame.2.trans (allocateOwned_new_role heads).1) tuple
    have listFinalFrame := allocateOwned_old_frame listedLive (allocateOwned_new_role committed).1 tuple
    exact ⟨allocateOwned_live listedLive tuple, allocateOwned_fresh heads,
      sourceAllocation_originalFresh first committed,
      sourceAllocation_originalFresh (existingObjects_trans first second) tuple,
      headFinalFrame.2.trans (headListFrame.2.trans (allocateOwned_new_role heads).1),
      listFinalFrame.2.trans (allocateOwned_new_role committed).1, (allocateOwned_new_role tuple).1,
      ⟨_, [], headFinalFrame.1.trans (headListFrame.1.trans headTyped)⟩,
      ⟨[], listFinalFrame.1.trans (allocateOwned_new_role committed).2⟩,
      (allocateOwned_new_role tuple).2⟩

theorem sourceLnfOverlayMemory_unpacked {origin : Heap} {state : OwnedHeap} {layout : SourceLnfOverlayLayout}
    (memory : SourceLnfOverlayMemory origin state layout) :
    readSubscript state.heap (.reference layout.tuple) (.integer 0) = some (.reference layout.heads) ∧
      readSubscript state.heap (.reference layout.tuple) (.integer 1) = some (.reference layout.committed) ∧
      readSubscript state.heap (.reference layout.tuple) (.integer 2) = some (.local layout.effToken) ∧
      readSubscript state.heap (.reference layout.tuple) (.integer 3) = some (.local layout.findToken) ∧
      readSubscript state.heap (.reference layout.tuple) (.integer 4) = some (.local layout.collapseToken) := by
  simp [readSubscript, memory.tupleTyped, sourceLnfOverlayTuple]

end LNF.Reducible.DfsD3
