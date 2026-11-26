module

public import LNF.Reducible.SourceDfsDeletionIterators

public section

/-! Literal entry and pending-child branches. Frame ownership is taken only
    from the reachable BEFORE stack and transported through produced effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceDeletionEnteredTailRun (mode : Bool) (tree graph reverse vc : Nat) (node : Int)
    (before : OwnedHeap) : Value → OwnedHeap → Prop where
  | tree {cursor : Value} {after : OwnedHeap} (falseMode : mode = false)
      (iterator : SourceDeletionIteratorCreateRun false tree graph reverse vc node before cursor after) :
      SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after
  | graph {removed cleared : Heap} {dictionary : Value} {array : Nat} {root : Int} {cursor : Value} {after : OwnedHeap}
      (trueMode : mode = true)
      (remove : SourceNativeGraphSetRun .remove before.heap (.reference vc) node removed)
      (field : readAttribute removed (.reference tree) "succ" = some dictionary)
      (capture : readSubscript removed dictionary (.integer node) = some (.reference array))
      (clear : SourceDeletionClearRun tree node root array 0 removed cleared)
      (iterator : SourceDeletionIteratorCreateRun true tree graph reverse vc node ⟨cleared, before.owners⟩ cursor after) :
      SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after

theorem sourceDeletionEnteredTail_history {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat}
    {mode : Bool} {node : Int} {cursor : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | tree falseMode iterator => exact sourceDeletionIteratorCreate_history iterator
  | graph trueMode remove field capture clear iterator =>
    have first := sourceNativeGraphSetRun_history (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) remove
    have second := sourceDeletionClear_history (maintainedHistory_projection storage first) clear
    exact maintainedBackendHistory_trans first (maintainedBackendHistory_trans second (sourceDeletionIteratorCreate_history iterator))

inductive SourceDeletionEntryRun (tree intervals reverse graph ci vc visited frame : Nat) (node time : Int)
    (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | ready {cursor : Value}
      (read : stringKeyRead before.heap (.reference frame) "iter" = some cursor) (notNone : cursor ≠ .none) :
      SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before time before
  | enter {clocked iterated : OwnedHeap} {marked after : Heap} {nextTime : Int} {mode : Bool} {cursor : Value}
      (read : stringKeyRead before.heap (.reference frame) "iter" = some .none)
      (clock : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime clocked)
      (membership : nativeIntSetContains clocked.heap (.reference vc) node = some mode)
      (storeMode : stringKeyWrite clocked.heap (.reference frame) "in_vc" (.boolean mode) = some marked)
      (tail : SourceDeletionEnteredTailRun mode tree graph reverse vc node ⟨marked, clocked.owners⟩ cursor iterated)
      (storeIterator : stringKeyWrite iterated.heap (.reference frame) "iter" cursor = some after) :
      SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime ⟨after, iterated.owners⟩

theorem sourceDeletionEntry_effect {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited frame : Nat} {node time nextTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners frame = some privateFrameRole)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | ready => exact deletionEffect_done _ _ _ _ _ _
  | enter read clock membership storeMode tail storeIterator =>
    have first := sourceDeletionEnterClock_effect storage clock
    have second := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (first.2 frame _ owned) storeMode
    have start := deletionEffect_trans first second
    have third := deletionEffect_primitives (deletionEffect_storage storage start)
      (sourceDeletionEnteredTail_history (deletionEffect_storage storage start) tail)
    have fourth := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (third.2 frame _ (start.2 frame _ owned)) storeIterator
    exact deletionEffect_trans start (deletionEffect_trans third fourth)

inductive SourceDeletionPendingRun (tree children intervals reverse pred vc ci frame : Nat) (source target time : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | none (read : stringKeyRead before.heap (.reference frame) "pending_child" = some .none) :
      SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before before
  | different {cleared : Heap} {child : Int} {trigger : Option Int}
      (read : stringKeyRead before.heap (.reference frame) "pending_child" = some (.integer child))
      (clear : stringKeyWrite before.heap (.reference frame) "pending_child" .none = some cleared)
      (triggerRead : deletionFrameOptional cleared frame "trigger" = some trigger) (unequal : trigger ≠ some child) :
      SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before ⟨cleared, before.owners⟩
  | lastChild {cleared after : Heap} {child : Int}
      (read : stringKeyRead before.heap (.reference frame) "pending_child" = some (.integer child))
      (clear : stringKeyWrite before.heap (.reference frame) "pending_child" .none = some cleared)
      (triggerRead : deletionFrameOptional cleared frame "trigger" = some (some child))
      (empty : deletionSetLength cleared vc = some 0)
      (highWrite : arraySet cleared (.reference ci) 1 (.integer (time - 1)) = some after) :
      SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before ⟨after, before.owners⟩
  | locate {cleared triggerHeap after : Heap} {selected : OwnedHeap} {child nextTrigger nextRoot : Int} {root : Option Int} {length : Nat}
      (read : stringKeyRead before.heap (.reference frame) "pending_child" = some (.integer child))
      (clear : stringKeyWrite before.heap (.reference frame) "pending_child" .none = some cleared)
      (triggerRead : deletionFrameOptional cleared frame "trigger" = some (some child))
      (nonempty : deletionSetLength cleared vc = some length) (positive : 0 < length)
      (rootRead : deletionFrameOptional cleared frame "r" = some root)
      (selector : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target (some child) root
        ⟨cleared, before.owners⟩ nextTrigger nextRoot selected)
      (storeTrigger : stringKeyWrite selected.heap (.reference frame) "trigger" (.integer nextTrigger) = some triggerHeap)
      (storeRoot : stringKeyWrite triggerHeap (.reference frame) "r" (.integer nextRoot) = some after) :
      SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before ⟨after, selected.owners⟩

theorem sourceDeletionPending_effect {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc ci frame : Nat} {source target time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners frame = some privateFrameRole)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | none => exact deletionEffect_done _ _ _ _ _ _
  | different read clear triggerRead unequal => exact deletionEffect_privateWrite owned clear
  | lastChild read clear triggerRead empty highWrite =>
    have first := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) owned clear
    exact deletionEffect_trans first (deletionEffect_primitives (deletionEffect_storage storage first)
      (.array (arraySet_mutation highWrite) (.done _)))
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) owned clear
    have second := deletionEffect_primitives (deletionEffect_storage storage first)
      (sourceLocateNextTrigger_maintainedHistory (deletionEffect_storage storage first) selector)
    have current := second.2 _ _ (first.2 _ _ owned)
    have third := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) current storeTrigger
    exact deletionEffect_trans first (deletionEffect_trans second
      (deletionEffect_trans third (deletionEffect_privateWrite (third.2 _ _ current) storeRoot)))

end LNF.Reducible.DfsD3
