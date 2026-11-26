module

public import LNF.Reducible.SourceDfsRebuildIterators

public section

/-! Literal normal rebuild control on produced heaps: pop/unpack, None entry,
    for skip/break/else, parent-then-child push, while completion. Sorted list
    local scan starts at zero every resume; native cursor reference persists.
    Finite normal execution is explicit, not a termination/configuration claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRebuildPrepareRun (intervals reverse graph allsources visited : Nat) (order : Option Nat)
    (node time : Int) (pre : Value) (before : OwnedHeap) : Value → Int → OwnedHeap → Prop where
  | fresh {entered after : OwnedHeap} {prepared : Value}
      (pending : pre = .none)
      (clock : SourceRebuildEnterClockRun intervals reverse visited node time before entered)
      (iterator : SourceRebuildPreRun graph allsources order node entered prepared after) :
      SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared (time + 1) after
  | resume (initialized : pre ≠ .none) :
      SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before pre time before

theorem sourceRebuildPrepare_history {before after : OwnedHeap} {tree children intervals reverse graph allsources visited : Nat}
    {order : Option Nat} {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | fresh pending clock iterator =>
    exact maintainedBackendHistory_trans (sourceRebuildEnterClock_history storage clock) (sourceRebuildPre_history iterator)
  | resume => exact .done _

inductive SourceRebuildDescendRun (tree children stack : Nat) (parent child : Int) (pre : Value)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | descend {nodeAdded parentPushed after : OwnedHeap} {edgeHeap : Heap} {childCell : Nat} {root : Int}
      (treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded)
      (treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap)
      (parentPush : SourceRebuildTuplePushRun stack parent pre ⟨edgeHeap, nodeAdded.owners⟩ parentPushed)
      (childPush : SourceRebuildTuplePushRun stack child .none parentPushed after) :
      SourceRebuildDescendRun tree children stack parent child pre before after

theorem sourceRebuildDescend_history {before after : OwnedHeap} {tree children intervals reverse graph stack : Nat}
    {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    have nodes := sourceTreeAddNode_history storage treeNode
    have edges := sourceTreeAddEdge_history (maintainedHistory_projection storage nodes) treeEdge
    exact maintainedBackendHistory_trans nodes (maintainedBackendHistory_trans edges
      (maintainedBackendHistory_trans (sourceRebuildTuplePush_history parentPush) (sourceRebuildTuplePush_history childPush)))

inductive SourceRebuildScanRun (tree children intervals reverse graph stack visited : Nat) (order : Option Nat)
    (node time : Int) (pre : Value) : Nat → OwnedHeap → Int → OwnedHeap → Prop where
  | skip {index : Nat} {before after : OwnedHeap} {nextHeap : Heap} {child finalTime : Int}
      (next : SourceRebuildNextRun order pre index before.heap (some child) nextHeap)
      (guard : nativeIntSetContains nextHeap (.reference visited) child = some true)
      (tail : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre
        (index + 1) ⟨nextHeap, before.owners⟩ finalTime after) :
      SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before finalTime after
  | child {index : Nat} {before after : OwnedHeap} {nextHeap : Heap} {child : Int}
      (next : SourceRebuildNextRun order pre index before.heap (some child) nextHeap)
      (guard : nativeIntSetContains nextHeap (.reference visited) child = some false)
      (descend : SourceRebuildDescendRun tree children stack node child pre ⟨nextHeap, before.owners⟩ after) :
      SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before time after
  | exhausted {index : Nat} {before after : OwnedHeap} {nextHeap : Heap}
      (next : SourceRebuildNextRun order pre index before.heap none nextHeap)
      (clock : SourceRebuildExitClockRun intervals reverse node time ⟨nextHeap, before.owners⟩ after) :
      SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before (time + 1) after

theorem sourceRebuildScan_history {before after : OwnedHeap} {tree children intervals reverse graph stack visited : Nat}
    {order : Option Nat} {node time finalTime : Int} {pre : Value} {index : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before finalTime after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact maintainedBackendHistory_trans history (ih (maintainedHistory_projection storage history))
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact maintainedBackendHistory_trans history (sourceRebuildDescend_history (maintainedHistory_projection storage history) descend)
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact maintainedBackendHistory_trans history (sourceRebuildExitClock_history (maintainedHistory_projection storage history) clock)

inductive SourceRebuildWhileRun (tree children intervals reverse graph allsources stack visited : Nat) (order : Option Nat) :
    Int → OwnedHeap → Int → OwnedHeap → Prop where
  | done {time : Int} {state : OwnedHeap}
      (guard : sourceArrayLength state.heap (.reference stack) = some (.integer 0)) :
      SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order time state time state
  | step {before prepared iterated after : OwnedHeap} {popped : Heap} {tuple pre nextPre : Value}
      {size node time preparedTime nextTime finalTime : Int}
      (length : sourceArrayLength before.heap (.reference stack) = some (.integer size)) (notEmpty : size ≠ 0)
      (pop : arrayPopLast before.heap (.reference stack) = some (tuple, popped))
      (nodeRead : readSubscript popped tuple (.integer 0) = some (.integer node))
      (preRead : readSubscript popped tuple (.integer 1) = some pre)
      (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
        ⟨popped, before.owners⟩ nextPre preparedTime prepared)
      (scan : SourceRebuildScanRun tree children intervals reverse graph stack visited order node preparedTime nextPre
        0 prepared nextTime iterated)
      (tail : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order nextTime iterated finalTime after) :
      SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order time before finalTime after

theorem sourceRebuildWhile_history {before after : OwnedHeap} {tree children intervals reverse graph allsources stack visited : Nat}
    {order : Option Nat} {time finalTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order time before finalTime after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have prepares := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepares
    have scans := sourceRebuildScan_history preparedStorage scan
    exact .array mutation (maintainedBackendHistory_trans prepares
      (maintainedBackendHistory_trans scans (ih (maintainedHistory_projection preparedStorage scans))))

theorem sourceRebuildWhile_maintained {before after : OwnedHeap} {tree children intervals reverse graph allsources stack visited : Nat}
    {order : Option Nat} {time finalTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order time before finalTime after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceRebuildWhile_history storage run)

end LNF.Reducible.DfsD3
