module

public import LNF.Reducible.SourceDfsMutableClear

public section

/-! Guarded NORMAL Tree-write footprint of graph continuation. The control
    relation is a stuttering overapproximation: arbitrary graph snapshot data
    and non-Tree private/clock effects are projected out. Actual Tree calls and
    live clear cursors are retained. Whole private/clock projection into this
    relation is a separate obligation, not an input claiming final adoption. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem heapReparent_otherTarget [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root node child target : N} {before : OwnedHeap} {tree : HybridTree N} {after : Heap}
    (live : StorageLive before) (memory : GraphHierarchy before layout parentAddress root tree)
    (different : target ≠ child)
    (run : HeapReparentRun before.heap layout parentAddress root node child after) :
    ∃ result : HybridTree N, StorageLive ⟨after, before.owners⟩ ∧
      GraphHierarchy ⟨after, before.owners⟩ layout parentAddress root result ∧
      TargetEdgeFrame tree result target ∧ ClockStorageFrame before.owners before.heap after := by
  cases run with
  | @reparent oldParent middle after read remove add =>
    have parentRead := graphReparent_parentRead memory child oldParent read
    exact ⟨reparentedHierarchy tree root oldParent node child,
      treeAddWrite_storageLive (treeRemoveWrite_storageLive live remove) add,
      graphHierarchy_afterReparent memory oldParent node child parentRead middle after remove add,
      reparentedHierarchy_targetFrame tree root oldParent node child target different,
      initialReparent_clockFrame memory.hierarchy.children root oldParent node child memory.rootOwner
        (graphHierarchy_parentOwner memory) memory.levelOwner remove add⟩

theorem graphClear_node_notSource {source target : N} {control : HybridState N}
    (state : ProtectedGraphControl source target control) (frame : HybridFrame N)
    (member : frame ∈ control.stack) (entering : frame.children = none ∨ frame.graph = true) :
    frame.node ≠ source := by
  rcases entering with pending | graph
  · exact graphControl_pending_notSource state frame member pending
  · exact graphControl_graph_notSource state frame member graph

structure GraphTreeState (N : Type u) where
  storage : OwnedHeap
  tree : HybridTree N
  control : HybridState N

inductive GuardedGraphTreeStep [DecidableEq N] (layout : ChildLayout N) (parentAddress : Nat)
    (root target : N) (intervals : Value) : GraphTreeState N → GraphTreeState N → Prop where
  | control {before : GraphTreeState N} {after : HybridState N}
      (run : GraphContinuationStep target before.control after) :
      GuardedGraphTreeStep layout parentAddress root target intervals before ⟨before.storage, before.tree, after⟩
  | clear {before : GraphTreeState N} {after : OwnedHeap} {result : HybridTree N}
      {frame : HybridFrame N} {rest : List (HybridFrame N)} {address : Nat}
      (top : before.control.stack = frame :: rest)
      (entering : frame.children = none ∨ frame.graph = true)
      (guard : HeapTreeAncestorRun before.storage.heap (.reference layout.tree) (.integer (layout.label target))
        (.integer (layout.label frame.node)) true)
      (capture : ChildIteratorCapture before.storage.heap (.reference layout.tree) (layout.label frame.node) address)
      (run : HeapMutableClearRun layout root frame.node address 0 before.storage before.tree after result) :
      GuardedGraphTreeStep layout parentAddress root target intervals before ⟨after, result, before.control⟩
  | adopt {before : GraphTreeState N} {after : Heap}
      {frame : HybridFrame N} {rest : List (HybridFrame N)} {children : List N} {child : N} {address : Nat}
      {oldParent : N} {middle : Heap}
      (top : before.control.stack = frame :: rest) (initialized : frame.children = some children)
      (mode : frame.graph = true)
      (array : before.storage.heap address = some (.array (encodeNodes layout.label children)))
      (read : readSubscript before.storage.heap (.reference address) (.integer frame.index) = some (.integer (layout.label child)))
      (clockReads : CandidateClockReads before.storage.heap layout intervals before.control.clock child)
      (allowed : graphCandidateAllowed before.control frame child)
      (parentRead : readSubscript before.storage.heap (.reference parentAddress) (.integer (layout.label child)) =
        some (.integer (layout.label oldParent)))
      (remove : TreeRemoveWriteRun before.storage.heap (.reference layout.tree) (layout.label oldParent)
        (layout.label child) (layout.label root) middle)
      (add : TreeAddWriteRun middle (.reference layout.tree) (layout.label frame.node)
        (layout.label child) (layout.label root) after) :
      GuardedGraphTreeStep layout parentAddress root target intervals before
        ⟨⟨after, before.storage.owners⟩, reparentedHierarchy before.tree root oldParent frame.node child,
         { before.control with stack := pendingFrame child :: advanceHybridFrame frame :: rest, clock := graphCandidateWindow before.control frame child }⟩

theorem guardedGraphTree_step [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root source target : N} {intervals : Value} {before after : GraphTreeState N}
    (live : StorageLive before.storage) (memory : GraphHierarchy before.storage layout parentAddress root before.tree)
    (control : ProtectedGraphControl source target before.control) (targetParent : before.tree.parent target = some source)
    (run : GuardedGraphTreeStep layout parentAddress root target intervals before after) :
    StorageLive after.storage ∧ GraphHierarchy after.storage layout parentAddress root after.tree ∧
      ProtectedGraphControl source target after.control ∧ TargetEdgeFrame before.tree after.tree target ∧
      ClockStorageFrame before.storage.owners before.storage.heap after.storage.heap ∧
      after.storage.owners = before.storage.owners := by
  cases run with
  | control run =>
    exact ⟨live, memory, graphControl_step control run, targetEdgeFrame_refl _ _, clockStorageFrame_refl _ _, rfl⟩
  | clear top entering guard capture run =>
    have notSource := graphClear_node_notSource control _ (by simp [top]) entering
    obtain ⟨afterLive, afterMemory, frame, clock, owners⟩ :=
      heapMutableClear_captured_preserves live memory targetParent notSource capture run
    exact ⟨afterLive, afterMemory, control, frame, clock, owners⟩
  | @adopt after frame rest children child address oldParent middle top initialized mode array read clockReads allowed parentRead remove add =>
    have different := (graphControl_candidate_notProtected control frame child allowed).2
    have currentParent := graphReparent_parentRead memory child oldParent parentRead
    exact ⟨treeAddWrite_storageLive (treeRemoveWrite_storageLive live remove) add,
      graphHierarchy_afterReparent memory oldParent frame.node child currentParent middle after remove add,
      graphControl_step control (.push top initialized (encoded_arraySelection layout.label_injective array read) allowed),
      reparentedHierarchy_targetFrame before.tree root oldParent frame.node child target (Ne.symm different),
      initialReparent_clockFrame memory.hierarchy.children root oldParent frame.node child memory.rootOwner
        (graphHierarchy_parentOwner memory) memory.levelOwner remove add, rfl⟩

theorem guardedGraphTree_run [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root source target : N} {intervals : Value} {before after : GraphTreeState N}
    (live : StorageLive before.storage) (memory : GraphHierarchy before.storage layout parentAddress root before.tree)
    (control : ProtectedGraphControl source target before.control) (targetParent : before.tree.parent target = some source)
    (run : Reach (GuardedGraphTreeStep layout parentAddress root target intervals) before after) :
    StorageLive after.storage ∧ GraphHierarchy after.storage layout parentAddress root after.tree ∧
      ProtectedGraphControl source target after.control ∧ TargetEdgeFrame before.tree after.tree target ∧
      ClockStorageFrame before.storage.owners before.storage.heap after.storage.heap ∧
      after.storage.owners = before.storage.owners := by
  induction run with
  | refl => exact ⟨live, memory, control, targetEdgeFrame_refl _ _, clockStorageFrame_refl _ _, rfl⟩
  | @tail middle after previous step ih =>
    obtain ⟨middleLive, middleMemory, middleControl, middleTarget, middleClock, middleOwners⟩ := ih
    obtain ⟨afterLive, afterMemory, afterControl, afterTarget, afterClock, afterOwners⟩ := guardedGraphTree_step
      middleLive middleMemory middleControl (middleTarget.1.trans targetParent) step
    rw [middleOwners] at afterClock
    exact ⟨afterLive, afterMemory, afterControl, targetEdgeFrame_trans middleTarget afterTarget,
      clockStorageFrame_trans middleClock afterClock, afterOwners.trans middleOwners⟩

theorem guardedGraphTree_targetRead [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root source target : N} {intervals : Value} {before after : GraphTreeState N}
    (live : StorageLive before.storage) (memory : GraphHierarchy before.storage layout parentAddress root before.tree)
    (control : ProtectedGraphControl source target before.control) (targetParent : before.tree.parent target = some source)
    (run : Reach (GuardedGraphTreeStep layout parentAddress root target intervals) before after) :
    after.tree.parent target = some source ∧
      readSubscript after.storage.heap (.reference parentAddress) (.integer (layout.label target)) =
        some (.integer (layout.label source)) ∧
      ∀ node, target ∈ after.tree.children node ↔ target ∈ before.tree.children node := by
  obtain ⟨_, afterMemory, _, frame, _, _⟩ := guardedGraphTree_run live memory control targetParent run
  have parent := frame.1.trans targetParent
  exact ⟨parent, by simpa [parent, sourceNodeValue] using afterMemory.hierarchy.parentReads target, frame.2⟩

end LNF.Reducible.DfsD3
