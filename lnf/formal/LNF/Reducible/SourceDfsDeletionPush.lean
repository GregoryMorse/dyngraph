module

public import LNF.Reducible.SourceDfsDeletionEntry

public section

/-! Actual six-field fresh dictionaries, stack allocation/append and BOTH
    candidate directions with literal short-circuit guards/current operands. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def deletionFrameObject (node : Int) (trigger root : Option Int) : Object :=
  .attributes (fun name =>
    if name = "u" then some (.integer node)
    else if name = "iter" then some .none
    else if name = "in_vc" then some (.boolean false)
    else if name = "trigger" then some (deletionOptionalValue trigger)
    else if name = "r" then some (deletionOptionalValue root)
    else if name = "pending_child" then some .none
    else none) ["u", "iter", "in_vc", "trigger", "r", "pending_child"]

inductive SourceDeletionPushRun (stack : Nat) (node : Int) (trigger root : Option Int) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | push {framed : OwnedHeap} {after : Heap} {frame : Nat}
      (allocate : allocateOwned before frame privateFrameRole (deletionFrameObject node trigger root) = some framed)
      (append : arrayAppend framed.heap (.reference stack) (.reference frame) = some after) :
      SourceDeletionPushRun stack node trigger root before frame ⟨after, framed.owners⟩

theorem sourceDeletionPush_history {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} (run : SourceDeletionPushRun stack node trigger root before frame after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | push allocate append => exact .allocate allocate (.array (arrayAppend_mutation _ _ _ _ append) (.done _))

theorem sourceDeletionPush_newOwner {before after : OwnedHeap} {stack frame : Nat} {node : Int} {trigger root : Option Int}
    (run : SourceDeletionPushRun stack node trigger root before frame after) : after.owners frame = some privateFrameRole := by
  cases run with
  | push allocate append => exact (allocateOwned_new_role allocate).1

inductive SourceDeletionInitialStackRun (node : Int) (trigger root : Option Int) (before : OwnedHeap) : Nat → Nat → OwnedHeap → Prop where
  | start {framed after : OwnedHeap} {frame stack : Nat}
      (allocateFrame : allocateOwned before frame privateFrameRole (deletionFrameObject node trigger root) = some framed)
      (allocateStack : allocateOwned framed stack (.privateStorage 22) (.array [.reference frame]) = some after) :
      SourceDeletionInitialStackRun node trigger root before frame stack after

theorem sourceDeletionInitialStack_history {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} (run : SourceDeletionInitialStackRun node trigger root before frame stack after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | start allocateFrame allocateStack => exact .allocate allocateFrame (.allocate allocateStack (.done _))

theorem sourceDeletionInitialStack_frames {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : DeletionFramesOwned after [frame] := by
  cases run with
  | start allocateFrame allocateStack =>
    intro address member
    have same : address = frame := by simpa using member
    subst address
    exact (allocateOwned_old_frame (allocateOwned_live storage.core.live allocateFrame)
      (allocateOwned_new_role allocateFrame).1 allocateStack).2.trans (allocateOwned_new_role allocateFrame).1

inductive SourceDeletionCandidateRun (tree intervals reverse graph ci vc visited stack frame : Nat) (node child : Int)
    (before : OwnedHeap) : Option Nat → OwnedHeap → Prop where
  | graphAbsent
      (mode : stringKeyRead before.heap (.reference frame) "in_vc" = some (.boolean true))
      (absent : nativeIntSetContains before.heap (.reference vc) child = some false) :
      SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before none before
  | graphVisited
      (mode : stringKeyRead before.heap (.reference frame) "in_vc" = some (.boolean true))
      (member : nativeIntSetContains before.heap (.reference vc) child = some true)
      (visitedRead : nativeIntSetContains before.heap (.reference visited) child = some true) :
      SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before none before
  | graphPush {removed added pending : Heap} {dictionary : Value} {parent root : Int} {trigger previousRoot : Option Int}
      {childFrame : Nat} {after : OwnedHeap}
      (mode : stringKeyRead before.heap (.reference frame) "in_vc" = some (.boolean true))
      (member : nativeIntSetContains before.heap (.reference vc) child = some true)
      (visitedRead : nativeIntSetContains before.heap (.reference visited) child = some false)
      (parentField : readAttribute before.heap (.reference tree) "pred" = some dictionary)
      (parentRead : readSubscript before.heap dictionary (.integer child) = some (.integer parent))
      (remove : SourceDefaultTreeRemoveEdgeRun before.heap tree parent child root removed)
      (add : SourceDefaultTreeAddEdgeRun removed tree node child root added)
      (storePending : stringKeyWrite added (.reference frame) "pending_child" (.integer child) = some pending)
      (triggerRead : deletionFrameOptional pending frame "trigger" = some trigger)
      (rootRead : deletionFrameOptional pending frame "r" = some previousRoot)
      (push : SourceDeletionPushRun stack child trigger previousRoot ⟨pending, before.owners⟩ childFrame after) :
      SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before (some childFrame) after
  | treeSkip
      (mode : stringKeyRead before.heap (.reference frame) "in_vc" = some (.boolean false))
      (excluded : deletionOverlapGuard before.heap intervals ci vc child = some false) :
      SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before none before
  | treePush {pending : Heap} {trigger previousRoot : Option Int} {childFrame : Nat} {after : OwnedHeap}
      (mode : stringKeyRead before.heap (.reference frame) "in_vc" = some (.boolean false))
      (included : deletionOverlapGuard before.heap intervals ci vc child = some true)
      (storePending : stringKeyWrite before.heap (.reference frame) "pending_child" (.integer child) = some pending)
      (triggerRead : deletionFrameOptional pending frame "trigger" = some trigger)
      (rootRead : deletionFrameOptional pending frame "r" = some previousRoot)
      (push : SourceDeletionPushRun stack child trigger previousRoot ⟨pending, before.owners⟩ childFrame after) :
      SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before (some childFrame) after

theorem sourceDeletionCandidate_effect {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node child : Int} {newFrame : Option Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners frame = some privateFrameRole)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | graphAbsent => exact deletionEffect_done _ _ _ _ _ _
  | graphVisited => exact deletionEffect_done _ _ _ _ _ _
  | treeSkip => exact deletionEffect_done _ _ _ _ _ _
  | graphPush mode member visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have first := sourceTreeRemoveEdge_history storage remove
    have second := sourceTreeAddEdge_history (maintainedHistory_projection storage first) add
    have edge := deletionEffect_primitives storage (maintainedBackendHistory_trans first second)
    have pending := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (edge.2 _ _ owned) storePending
    have start := deletionEffect_trans edge pending
    exact deletionEffect_trans start (deletionEffect_primitives (deletionEffect_storage storage start) (sourceDeletionPush_history push))
  | treePush mode included storePending triggerRead rootRead push =>
    have first := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) owned storePending
    exact deletionEffect_trans first (deletionEffect_primitives (deletionEffect_storage storage first) (sourceDeletionPush_history push))

theorem sourceDeletionCandidate_newOwner {before after : OwnedHeap}
    {tree intervals reverse graph ci vc visited stack frame address : Nat} {node child : Int} {newFrame : Option Nat}
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after)
    (created : newFrame = some address) : after.owners address = some privateFrameRole := by
  cases run with
  | graphAbsent => cases created
  | graphVisited => cases created
  | treeSkip => cases created
  | graphPush mode member visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    cases created; exact sourceDeletionPush_newOwner push
  | treePush mode included storePending triggerRead rootRead push => cases created; exact sourceDeletionPush_newOwner push

end LNF.Reducible.DfsD3
