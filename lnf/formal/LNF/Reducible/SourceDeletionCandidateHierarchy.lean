module

public import LNF.Reducible.SourceDeletionIteratorDecoding

public section

/-! Actual candidate parent/root reads derive semantic reparenting and the
    produced child/parent hierarchy. No AFTER hierarchy or chosen parent input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem privateStackAppend_ownedTreeFrame {before : OwnedHeap} {after : Heap} {stack : Nat} {value : Value}
    (owned : before.owners stack = some (.privateStorage 22))
    (run : arrayAppend before.heap (.reference stack) value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  have actual := run
  cases typed : before.heap stack <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact ownedTreeFrame_ofRole rfl (arrayAppend_roleFrame typed owned actual)

theorem sourceDeletionPush_ownedTreeFrame {before after : OwnedHeap} {stack frame : Nat} {node : Int} {trigger root : Option Int}
    (live : StorageLive before) (owned : before.owners stack = some (.privateStorage 22))
    (run : SourceDeletionPushRun stack node trigger root before frame after) : OwnedTreeFrame before after := by
  cases run with
  | push allocate append =>
    have first := ownedTreeFrame_allocation live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact nodeClock_ownedTreeFrame_trans first (privateStackAppend_ownedTreeFrame current append)

theorem sourceCandidateParent_decoded {state : OwnedHeap} {layout : ChildLayout N} {parents : Nat} {root child : N}
    {tree : HybridTree N} {dictionary : Value} {parent : Int}
    (memory : GraphHierarchy state layout parents root tree)
    (field : readAttribute state.heap (.reference layout.tree) "pred" = some dictionary)
    (read : readSubscript state.heap dictionary (.integer (layout.label child)) = some (.integer parent)) :
    ∃ oldParent : N, tree.parent child = some oldParent ∧ layout.label oldParent = parent := by
  have same : dictionary = .reference parents := Option.some.inj (field.symm.trans memory.hierarchy.parentField)
  rw [same] at read
  have equal : sourceNodeValue layout.label (tree.parent child) = .integer parent :=
    Option.some.inj ((memory.hierarchy.parentReads child).symm.trans read)
  cases old : tree.parent child with
  | none => simp [old,sourceNodeValue] at equal
  | some oldParent => exact ⟨oldParent,rfl,by simpa [old,sourceNodeValue] using equal⟩

theorem sourceDeletionCandidate_hierarchy [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph ci vc visited stack frame : Nat} {root node child : N} {tree : HybridTree N} {newFrame : Option Nat}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (frameOwned : before.owners frame = some privateFrameRole) (stackOwned : before.owners stack = some (.privateStorage 22))
    (run : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame
      (layout.label node) (layout.label child) before newFrame after) :
    ∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  cases run with
  | graphAbsent => exact ⟨tree,memory,rootRead⟩
  | graphVisited => exact ⟨tree,memory,rootRead⟩
  | treeSkip => exact ⟨tree,memory,rootRead⟩
  | treePush mode included storePending triggerRead previousRoot push =>
    have first := privateFrameWrite_ownedTreeFrame frameOwned storePending
    have currentStorage := deletionEffect_storage storage (deletionEffect_privateWrite (tree := layout.tree) (children := layout.dictionary)
      (intervals := intervals) (reverse := reverse) (graph := graph) frameOwned storePending)
    have second := sourceDeletionPush_ownedTreeFrame currentStorage.core.live stackOwned push
    have effect := nodeClock_ownedTreeFrame_trans first second
    exact ⟨tree,graphHierarchy_afterOwnedTreeFrame memory effect,
      (ownedTreeFrame_attribute effect memory.hierarchy.children.treeOwned "virtual_root").trans rootRead⟩
  | @graphPush removed added pending dictionary parent sourceRoot trigger previousRoot childFrame finalState mode member visitedRead parentField parentRead remove add storePending triggerRead previousRootRead push =>
    obtain ⟨oldParent,oldParentRead,parentLabel⟩ := sourceCandidateParent_decoded memory parentField parentRead
    have rootLabel : sourceRoot = layout.label root := Value.integer.inj (Option.some.inj ((sourceTreeRemoveEdge_rootRead remove).symm.trans rootRead))
    have actualRemove : SourceDefaultTreeRemoveEdgeRun before.heap layout.tree (layout.label oldParent) (layout.label child) (layout.label root) removed := by simpa [parentLabel,rootLabel] using remove
    have actualAdd : SourceDefaultTreeAddEdgeRun removed layout.tree (layout.label node) (layout.label child) (layout.label root) added := by simpa [rootLabel] using add
    have removeWrites : TreeRemoveWriteRun before.heap (.reference layout.tree) (layout.label oldParent) (layout.label child) (layout.label root) removed := by
      cases actualRemove with
      | returned body depthFalse checkFalse => exact .run body (.done _)
    have addWrites : TreeAddWriteRun removed (.reference layout.tree) (layout.label node) (layout.label child) (layout.label root) added := by
      cases actualAdd with
      | virtualReturn header virtual rootField append => exact .run (.virtualAppend header virtual rootField append) (.done _)
      | realReturn different body depthFalse checkFalse => exact .run body (.done _)
    have reparented := graphHierarchy_afterReparent memory oldParent node child oldParentRead removed added removeWrites addWrites
    have rootAfterAdd := ((treeAddWrite_attribute_frame "virtual_root" addWrites).trans (treeRemoveWrite_attribute_frame "virtual_root" removeWrites)).trans rootRead
    have h1 := sourceTreeRemoveEdge_history storage remove
    have s1 := maintainedHistory_projection storage h1
    have h2 := sourceTreeAddEdge_history s1 add
    have s2 := maintainedHistory_projection s1 h2
    have frameOwner := maintainedHistory_oldOwners storage (maintainedBackendHistory_trans h1 h2) _ _ frameOwned
    have stackOwner := maintainedHistory_oldOwners storage (maintainedBackendHistory_trans h1 h2) _ _ stackOwned
    have first := privateFrameWrite_ownedTreeFrame (before := ⟨added,before.owners⟩) frameOwner storePending
    have s3 := deletionEffect_storage s2 (deletionEffect_privateWrite (tree := layout.tree) (children := layout.dictionary)
      (intervals := intervals) (reverse := reverse) (graph := graph) frameOwner storePending)
    have second := sourceDeletionPush_ownedTreeFrame s3.core.live stackOwner push
    have effect := nodeClock_ownedTreeFrame_trans first second
    exact ⟨reparentedHierarchy tree root oldParent node child,graphHierarchy_afterOwnedTreeFrame reparented effect,
      (ownedTreeFrame_attribute effect reparented.hierarchy.children.treeOwned "virtual_root").trans rootAfterAdd⟩

end LNF.Reducible.DfsD3
