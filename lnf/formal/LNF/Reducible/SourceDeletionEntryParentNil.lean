module

public import LNF.Reducible.SourceDeletionCandidateParentNil

public section

/-! Literal graph-entry clear is joined with actual set removal and iterator
    allocation. Current hierarchy/root match are derived through SAME operations;
    no future field/owner/decoded-child/final hierarchy certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceNativeGraphSet_ownedTreeFrame {before : OwnedHeap} {after : Heap} {receiver : Nat} {value : Int} {method : NativeGraphSetMethod} {role : StorageRole}
    (owned : before.owners receiver = some role) (foreign : role.isTree = false)
    (run : SourceNativeGraphSetRun method before.heap (.reference receiver) value after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  intro address oldRole oldOwned isTree
  have different : address ≠ receiver := storage_roles_separate before.owners _ _ _ _ oldOwned owned
    (by intro equal; rw [equal,foreign] at isTree; cases isTree)
  exact ⟨sourceNativeGraphSetRun_addressFrame different run,rfl⟩

theorem sourceDeletionIteratorCreate_existingFrame {before after : OwnedHeap} {tree graph reverse vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | native source typed allocate => exact allocateOwned_existingObjects allocate
  | reverseKeys source typed allocate => exact allocateOwned_existingObjects allocate

theorem sourceTreeRemoveEdge_rootRead {heap after : Heap} {tree : Nat} {source target root : Int}
    (run : SourceDefaultTreeRemoveEdgeRun heap tree source target root after) :
    readAttribute heap (.reference tree) "virtual_root" = some (.integer root) := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip header => exact header.rootRead
    | virtualErase header => exact header.rootRead
    | real header => exact header.rootRead

theorem sourceDeletionClear_rootMatched {heap after : Heap} {tree array index : Nat} {node actualRoot root : Int}
    (rootRead : readAttribute heap (.reference tree) "virtual_root" = some (.integer root))
    (run : SourceDeletionClearRun tree node actualRoot array index heap after) : actualRoot = root ∨ after = heap := by
  cases run with
  | done => exact Or.inr rfl
  | step read remove tail =>
    exact Or.inl (Value.integer.inj (Option.some.inj ((sourceTreeRemoveEdge_rootRead remove).symm.trans rootRead)))

universe u
variable {N : Type u}

theorem sourceDeletionEnteredTail_hierarchy_parentNil [DecidableEq N] {before after : OwnedHeap}
    {layout : ChildLayout N} {parents intervals reverse graph vc : Nat} {root node : N} {tree : HybridTree N} {mode : Bool} {cursor : Value}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (nilParents : ParentNilContents before.heap parents (layout.label root))
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (vcOwned : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionEnteredTailRun mode layout.tree graph reverse vc (layout.label node) before cursor after) :
    ∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧ ParentNilContents after.heap parents (layout.label root) := by
  cases run with
  | tree falseMode iterator =>
    have frame : OwnedTreeFrame before after := by
      cases iterator with
      | native source typed allocate => exact ownedTreeFrame_allocation storage.core.live allocate
      | reverseKeys source typed allocate => exact ownedTreeFrame_allocation storage.core.live allocate
    exact ⟨tree,graphHierarchy_afterOwnedTreeFrame memory frame,
      parentNilContents_existingFrame nilParents (sourceDeletionIteratorCreate_existingFrame iterator)⟩
  | @graph removed cleared dictionary array actualRoot cursor after trueMode remove field capture clear iterator =>
    have frame := sourceNativeGraphSet_ownedTreeFrame vcOwned rfl remove
    have first := graphHierarchy_afterOwnedTreeFrame memory frame
    have firstNil := parentNilContents_ownedTreeFrame nilParents memory.hierarchy.parentOwner frame
    have firstRoot := (ownedTreeFrame_attribute frame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have captures : ChildIteratorCapture removed (.reference layout.tree) (layout.label node) array := .capture field capture
    have firstStorage := maintainedHistory_projection storage (sourceNativeGraphSetRun_history remove)
    have result : ∃ result : HybridTree N, GraphHierarchy ⟨cleared,before.owners⟩ layout parents root result ∧
        ParentNilContents cleared parents (layout.label root) := by
      rcases sourceDeletionClear_rootMatched firstRoot clear with same | unchanged
      · rw [same] at clear
        exact sourceDeletionClear_captured_parentNil (before := ⟨removed,before.owners⟩) first firstNil captures clear
      · rw [unchanged]
        exact ⟨tree,first,firstNil⟩
    obtain ⟨resultTree,current,currentNil⟩ := result
    have currentStorage := maintainedHistory_projection firstStorage (sourceDeletionClear_history firstStorage clear)
    have lastFrame : OwnedTreeFrame ⟨cleared,before.owners⟩ after := by
      cases iterator with
      | native source typed allocate => exact ownedTreeFrame_allocation currentStorage.core.live allocate
      | reverseKeys source typed allocate => exact ownedTreeFrame_allocation currentStorage.core.live allocate
    exact ⟨resultTree,graphHierarchy_afterOwnedTreeFrame current lastFrame,
      parentNilContents_existingFrame currentNil (sourceDeletionIteratorCreate_existingFrame iterator)⟩

end LNF.Reducible.DfsD3
