module

public import LNF.Reducible.SourceDfsTreeNodeRuns

public section

/-! Project the ACTUAL normal node-method statements into maintained provenance.
    The method execution is given; its primitive history is DERIVED. Current
    parent dictionary type comes from actual write/delete and ownership from
    the preceding core field read, never a supplied metadata/after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddNode_history {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) []
        ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType parentAssign
    exact .childStore childRun (.otherWrite typed parentOwner MaintainedAuxiliaryRole.parent parentAssign
      (.array (arrayAppend_mutation _ _ _ _ append) (.done _)))

theorem sourceTreeRemoveNode_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | @remove childHeap parentHeap afterHeap parents root rootChildren guard childField childDelete parentField parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    have childStorage := maintainedStorage_childDelete storage childDelete
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType parentDelete
    exact .childDelete childDelete (.otherDelete typed parentOwner MaintainedAuxiliaryRole.parent parentDelete
      (.array (arrayRemove_mutation _ _ _ _ erase) (.done _)))

theorem sourceTreeAddNode_maintained {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceTreeAddNode_history storage run)

theorem sourceTreeRemoveNode_maintained {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceTreeRemoveNode_history storage run)

inductive SourceDefaultTreeNodeHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceDefaultTreeNodeHistory tree children intervals reverse graph state state
  | addNode {before middle after : OwnedHeap} {node : Int} {cell : Nat}
      (head : SourceDefaultTreeAddNodeRun tree children node cell before middle)
      (tail : SourceDefaultTreeNodeHistory tree children intervals reverse graph middle after) :
      SourceDefaultTreeNodeHistory tree children intervals reverse graph before after
  | removeNode {before middle after : OwnedHeap} {node : Int}
      (head : SourceDefaultTreeRemoveNodeRun tree children node before middle)
      (tail : SourceDefaultTreeNodeHistory tree children intervals reverse graph middle after) :
      SourceDefaultTreeNodeHistory tree children intervals reverse graph before after
  | primitive {before middle after : OwnedHeap}
      (head : MaintainedBackendHistory tree children intervals reverse graph before middle)
      (tail : SourceDefaultTreeNodeHistory tree children intervals reverse graph middle after) :
      SourceDefaultTreeNodeHistory tree children intervals reverse graph before after
  | restore {before middle after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (head : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before middle)
      (tail : SourceDefaultTreeNodeHistory tree children intervals reverse graph middle after) :
      SourceDefaultTreeNodeHistory tree children intervals reverse graph before after

theorem sourceTreeNodeHistory_transactions {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeNodeHistory tree children intervals reverse graph before after) :
    SourceBackendTransactionHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | addNode head tail ih =>
    have history := sourceTreeAddNode_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | removeNode head tail ih =>
    have history := sourceTreeRemoveNode_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | primitive head tail ih => exact .mutate head (ih (maintainedHistory_projection storage head))
  | restore head tail ih => exact .restore head (ih (sourceDfsRestore_maintained storage head))

theorem sourceTreeNodeHistory_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeNodeHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  sourceBackendTransactions_projection storage (sourceTreeNodeHistory_transactions storage run)

end LNF.Reducible.DfsD3
