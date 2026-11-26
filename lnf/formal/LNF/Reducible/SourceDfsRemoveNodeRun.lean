module

public import LNF.Reducible.SourceDfsRemoveNodeLoop

public section

/-! Entire literal remove_node_dfs, including actual range capture and current
    end-derived reverse deletes, then interval-key delete. No clock output or
    compiled history/correctness certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRemoveNodeDfsRun (tree children intervals reverse : Nat) (node : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | remove {edgeHeap : Heap} {nodeRemoved : OwnedHeap} {loopHeap firstDeleted secondDeleted afterHeap : Heap}
      {edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd : Int}
      {startCell limitCell firstCell secondCell : Value}
      (edgeArgument : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer edgeRoot))
      (edge : SourceDefaultTreeRemoveEdgeRun before.heap tree edgeRoot node edgeRoot edgeHeap)
      (treeNode : SourceDefaultTreeRemoveNodeRun tree children node ⟨edgeHeap, before.owners⟩ nodeRemoved)
      (startLookup : readSubscript nodeRemoved.heap (.reference intervals) (.integer node) = some startCell)
      (startRead : readSubscript nodeRemoved.heap startCell (.integer 1) = some (.integer startEnd))
      (limitRootRead : readAttribute nodeRemoved.heap (.reference tree) "virtual_root" = some (.integer limitRoot))
      (limitLookup : readSubscript nodeRemoved.heap (.reference intervals) (.integer limitRoot) = some limitCell)
      (limitRead : readSubscript nodeRemoved.heap limitCell (.integer 1) = some (.integer limitEnd))
      (loop : SourceRemoveNodeRangeLoop intervals reverse (limitEnd + 1) (startEnd + 1) nodeRemoved.heap loopHeap)
      (firstRootRead : readAttribute loopHeap (.reference tree) "virtual_root" = some (.integer firstRoot))
      (firstLookup : readSubscript loopHeap (.reference intervals) (.integer firstRoot) = some firstCell)
      (firstRead : readSubscript loopHeap firstCell (.integer 1) = some (.integer firstEnd))
      (firstDelete : dictionaryDelete loopHeap (.reference reverse) (firstEnd + 1) = some firstDeleted)
      (secondRootRead : readAttribute firstDeleted (.reference tree) "virtual_root" = some (.integer secondRoot))
      (secondLookup : readSubscript firstDeleted (.reference intervals) (.integer secondRoot) = some secondCell)
      (secondRead : readSubscript firstDeleted secondCell (.integer 1) = some (.integer secondEnd))
      (secondDelete : dictionaryDelete firstDeleted (.reference reverse) (secondEnd + 2) = some secondDeleted)
      (intervalDelete : dictionaryDelete secondDeleted (.reference intervals) node = some afterHeap) :
      SourceRemoveNodeDfsRun tree children intervals reverse node before ⟨afterHeap, nodeRemoved.owners⟩

theorem sourceRemoveNodeDfs_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | @remove edgeHeap nodeRemoved loopHeap firstDeleted secondDeleted afterHeap edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd startCell limitCell firstCell secondCell edgeArgument edge treeNode startLookup startRead limitRootRead limitLookup limitRead loop firstRootRead firstLookup firstRead firstDelete secondRootRead secondLookup secondRead secondDelete intervalDelete =>
    have edgeHistory := sourceTreeRemoveEdge_history storage edge
    have edgeStorage := maintainedHistory_projection storage edgeHistory
    have nodeHistory := sourceTreeRemoveNode_history edgeStorage treeNode
    have nodeStorage := maintainedHistory_projection edgeStorage nodeHistory
    have loopHistory := sourceRemoveNodeRangeLoop_history nodeStorage loop
    have loopStorage := maintainedHistory_projection nodeStorage loopHistory
    have firstHistory := sourceReverseDelete_history loopStorage firstDelete
    have firstStorage := maintainedHistory_projection loopStorage firstHistory
    have secondHistory := sourceReverseDelete_history firstStorage secondDelete
    exact maintainedBackendHistory_trans edgeHistory
      (maintainedBackendHistory_trans nodeHistory
        (maintainedBackendHistory_trans loopHistory
          (maintainedBackendHistory_trans firstHistory
            (maintainedBackendHistory_trans secondHistory (.intervalDelete intervalDelete (.done _))))))

theorem sourceRemoveNodeDfs_maintained {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceRemoveNodeDfs_history storage run)

end LNF.Reducible.DfsD3
