module

public import LNF.Reducible.SourceDfsTreeEdgeHistory

public section

/-! Literal add_node_dfs after Tree methods. Every clock operand comes from
    actual current reads; chained reverse stores, +=2 and RHS-before-LHS final
    reverse assignment retain order. No desired final clock or storage input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceReverseWrite_history {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {key : Int} {value : Value} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  exact .otherWrite typed owned MaintainedAuxiliaryRole.reverse run (.done _)

inductive SourceAddNodeDfsRun (tree children intervals reverse : Nat) (node : Int) (childCell intervalCell : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | add {nodeAdded intervalled : OwnedHeap} {edgeHeap firstReverse secondReverse slotted afterHeap : Heap}
      {edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp : Int}
      {initialCell augmentedCell finalCell : Value}
      (treeNode : SourceDefaultTreeAddNodeRun tree children node childCell before nodeAdded)
      (edgeArgument : readAttribute nodeAdded.heap (.reference tree) "virtual_root" = some (.integer edgeRoot))
      (edge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree edgeRoot node edgeRoot edgeHeap)
      (intervalRootRead : readAttribute edgeHeap (.reference tree) "virtual_root" = some (.integer intervalRoot))
      (initialLookup : readSubscript edgeHeap (.reference intervals) (.integer intervalRoot) = some initialCell)
      (initialEnd : readSubscript edgeHeap initialCell (.integer 1) = some (.integer time))
      (interval : OwnedArrayStoreRun ⟨edgeHeap, nodeAdded.owners⟩ (.reference intervals) node intervalCell
        (.intervalList node) [.integer time, .integer (time + 1)] intervalled)
      (first : dictionaryWrite intervalled.heap (.reference reverse) time (.integer node) = some firstReverse)
      (second : dictionaryWrite firstReverse (.reference reverse) (time + 1) (.integer node) = some secondReverse)
      (augmentedRootRead : readAttribute secondReverse (.reference tree) "virtual_root" = some (.integer augmentedRoot))
      (augmentedLookup : readSubscript secondReverse (.reference intervals) (.integer augmentedRoot) = some augmentedCell)
      (augmentedEnd : readSubscript secondReverse augmentedCell (.integer 1) = some (.integer oldEnd))
      (slot : arraySet secondReverse augmentedCell 1 (.integer (oldEnd + 2)) = some slotted)
      (rhsRootRead : readAttribute slotted (.reference tree) "virtual_root" = some (.integer rhsRoot))
      (lhsRootRead : readAttribute slotted (.reference tree) "virtual_root" = some (.integer lhsRoot))
      (finalLookup : readSubscript slotted (.reference intervals) (.integer lhsRoot) = some finalCell)
      (finalEnd : readSubscript slotted finalCell (.integer 1) = some (.integer finalStamp))
      (last : dictionaryWrite slotted (.reference reverse) finalStamp (.integer rhsRoot) = some afterHeap) :
      SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before ⟨afterHeap, intervalled.owners⟩

theorem sourceAddNodeDfs_history {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    have edgeHistory := sourceTreeAddEdge_history nodeStorage edge
    have edgeStorage := maintainedHistory_projection nodeStorage edgeHistory
    have intervalStorage := maintainedStorage_intervalStore edgeStorage interval
    have firstHistory := sourceReverseWrite_history intervalStorage first
    have firstStorage := maintainedHistory_projection intervalStorage firstHistory
    have secondHistory := sourceReverseWrite_history firstStorage second
    have secondStorage := maintainedHistory_projection firstStorage secondHistory
    have array := arraySet_mutation slot
    have slotStorage := maintainedStorage_array secondStorage array
    have lastHistory := sourceReverseWrite_history slotStorage last
    exact maintainedBackendHistory_trans nodeHistory
      (maintainedBackendHistory_trans edgeHistory
        (.intervalStore interval (maintainedBackendHistory_trans firstHistory
          (maintainedBackendHistory_trans secondHistory (.array array lastHistory)))))

theorem sourceAddNodeDfs_maintained {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceAddNodeDfs_history storage run)

theorem sourceAddNodeDfs_attributeFrame {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} {entries : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    after.heap tree = before.heap tree := maintainedHistory_attributeFrame typed (sourceAddNodeDfs_history storage run)

end LNF.Reducible.DfsD3
