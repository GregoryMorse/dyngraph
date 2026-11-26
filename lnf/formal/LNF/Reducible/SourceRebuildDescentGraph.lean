module

public import LNF.Reducible.SourceCallerRebuildContinuation
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Actual descent protects semantic graph reads through source tree effects
    and tuple pushes. Generic maintained histories allow graph writes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem graphPayloadFrame_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (frame : GraphPayloadFrame before after) : GraphInputReads after.heap layout root successors := by
  have dictionary := (frame _ _ registry.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  refine ⟨?_,?_,?_,reads.realChildren⟩
  · simpa only [dictionary] using reads.dictionary
  · intro node real
    simpa only [readSubscript,dictionary] using reads.cellRead node real
  · intro node real
    obtain ⟨cell,values,reference,owned,typed⟩ := registry.cells _ _ (reads.cellRead node real)
    have same : layout.cell node = cell := Value.reference.inj reference
    subst cell
    exact (frame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])).1.trans (reads.sets node real)

theorem sourceTreeAddEdge_semanticGraphReads {N : Type u} {before : OwnedHeap} {after : Heap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse : Nat} {source target virtual : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target virtual after) :
    GraphInputReads after layout root successors := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    exact arrayMutation_semanticGraphReads reads (arrayAppend_mutation _ _ _ _ append)
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append =>
      exact arrayMutation_semanticGraphReads reads (arrayAppend_mutation _ _ _ _ append)
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have first := arrayRemove_mutation _ _ _ _ erase
      have second := arrayAppend_mutation _ _ _ _ append
      have current := maintainedStorage_array (maintainedStorage_array storage first) second
      have currentReads := arrayMutation_semanticGraphReads (arrayMutation_semanticGraphReads reads first) second
      obtain ⟨parentAddress,reference,owned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) dictionary parentRead
      rw [reference] at assign
      have frame := graphDictionaryWrite_frame (before := ⟨h2,before.owners⟩) owned
        (by simp [GraphPayloadRegion]) assign
      exact graphPayloadFrame_semanticGraphReads current.graph currentReads frame

theorem sourceRebuildTuplePush_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {stack : Nat} {node : Int} {pre : Value}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    GraphInputReads after.heap layout root successors := by
  cases run with
  | push allocate append =>
    have allocatedReads := graphPayloadFrame_semanticGraphReads registry reads (graphPayloadFrame_allocate live allocate)
    exact arrayMutation_semanticGraphReads allocatedReads (arrayAppend_mutation _ _ _ _ append)

theorem sourceRebuildDescend_semanticGraphReads {N : Type u} {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {tree children intervals reverse stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    GraphInputReads after.heap layout root successors := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeReads := graphPayloadFrame_semanticGraphReads storage.graph reads (sourceTreeAddNode_graphFrame storage treeNode)
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have edgeReads := sourceTreeAddEdge_semanticGraphReads nodeStorage nodeReads treeEdge
    have parentReads := sourceRebuildTuplePush_semanticGraphReads edgeStorage.core.live edgeStorage.graph edgeReads parentPush
    have parentStorage := maintainedHistory_projection edgeStorage (sourceRebuildTuplePush_history parentPush)
    exact sourceRebuildTuplePush_semanticGraphReads parentStorage.core.live parentStorage.graph parentReads childPush

end LNF.Reducible.DfsD3
