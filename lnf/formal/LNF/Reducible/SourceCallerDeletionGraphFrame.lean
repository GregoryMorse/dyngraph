module

public import LNF.Reducible.SourceCallerGraphReferenceFrame
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Protected deletion composes actual removal, binder and cleanup.
Graph dictionaries are preserved; graph set contents may change.
Non-tree row coverage is separate from the stronger graph-only frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem graphFrame_retained {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {root : Int} {nodes : List Int} (memory : SourceJointCallerMemory before layout)
    (retained : ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (frame : GraphPayloadFrame before after) :
    ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers after.heap cell neighbor := by
  intro node member
  rcases retained node member with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
  · exact Or.inl root
  · have owner := sourceCallerGraphReference_owned memory selected read
    have cellFrame := (frame _ _ owner (by simp [GraphPayloadRegion,graphSuccessorRole])).1
    have dictionaryFrame : after.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
      · exact (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    exact Or.inr ⟨dictionary,cell,neighbor,selected,
      by simpa only [readSubscript,dictionaryFrame] using read,
      by simpa only [nativeSetMembers,nativeIntSetContains,cellFrame] using incident⟩

theorem sourceRedSeqDeletionRun_protectedCleanup_graphDictionaryFrame
    {before deleted bound after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target : Int}
    {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (unique : SourceCallerGraphRowsUnique before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (retained : ∀ node ∈ [source,target], node = root ∨ ∃ dictionary cell neighbor,
      ((dictionary = layout.successors ∧ (node ≠ source ∨ neighbor ≠ target)) ∨
       (dictionary = layout.predecessors ∧ (node ≠ target ∨ neighbor ≠ source))) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
    (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted bound .returnedNone)
    (cleanup : SourceCallerDeletionCleanupLoop layout root [source,target] bound after) :
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  have deletedMemory := sourceJointCallerMemory_edge memory remove
  have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
  obtain ⟨te,to,tt⟩ := memory.storage.core.fields.attributes
  have treeFrame := sourceCallerEdgeRun_nonSetFrame remove _ _ tt trivial
  have childField' : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
    simpa only [readAttribute,treeFrame] using childField
  have result := sourceRedSeqDeletionBinderRun_result deletedMemory childField' deletedReads binder
  have deletedRetained := sourceCallerRemoval_survivingIncidence memory unique retained remove
  have boundRetained := graphFrame_retained deletedMemory deletedRetained result.2.1
  have same := sourceCallerDeletionCleanupLoop_nonisolated result.1 boundRetained cleanup
  subst after
  obtain ⟨se,so,st⟩ := memory.storage.successors.typed
  obtain ⟨pe,po,pt⟩ := memory.storage.predecessors.typed
  have succFrame := (result.2.1 _ _ deletedMemory.storage.successors.owned
    (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (result.2.1 _ _ deletedMemory.storage.predecessors.owned
    (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨succFrame.trans (sourceCallerEdgeRun_dictionaryFrame st remove),
    predFrame.trans (sourceCallerEdgeRun_dictionaryFrame pt remove)⟩

theorem sourceRedSeqDeletionRun_nonTree_protectedCleanup_rowDomainGraphFrame
    {before deleted bound after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target parent : Int} {dictionary : Value}
    {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (unique : SourceCallerGraphRowsUnique before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (parentField : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some dictionary)
    (parentRead : readSubscript before.heap dictionary (.integer target) = some (.integer parent))
    (nonTree : parent ≠ source)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (retained : ∀ node ∈ [source,target], node = root ∨ ∃ dictionary cell neighbor,
      ((dictionary = layout.successors ∧ (node ≠ source ∨ neighbor ≠ target)) ∨
       (dictionary = layout.predecessors ∧ (node ≠ target ∨ neighbor ≠ source))) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
    (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted bound .returnedNone)
    (cleanup : SourceCallerDeletionCleanupLoop layout root [source,target] bound after) :
    (after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors) ∧
    (∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none)) := by
  exact ⟨sourceRedSeqDeletionRun_protectedCleanup_graphDictionaryFrame memory unique childField reads retained remove binder cleanup,
    sourceRedSeqDeletionRun_nonTree_protectedCleanup_keyCoverage memory unique childField reads parentField parentRead nonTree coverage retained remove binder cleanup⟩

end LNF.Reducible.DfsD3
