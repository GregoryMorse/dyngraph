module

public import LNF.Reducible.SourceDfsMaintainedPrivateFields

public section

/-! Existing guarded Tree footprints, mutable clear and actual timestamp
    traces derive maintained history. Level ownership is from current field
    reads, dictionary type from successful writes; no computed-depth premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem treeLevelWriteRun_maintainedHistory {heap after : Heap} {owners : StorageOwners}
    {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage ⟨heap, owners⟩ tree children intervals reverse graph)
    (run : TreeLevelWriteRun (.reference tree) heap after) :
    MaintainedBackendHistory tree children intervals reverse graph ⟨heap, owners⟩ ⟨after, owners⟩ := by
  induction run with
  | done => exact .done _
  | write fieldRead write rest ih =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "level" .levelDictionary (by decide) _ fieldRead
    rw [reference] at write
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType write
    have history : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
      .otherWrite typed owned MaintainedAuxiliaryRole.level write (.done _)
    exact maintainedBackendHistory_trans history (ih (maintainedHistory_projection storage history))

theorem treeRemoveWriteRun_maintainedHistory {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TreeRemoveWriteRun before.heap (.reference tree) source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | run body depth =>
    have core := treeRemoveCore_maintainedHistory storage body
    exact maintainedBackendHistory_trans core
      (treeLevelWriteRun_maintainedHistory (maintainedHistory_projection storage core) depth)

theorem treeAddWriteRun_maintainedHistory {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TreeAddWriteRun before.heap (.reference tree) source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | run body depth =>
    have core := treeAddCore_maintainedHistory storage body
    exact maintainedBackendHistory_trans core
      (treeLevelWriteRun_maintainedHistory (maintainedHistory_projection storage core) depth)

universe u
variable {N : Type u}

theorem heapMutableClearRun_maintainedHistory [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {address index intervals reverse graph : Nat} {tree result : HybridTree N}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (run : HeapMutableClearRun layout root node address index before tree after result) :
    MaintainedBackendHistory layout.tree layout.dictionary intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | step read remove rest ih =>
    have history := treeRemoveWriteRun_maintainedHistory storage remove
    exact maintainedBackendHistory_trans history (ih (maintainedHistory_projection storage history))

theorem sourceEncodedReparent_maintainedHistory {before : OwnedHeap} {after : Heap} {layout : SourceLoopLayout N}
    {root node child oldParent : N} {env : Environment}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (run : SourceEncodedReparentRun layout root node child oldParent before.heap env after) :
    MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    have removes := treeRemoveWriteRun_maintainedHistory storage remove
    exact maintainedBackendHistory_trans removes
      (treeAddWriteRun_maintainedHistory (maintainedHistory_projection storage removes) add)

theorem timestampHeapRun_maintainedHistory {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TimestampHeapRun (.reference intervals) (.reference reverse) node index time before.heap after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | write lookup slot reverseWrite =>
    have mutation := arraySet_mutation slot
    exact .array mutation (sourceReverseWrite_history (maintainedStorage_array storage mutation) reverseWrite)

theorem optionalTimestampRun_maintainedHistory {before after : OwnedHeap}
    {tree children intervals reverse graph index : Nat} {node time : Int} {enabled : Prop}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OptionalTimestampRun (.reference intervals) (.reference reverse) node index time enabled before after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | skip => exact .done _
  | write allowed actual => exact timestampHeapRun_maintainedHistory storage actual

end LNF.Reducible.DfsD3
