module

public import LNF.Reducible.SourceCallerRoot1KeyHistory

public section

/-! BOTH dictionaries have the same integer key domain. Actual registration
    writes both keys, actual cleanup deletes both, and source frames retain
    all other observations. Contents/order/closed graph members are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceCallerPairedKeys (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop :=
  ∀ key, sourceGraphKeyContains state.heap layout.successors key = sourceGraphKeyContains state.heap layout.predecessors key

theorem sourceGraphKeyContains_readFrame {before after : Heap} {dictionary : Nat} {key : Int}
    (beforeTyped : ∃ entries order, before dictionary = some (.dictionary entries order))
    (afterTyped : ∃ entries order, after dictionary = some (.dictionary entries order))
    (readFrame : readSubscript after (.reference dictionary) (.integer key) = readSubscript before (.reference dictionary) (.integer key)) :
    sourceGraphKeyContains after dictionary key = sourceGraphKeyContains before dictionary key := by
  obtain ⟨old,oldOrder,oldTyped⟩ := beforeTyped
  obtain ⟨next,nextOrder,nextTyped⟩ := afterTyped
  have equal : next key = old key := by simpa [readSubscript,nextTyped,oldTyped] using readFrame
  simp [sourceGraphKeyContains,nextTyped,oldTyped,equal]

theorem sourceCallerInsertionRegisterRun_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (run : SourceCallerInsertionRegisterRun layout node before after) : SourceCallerPairedKeys after layout := by
  have current := sourceCallerInsertionRegisterRun_memory memory run
  obtain ⟨successor,predecessor,succRead,predRead,rest⟩ := sourceCallerInsertionRegisterRun_freshSets memory different run
  intro key
  by_cases same : key = node
  · subst key
    exact (sourceGraphKeyContains_reference current.storage.successors.typed succRead).trans
      (sourceGraphKeyContains_reference current.storage.predecessors.typed predRead).symm
  · have queries := sourceCallerInsertionRegisterRun_otherKeys memory different same run
    have left := sourceGraphKeyContains_readFrame memory.storage.successors.typed current.storage.successors.typed queries.1
    have right := sourceGraphKeyContains_readFrame memory.storage.predecessors.typed current.storage.predecessors.typed queries.2
    exact left.trans ((paired key).trans right.symm)

theorem sourceCallerInsertionRegisterLoop_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) : SourceCallerPairedKeys after layout := by
  induction run with
  | done => exact paired
  | present guard tail ih => exact ih memory paired
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_pairedKeys memory different paired head)

theorem sourceCallerInsertionCleanupRun_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (run : SourceCallerInsertionCleanupRun layout node before after) : SourceCallerPairedKeys after layout := by
  have current := sourceCallerInsertionCleanupRun_memory memory run
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have objects := sourceCallerInsertionCleanupRun_graphObjects memory different succTyped predTyped run
  intro key
  by_cases same : key = node
  · subst key
    simp [sourceGraphKeyContains,objects.1,objects.2]
  · have queries := sourceCallerInsertionCleanupRun_otherKeys memory different same run
    have left := sourceGraphKeyContains_readFrame memory.storage.successors.typed current.storage.successors.typed queries.1
    have right := sourceGraphKeyContains_readFrame memory.storage.predecessors.typed current.storage.predecessors.typed queries.2
    exact left.trans ((paired key).trans right.symm)

theorem sourceCallerInsertionCleanupLoop_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) : SourceCallerPairedKeys after layout := by
  induction run with
  | done => exact paired
  | skip guard tail ih => exact ih memory paired
  | remove guard head tail ih =>
    exact ih (sourceCallerInsertionCleanupRun_memory memory head)
      (sourceCallerInsertionCleanupRun_pairedKeys memory different paired head)

theorem sourceCallerEdgeRun_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {method : NativeGraphSetMethod}
    {source target : Int} (memory : SourceJointCallerMemory before layout) (paired : SourceCallerPairedKeys before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) : SourceCallerPairedKeys after layout := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped run
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped run
  intro key
  simpa only [sourceGraphKeyContains,succFrame,predFrame] using paired key

theorem graphPayloadFrame_callerPairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (paired : SourceCallerPairedKeys before layout)
    (frame : GraphPayloadFrame before after) : SourceCallerPairedKeys after layout := by
  have succFrame := (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  intro key
  simpa only [sourceGraphKeyContains,succFrame,predFrame] using paired key

end LNF.Reducible.DfsD3
