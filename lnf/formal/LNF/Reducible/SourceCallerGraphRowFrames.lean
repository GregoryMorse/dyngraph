module

public import LNF.Reducible.SourceCallerGraphRowExtension

public section

/-! Actual registration extends unique graph rows; cleanup restricts them.
    Paired native edge methods and source-produced graph frames retain reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerGraphRowsUnique_restrict {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (unique : SourceCallerGraphRowsUnique before layout)
    (successors : ∀ key cell, readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference cell) →
      readSubscript before.heap (.reference layout.successors) (.integer key) = some (.reference cell))
    (predecessors : ∀ key cell, readSubscript after.heap (.reference layout.predecessors) (.integer key) = some (.reference cell) →
      readSubscript before.heap (.reference layout.predecessors) (.integer key) = some (.reference cell)) :
    SourceCallerGraphRowsUnique after layout := by
  exact ⟨fun first second => unique.successors (successors _ _ first) (successors _ _ second),
    fun first second => unique.predecessors (predecessors _ _ first) (predecessors _ _ second),
    fun first second => unique.separated (successors _ _ first) (predecessors _ _ second)⟩

theorem sourceCallerInsertionRegisterRun_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerInsertionRegisterRun layout node before after) : SourceCallerGraphRowsUnique after layout := by
  obtain ⟨successor,predecessor,succRead,predRead,newDifferent,succNew,predNew⟩ := sourceCallerInsertionRegisterRun_freshRows memory different run
  exact sourceCallerGraphRowsUnique_extend unique succRead predRead newDifferent succNew predNew
    (fun key notNode => sourceCallerInsertionRegisterRun_otherKeys memory different notNode run)

theorem sourceCallerInsertionRegisterLoop_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) : SourceCallerGraphRowsUnique after layout := by
  induction run with
  | done => exact unique
  | present guard tail ih => exact ih memory unique
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_graphRowsUnique memory different unique head)

theorem sourceCallerInsertionCleanupRun_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerInsertionCleanupRun layout node before after) : SourceCallerGraphRowsUnique after layout := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have objects := sourceCallerInsertionCleanupRun_graphObjects memory different succTyped predTyped run
  apply sourceCallerGraphRowsUnique_restrict unique
  · intro key cell read
    by_cases atNode : key = node
    · simp [readSubscript,objects.1,atNode] at read
    · exact (sourceCallerInsertionCleanupRun_otherKeys memory different atNode run).1.symm.trans read
  · intro key cell read
    by_cases atNode : key = node
    · simp [readSubscript,objects.2,atNode] at read
    · exact (sourceCallerInsertionCleanupRun_otherKeys memory different atNode run).2.symm.trans read

theorem sourceCallerInsertionCleanupLoop_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) : SourceCallerGraphRowsUnique after layout := by
  induction run with
  | done => exact unique
  | skip guard tail ih => exact ih memory unique
  | remove guard head tail ih =>
    exact ih (sourceCallerInsertionCleanupRun_memory memory head)
      (sourceCallerInsertionCleanupRun_graphRowsUnique memory different unique head)

theorem sourceCallerEdgeRun_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {method : NativeGraphSetMethod}
    {source target : Int} (memory : SourceJointCallerMemory before layout) (unique : SourceCallerGraphRowsUnique before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) : SourceCallerGraphRowsUnique after layout := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped run
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped run
  exact sourceCallerGraphRowsUnique_restrict unique
    (by intro key cell read; simpa only [readSubscript,succFrame] using read)
    (by intro key cell read; simpa only [readSubscript,predFrame] using read)

theorem graphPayloadFrame_callerGraphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (unique : SourceCallerGraphRowsUnique before layout)
    (frame : GraphPayloadFrame before after) : SourceCallerGraphRowsUnique after layout := by
  have succFrame := (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact sourceCallerGraphRowsUnique_restrict unique
    (by intro key cell read; simpa only [readSubscript,succFrame] using read)
    (by intro key cell read; simpa only [readSubscript,predFrame] using read)

end LNF.Reducible.DfsD3
