module

public import LNF.Reducible.SourceCallerMixedRejectedOriginalSnapshot

public section

/-! Actual root1 guard and other-key writes retain BOTH root dictionary
    references. Existing source graph frames transport arbitrary key reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterLoop_root1Reads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer 1) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor))
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) := by
  induction run with
  | done => exact ⟨succRead,predRead⟩
  | present guard tail ih => exact ih memory succRead predRead
  | @fresh node rest initial middle final guard head tail ih =>
    have notRoot : node ≠ 1 := by
      intro same
      subst node
      have present := sourceGraphKeyContains_reference memory.storage.successors.typed succRead
      rw [present] at guard
      cases guard
    have queries := sourceCallerInsertionRegisterRun_otherKeys memory differentDictionaries (Ne.symm notRoot) head
    exact ih (sourceCallerInsertionRegisterRun_memory memory head) (queries.1.trans succRead) (queries.2.trans predRead)

theorem sourceCallerInsertionCleanupLoop_root1Reads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer 1) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor))
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) := by
  induction run with
  | done => exact ⟨succRead,predRead⟩
  | skip guard tail ih => exact ih memory succRead predRead
  | @remove node rest initial middle final guard head tail ih =>
    have notRoot : node ≠ 1 := by
      intro same
      subst node
      rw [sourceCallerInsertionCleanupGuard_root] at guard
      cases guard
    have queries := sourceCallerInsertionCleanupRun_otherKeys memory differentDictionaries (Ne.symm notRoot) head
    exact ih (sourceCallerInsertionCleanupRun_memory memory head) (queries.1.trans succRead) (queries.2.trans predRead)

theorem sourceCallerEdgeRun_keyReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {method : NativeGraphSetMethod}
    {source target key : Int} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer key) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer key) = some (.reference predecessor))
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) :
    readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer key) = some (.reference predecessor) := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped run
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped run
  exact ⟨by simpa only [readSubscript,succFrame] using succRead,by simpa only [readSubscript,predFrame] using predRead⟩

theorem graphPayloadFrame_callerKeyReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {key : Int}
    {successor predecessor : Nat} (memory : SourceJointCallerMemory before layout)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer key) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer key) = some (.reference predecessor))
    (frame : GraphPayloadFrame before after) :
    readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer key) = some (.reference predecessor) := by
  have succFrame := (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨by simpa only [readSubscript,succFrame] using succRead,by simpa only [readSubscript,predFrame] using predRead⟩

end LNF.Reducible.DfsD3
