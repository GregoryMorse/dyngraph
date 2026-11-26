module

public import LNF.Reducible.SourceCallerInsertionPairedKeys

public section

/-! Actual constructor and complete insertion calls derive paired integer
    key observations. No unrestricted primitive history or after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionCallsHistory_pairedKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (paired : SourceCallerPairedKeys before layout)
    (calls : SourceRedSeqInsertionCallsHistory layout before after) :
    SourceJointCallerMemory after layout ∧ SourceCallerPairedKeys after layout := by
  induction calls with
  | done => exact ⟨memory,paired⟩
  | step head tail ih =>
    exact ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_pairedKeys memory different paired head)

theorem sourceRedSeqStateRun_insertionCalls_pairedKeys {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqInsertionCallsHistory layout initialized after) :
    SourceJointCallerMemory after layout ∧ SourceCallerPairedKeys after layout := by
  have initial := sourceRedSeqStateRun_memory live init
  have paired : SourceCallerPairedKeys initialized layout := by
    intro key
    by_cases same : key = 1 <;>
      simp [sourceGraphKeyContains,initial.successors.dictionaryTyped,initial.predecessors.dictionaryTyped,
        sourceCallerRootGraphEntries,same]
  exact sourceRedSeqInsertionCallsHistory_pairedKeys (sourceRedSeqStateMemory_current initial)
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2) paired calls

end LNF.Reducible.DfsD3
