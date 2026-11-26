module

public import LNF.Reducible.SourceCallerInsertionGraphRows

public section

/-! Actual separately allocated constructor cells and COMPLETE insertion-call
    history derive graph-row uniqueness, not only supplied current typing. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionCallsHistory_graphRowsUnique {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (unique : SourceCallerGraphRowsUnique before layout)
    (calls : SourceRedSeqInsertionCallsHistory layout before after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphRowsUnique after layout := by
  induction calls with
  | done => exact ⟨memory,unique⟩
  | step head tail ih =>
    exact ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_graphRowsUnique memory different unique head)

theorem sourceRedSeqStateRun_insertionCalls_graphRowsUnique {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqInsertionCallsHistory layout initialized after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphRowsUnique after layout := by
  have initial := sourceRedSeqStateRun_memory live init
  have different := sourceRedSeqStateRun_graphNonalias live init
  have succKey : ∀ key cell,
      readSubscript initialized.heap (.reference layout.successors) (.integer key) = some (.reference cell) → key = 1 := by
    intro key cell read
    by_cases same : key = 1
    · exact same
    · simp [readSubscript,initial.successors.dictionaryTyped,sourceCallerRootGraphEntries,same] at read
  have predKey : ∀ key cell,
      readSubscript initialized.heap (.reference layout.predecessors) (.integer key) = some (.reference cell) → key = 1 := by
    intro key cell read
    by_cases same : key = 1
    · exact same
    · simp [readSubscript,initial.predecessors.dictionaryTyped,sourceCallerRootGraphEntries,same] at read
  have unique : SourceCallerGraphRowsUnique initialized layout := by
    constructor
    · intro first second cell firstRead secondRead
      exact (succKey first cell firstRead).trans (succKey second cell secondRead).symm
    · intro first second cell firstRead secondRead
      exact (predKey first cell firstRead).trans (predKey second cell secondRead).symm
    · intro first second cell firstRead secondRead
      have firstKey := succKey first cell firstRead
      have secondKey := predKey second cell secondRead
      have firstRoot : readSubscript initialized.heap (.reference layout.successors) (.integer 1) = some (.reference cell) := by
        simpa [firstKey] using firstRead
      have secondRoot : readSubscript initialized.heap (.reference layout.predecessors) (.integer 1) = some (.reference cell) := by
        simpa [secondKey] using secondRead
      have sameSucc : cell = layout.successorCell := Value.reference.inj (Option.some.inj
        (firstRoot.symm.trans (sourceCallerRootGraphMemory_rootRead initial.successors)))
      have samePred : cell = layout.predecessorCell := Value.reference.inj (Option.some.inj
        (secondRoot.symm.trans (sourceCallerRootGraphMemory_rootRead initial.predecessors)))
      exact different.1 (samePred.symm.trans sameSucc)
  exact sourceRedSeqInsertionCallsHistory_graphRowsUnique (sourceRedSeqStateMemory_current initial)
    (Ne.symm different.2.2.2) unique calls

end LNF.Reducible.DfsD3
