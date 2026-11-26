module

public import LNF.Reducible.SourceCallerInsertionGraphDomain

public section

/-! The actual singleton constructor and COMPLETE insertion-call history
    derive the whole paired integer/reciprocal/closed graph domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqStateRun_graphDomain {origin initialized : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized) :
    SourceCallerGraphDomain initialized layout := by
  have initial := sourceRedSeqStateRun_memory live init
  have emptyRows : ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors → ∀ key cell,
      readSubscript initialized.heap (.reference dictionary) (.integer key) = some (.reference cell) → initialized.heap cell = some (.set []) := by
    intro dictionary selected key cell read
    rcases selected with same | same
    · subst dictionary
      by_cases atRoot : key = 1
      · subst key
        have sameCell : cell = layout.successorCell := Value.reference.inj (Option.some.inj (read.symm.trans (sourceCallerRootGraphMemory_rootRead initial.successors)))
        simpa [sameCell] using initial.successors.cellTyped
      · simp [readSubscript,initial.successors.dictionaryTyped,sourceCallerRootGraphEntries,atRoot] at read
    · subst dictionary
      by_cases atRoot : key = 1
      · subst key
        have sameCell : cell = layout.predecessorCell := Value.reference.inj (Option.some.inj (read.symm.trans (sourceCallerRootGraphMemory_rootRead initial.predecessors)))
        simpa [sameCell] using initial.predecessors.cellTyped
      · simp [readSubscript,initial.predecessors.dictionaryTyped,sourceCallerRootGraphEntries,atRoot] at read
  refine ⟨(sourceRedSeqStateRun_insertionCalls_pairedKeys live init (.done initialized)).2,
    (sourceRedSeqStateRun_insertionCalls_graphRowsUnique live init (.done initialized)).2,?_,?_,?_⟩
  · intro dictionary selected key cell read
    exact ⟨[],by simp,by simpa using emptyRows dictionary selected key cell read⟩
  · intro dictionary selected key cell candidate read member
    simp [nativeSetMembers,nativeIntSetContains,emptyRows dictionary selected key cell read] at member
  · intro source target successor predecessor succRead predRead
    simp [nativeSetMembers,nativeIntSetContains,emptyRows _ (Or.inl rfl) _ _ succRead,emptyRows _ (Or.inr rfl) _ _ predRead]

theorem sourceRedSeqInsertionCallsHistory_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (calls : SourceRedSeqInsertionCallsHistory layout before after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  induction calls with
  | done => exact ⟨memory,domain⟩
  | step head tail ih =>
    exact ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_graphDomain memory different domain head)

theorem sourceRedSeqStateRun_insertionCalls_graphDomain {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqInsertionCallsHistory layout initialized after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  exact sourceRedSeqInsertionCallsHistory_graphDomain (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init))
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2) (sourceRedSeqStateRun_graphDomain live init) calls

end LNF.Reducible.DfsD3
