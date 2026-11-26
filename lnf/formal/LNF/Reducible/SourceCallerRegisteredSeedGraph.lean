module

public import LNF.Reducible.SourceCallerSemanticGuardProduction

public section

/-! Empty seed rows are derived through actual registration, before seed edges.
    This does not identify the isolated registered vertices with a DFS Jungle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceCallerGraphRowsEmpty (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop :=
  ∀ dictionary, dictionary = layout.successors ∨ dictionary = layout.predecessors →
  ∀ key cell, readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell) →
    state.heap cell = some (.set [])

theorem sourceCallerInsertionRegisterRun_emptyGraph {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (empty : SourceCallerGraphRowsEmpty before layout)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    SourceCallerGraphRowsEmpty after layout := by
  obtain ⟨successor,predecessor,succRead,predRead,succEmpty,predEmpty,_,_⟩ :=
    sourceCallerInsertionRegisterRun_freshSets memory different run
  intro dictionary selected key cell read
  by_cases same : key = node
  · subst key
    rcases selected with selected | selected
    · subst dictionary
      have equal := Value.reference.inj (Option.some.inj (read.symm.trans succRead))
      simpa only [equal] using succEmpty
    · subst dictionary
      have equal := Value.reference.inj (Option.some.inj (read.symm.trans predRead))
      simpa only [equal] using predEmpty
  · have queries := sourceCallerInsertionRegisterRun_otherKeys memory different same run
    have oldRead : readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      rcases selected with selected | selected
      · subst dictionary; exact queries.1.symm.trans read
      · subst dictionary; exact queries.2.symm.trans read
    have owned := sourceCallerGraphReference_owned memory selected oldRead
    exact ((sourceCallerInsertionRegisterRun_oldSets memory run) cell graphSuccessorRole owned rfl).1.trans
      (empty dictionary selected key cell oldRead)

theorem sourceCallerInsertionRegisterLoop_emptyGraph {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (empty : SourceCallerGraphRowsEmpty before layout)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    SourceCallerGraphRowsEmpty after layout := by
  induction run with
  | done => exact empty
  | present guard tail ih => exact ih memory empty
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head)
      (sourceCallerInsertionRegisterRun_emptyGraph memory different empty head)

theorem sourceRedSeqStateRegistration_emptyGraph {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after) :
    SourceCallerGraphRowsEmpty after layout := by
  have initial := sourceRedSeqStateRun_memory live init
  have empty : SourceCallerGraphRowsEmpty initialized layout := by
    intro dictionary selected key cell read
    have row : ∀ address rootCell,
        SourceCallerRootGraphMemory initialized 1 address rootCell →
        readSubscript initialized.heap (.reference address) (.integer key) = some (.reference cell) →
        initialized.heap cell = some (.set []) := by
      intro address rootCell memory read
      by_cases same : key = 1
      · have equal : rootCell = cell := Value.reference.inj (by
          simpa [readSubscript,memory.dictionaryTyped,sourceCallerRootGraphEntries,same] using read)
        simpa only [equal] using memory.cellTyped
      · simp [readSubscript,memory.dictionaryTyped,sourceCallerRootGraphEntries,same] at read
    rcases selected with selected | selected
    · subst dictionary; exact row _ _ initial.successors read
    · subst dictionary; exact row _ _ initial.predecessors read
  exact sourceCallerInsertionRegisterLoop_emptyGraph (sourceRedSeqStateMemory_current initial)
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2) empty registration

end LNF.Reducible.DfsD3
