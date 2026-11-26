module

import LNF.Reducible.SourceCallerConstructorRowDomains
public import LNF.Reducible.SourceCallerDeletionCleanup

public section

/-! Source-derived fixed-vertex entry/cleanup facts. Existing endpoint keys
force actual registration to skip. Native incident edges (or retained root)
refute cleanup; existing-key presence alone does not refute isolation. Probe
key preservation and reachable-history incidence remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterLoop_existingKeys {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout)
    (present : ∀ node ∈ nodes, readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) : after = before := by
  induction run with
  | done => rfl
  | present guard tail ih =>
    exact ih memory (fun node member => present node (List.mem_cons_of_mem _ member))
  | fresh guard head tail ih =>
    have absent := sourceGraphKeyContains_false_read memory.storage.successors.typed guard
    exact False.elim (present _ (by simp) absent)

theorem sourceCallerEdgeRun_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {method : NativeGraphSetMethod} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have frame := sourceCallerEdgeRun_nonSetFrame run
  obtain ⟨address,entries,order,reference,childTyped,owned⟩ := memory.storage.core.children.dictionary
  have same := Value.reference.inj reference
  subst address
  have childFrame := frame _ _ childTyped trivial
  obtain ⟨clock⟩ := memory.storage.core.clock
  have intervalTyped : before.heap layout.intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap
  have intervalFrame := frame _ _ intervalTyped trivial
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succFrame := frame _ _ succTyped trivial
  have predFrame := frame _ _ predTyped trivial
  intro key
  simpa only [readSubscript,childFrame,intervalFrame,succFrame,predFrame] using coverage key

theorem sourceCaller_fixedVertex_insertionEntry_keyCoverage {before registered after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none)
    (targetPresent : readSubscript before.heap (.reference layout.successors) (.integer target) ≠ none)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with same | same
    · simpa only [same] using sourcePresent
    · simpa only [same] using targetPresent
  have unchanged := sourceCallerInsertionRegisterLoop_existingKeys memory present register
  subst registered
  exact sourceCallerEdgeRun_keyCoverage memory coverage insert

private theorem incident_refutes_empty {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (incident : ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript state.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers state.heap cell neighbor)
    (empty : ∃ successor predecessor,
      readSubscript state.heap (.reference layout.successors) (.integer node) = some (.reference successor) ∧
      readSubscript state.heap (.reference layout.predecessors) (.integer node) = some (.reference predecessor) ∧
      state.heap successor = some (.set []) ∧ state.heap predecessor = some (.set [])) : False := by
  obtain ⟨dictionary,cell,neighbor,selected,read,member⟩ := incident
  obtain ⟨successor,predecessor,succRead,predRead,succEmpty,predEmpty⟩ := empty
  rcases selected with same | same
  · subst dictionary
    have equal : successor = cell := by simpa only [succRead,Option.some.injEq,Value.reference.injEq] using read
    subst cell
    simp [nativeSetMembers,nativeIntSetContains,succEmpty] at member
  · subst dictionary
    have equal : predecessor = cell := by simpa only [predRead,Option.some.injEq,Value.reference.injEq] using read
    subst cell
    simp [nativeSetMembers,nativeIntSetContains,predEmpty] at member

theorem sourceCallerInsertionCleanupLoop_nonisolated {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout)
    (retained : ∀ node ∈ nodes, node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceCallerInsertionCleanupLoop layout nodes before after) : after = before := by
  induction run with
  | done => rfl
  | skip guard tail ih =>
    exact ih memory (fun node member => retained node (List.mem_cons_of_mem _ member))
  | @remove node rest before middle after guard head tail ih =>
    rcases retained node (by simp) with root | incident
    · subst root
      rw [sourceCallerInsertionCleanupGuard_root] at guard
      cases guard
    · exact False.elim (incident_refutes_empty incident (sourceCallerInsertionCleanupGuard_emptyRows memory guard))

theorem sourceCallerDeletionCleanupLoop_nonisolated {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int} {root : Int}
    (memory : SourceJointCallerMemory before layout)
    (retained : ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceCallerDeletionCleanupLoop layout root nodes before after) : after = before := by
  induction run with
  | done => rfl
  | skip guard tail ih =>
    exact ih memory (fun node member => retained node (List.mem_cons_of_mem _ member))
  | @remove node rest before middle after guard head tail ih =>
    rcases retained node (by simp) with same | incident
    · subst same
      rw [sourceCallerDeletionCleanupGuard_root] at guard
      cases guard
    · exact False.elim (incident_refutes_empty incident (sourceCallerDeletionCleanupGuard_emptyRows memory guard))

end LNF.Reducible.DfsD3
