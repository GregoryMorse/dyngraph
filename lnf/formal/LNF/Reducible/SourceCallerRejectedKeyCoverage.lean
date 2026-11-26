module

import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerInsertionKeyCoverage
public import LNF.Reducible.SourceCallerNativeParentIncidence
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceCallerRollbackRowDomains

public section

/-! Fixed-vertex rejected insertion. Actual add/rollback restores graph
membership of an absent edge; BEFORE root/incident witnesses therefore survive
and refute actual cleanup. Restored DFS rows need not retain their addresses. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRollbackRun_retainedIncidence {before inserted after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {data : DfsSnapshotPayload} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target before inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted after) :
    ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers after.heap cell neighbor := by
  have members := sourceRedSeqInsertionRollbackRun_graphMembership memory sourceRead targetRead
    sourceAbsent targetAbsent insert rollback
  have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries
    (sourceJointCallerMemory_edge memory insert) rollback
  obtain ⟨se,so,st⟩ := memory.storage.successors.typed
  obtain ⟨pe,po,pt⟩ := memory.storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame st insert
  have predFrame := sourceCallerEdgeRun_dictionaryFrame pt insert
  intro node inEndpoints
  rcases retained node inEndpoints with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
  · exact Or.inl root
  · have owner := sourceCallerGraphReference_owned memory selected read
    have dictionaryFrame : after.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact dictionaries.1.trans succFrame
      · exact dictionaries.2.trans predFrame
    exact Or.inr ⟨dictionary,cell,neighbor,selected,
      by simpa only [readSubscript,dictionaryFrame] using read,
      by simpa only [members cell owner] using incident⟩

theorem sourceRedSeqInsertionRun_fixedVertex_rejectedKeyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome)
    (rejected : outcome = .returned false) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  obtain ⟨registered,inserted,withdrawn,data,register,insert,rollback,cleanup⟩ :=
    sourceRedSeqInsertionRun_rejectedTrace run rejected
  have sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none := by
    simp [sourceRead]
  have targetPredPresent : readSubscript before.heap (.reference layout.predecessors) (.integer target) ≠ none := by
    simp [targetRead]
  have targetPresent := (coverage target).2.2.mpr targetPredPresent
  have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact sourcePresent
    · exact targetPresent
  have registration := sourceCallerInsertionRegisterLoop_existingKeys memory present register
  subst registered
  have insertedMemory := sourceJointCallerMemory_edge memory insert
  have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
  have remaining := sourceRedSeqInsertionRollbackRun_retainedIncidence memory sourceRead targetRead
    sourceAbsent targetAbsent retained insert rollback
  have cleanupSame := sourceCallerInsertionCleanupLoop_nonisolated withdrawnMemory remaining cleanup
  subst after
  have insertedCoverage := sourceCallerEdgeRun_keyCoverage memory coverage insert
  have rows := sourceRedSeqInsertionRollbackRun_rowDomains insertedMemory rollback
  have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
  intro key
  have current := insertedCoverage key
  rw [← (rows key).1,← (rows key).2] at current
  simpa only [readSubscript,dictionaries.1,dictionaries.2] using current

universe u

theorem sourceCallerNativeParent_rootOrIncident {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root : V}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1) :
    ∀ node : V, graph.label (some node) = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript state.heap (.reference dictionary) (.integer (graph.label (some node))) = some (.reference cell) ∧
      nativeSetMembers state.heap cell neighbor := by
  intro node
  cases parentEdge : C.jungle.parent node with
  | none => exact Or.inl (by rw [onlyRoot node parentEdge,rootLabel])
  | some ancestor =>
    obtain ⟨cell,read,member⟩ := sourceCallerNativeParent_incoming memory domain address reads edges parentEdge
    exact Or.inr ⟨layout.predecessors,cell,graph.label (some ancestor),Or.inr rfl,read,member⟩

theorem sourceRedSeqInsertionRun_fixedVertex_normalKeyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome)
    (normal : (∃ accepted, outcome = .returned accepted) ∨ outcome = .irreducibleError) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none := by
    simp [sourceRead]
  have targetPredPresent : readSubscript before.heap (.reference layout.predecessors) (.integer target) ≠ none := by
    simp [targetRead]
  have targetPresent := (coverage target).2.2.mpr targetPredPresent
  rcases normal with ⟨accepted,rfl⟩ | rfl
  · cases accepted with
    | false =>
      exact sourceRedSeqInsertionRun_fixedVertex_rejectedKeyCoverage memory sourceRead targetRead
        sourceAbsent targetAbsent coverage retained run rfl
    | true =>
      exact sourceRedSeqInsertionRun_fixedVertex_acceptedKeyCoverage memory sourcePresent targetPresent
        coverage run (Or.inl rfl)
  · exact sourceRedSeqInsertionRun_fixedVertex_acceptedKeyCoverage memory sourcePresent targetPresent
      coverage run (Or.inr rfl)

theorem sourceRedSeqInsertionRun_semantic_normalKeyCoverage {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {outcome : SourceRedSeqInsertionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (sourceAbsent : nativeIntSetContains before.heap (.reference (graph.cell (some source)))
      (graph.label (some target)) = some false)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceRedSeqInsertionRun layout capture (graph.label (some source)) (graph.label (some target)) before after outcome)
    (normal : (∃ accepted, outcome = .returned accepted) ∨ outcome = .irreducibleError) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have sourceRead : readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some source))) =
      some (.reference (graph.cell (some source))) := by
    simpa only [address] using reads.cellRead (some source) (by simp)
  have targetSucc : readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some target))) =
      some (.reference (graph.cell (some target))) := by
    simpa only [address] using reads.cellRead (some target) (by simp)
  have present := (domain.paired (graph.label (some target))).symm.trans
    (sourceGraphKeyContains_reference memory.storage.successors.typed targetSucc)
  obtain ⟨predecessor,targetRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
  have targetNot : ¬ nativeSetMembers before.heap predecessor (graph.label (some source)) := by
    intro member
    have contradiction := (domain.reciprocal sourceRead targetRead).mpr member
    simp [nativeSetMembers,sourceAbsent] at contradiction
  obtain ⟨cell,values,value,owned,typed⟩ := memory.storage.predecessors.cells _ _ targetRead
  have same := Value.reference.inj value
  subst cell
  have targetAbsent : nativeIntSetContains before.heap (.reference predecessor) (graph.label (some source)) = some false := by
    by_cases member : Value.integer (graph.label (some source)) ∈ values
    · exact False.elim (targetNot (by simp [nativeSetMembers,nativeIntSetContains,typed,member]))
    · simp [nativeIntSetContains,typed,member]
  have incident := sourceCallerNativeParent_rootOrIncident memory domain address reads edges onlyRoot rootLabel
  have retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact incident source
    · exact incident target
  exact sourceRedSeqInsertionRun_fixedVertex_normalKeyCoverage memory sourceRead targetRead
    sourceAbsent targetAbsent coverage retained run normal

end LNF.Reducible.DfsD3
