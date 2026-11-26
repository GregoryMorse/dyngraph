module

public import LNF.Reducible.SourceCallerRetainedRejection
import LNF.Reducible.SourceCallerInsertionGraphDomain
import LNF.Reducible.SourceCallerRollbackGraphMemory

public section

/-! Current semantic graph enumeration after complete rejected insertion.
Restored membership does not assert unchanged native set enumeration order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads {N : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout N} {root : N} {successors : N → List N}
    {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout)
    (present : ∀ node, node ∈ [source,target] → sourceGraphKeyContains before.heap layout.successors node = some true)
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (successorRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph root successors)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome)
    (rejected : outcome = .returned false) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout ∧
    ∃ current : N → List N,
      GraphInputReads after.heap graph root current ∧
      (∀ node, node ≠ root → ∀ child, child ∈ current node ↔ child ∈ successors node) ∧
      ∃ data,
        DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
        DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data := by
  obtain ⟨data,currentMemory,beforeReads,afterReads,treeSame,lnfFrame,succSame,predSame,members⟩ :=
    sourceRedSeqInsertionRun_retainedRejectedOriginalData memory present retained
      successorRead predecessorRead successorAbsent predecessorAbsent run rejected
  have currentDomain := sourceRedSeqInsertionRun_graphDomain memory different domain run
  have oldRegistry : GraphCellRegistry before graph.dictionary := by simpa only [address] using memory.storage.successors
  have currentRegistry : GraphCellRegistry after graph.dictionary := by simpa only [address] using currentMemory.storage.successors
  have oldMemory : GraphSourceMemory before graph root successors := by
    refine ⟨oldRegistry.owned,reads.dictionary,reads.cellRead,reads.sets,?_,reads.realChildren⟩
    intro node real
    obtain ⟨cell,values,reference,owned,typed⟩ := oldRegistry.cells _ _ (reads.cellRead node real)
    have same : graph.cell node = cell := Value.reference.inj reference
    simpa only [same] using owned
  have dictionarySame : after.heap graph.dictionary = before.heap graph.dictionary := by
    simpa only [address] using succSame
  have currentReads : ∀ node, node ≠ root → readSubscript after.heap (.reference layout.successors)
      (.integer (graph.label node)) = some (.reference (graph.cell node)) := by
    intro node real
    simpa only [readSubscript,address,succSame] using reads.cellRead node real
  have integerSets : ∀ node, node ≠ root → ∃ values : List Int,
      after.heap (graph.cell node) = some (.set (values.map Value.integer)) := by
    intro node real
    obtain ⟨values,unique,typed⟩ := currentDomain.rows layout.successors (Or.inl rfl)
      (graph.label node) (graph.cell node) (currentReads node real)
    exact ⟨values,typed⟩
  obtain ⟨current,semanticMemory,sameEdges⟩ :=
    graphSourceMemory_reordered oldMemory currentRegistry dictionarySame members integerSets
  exact ⟨currentMemory,currentDomain,current,
    ⟨semanticMemory.dictionaryTyped,semanticMemory.cellRead,semanticMemory.sets,semanticMemory.realChildren⟩,
    sameEdges,data,beforeReads,afterReads⟩

end LNF.Reducible.DfsD3
