module

public import LNF.Reducible.SourceRedSeqInsertionRollbackNextMemory
import LNF.Reducible.SourceCallerEdgeSnapshotBackRead
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Complete actual rejected insertion, including registration and cleanup,
for existing endpoints that retain an original incident edge or are native root1.
Read saved payload through the actual add; no desired AFTER premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceRedSeqInsertionRun_rejectedNextMemory {V : Type u} {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {successors : Option V → List (Option V)} {original after : OwnedHeap}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {capture : SourceLnfClosureCapture} {successor predecessor : Nat}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (successorRead : readSubscript original.heap (.reference caller.successors) (.integer (layout.children.label (some x))) = some (.reference successor))
    (predecessorRead : readSubscript original.heap (.reference caller.predecessors) (.integer (layout.children.label (some y))) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains original.heap (.reference successor) (layout.children.label (some y)) = some false)
    (predecessorAbsent : nativeIntSetContains original.heap (.reference predecessor) (layout.children.label (some x)) = some false)
    (retained : ∀ node ∈ [layout.children.label (some x), layout.children.label (some y)],
      node = 1 ∨ ∃ dictionary cell neighbor,
        (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
        readSubscript original.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers original.heap cell neighbor)
    (run : SourceRedSeqInsertionRun caller capture (layout.children.label (some x))
      (layout.children.label (some y)) original after (.returned false)) (nextSource nextTarget : V) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller := by
  obtain ⟨registered, inserted, withdrawn, data, register, insert, rollback, cleanup⟩ :=
    sourceRedSeqInsertionRun_rejectedTrace run rfl
  have present : ∀ node ∈ [layout.children.label (some x), layout.children.label (some y)],
      readSubscript original.heap (.reference caller.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with same | same
    · subst node
      rw [successorRead]
      exact Option.some_ne_none _
    · subst node
      have read := memory.graph.cellRead (some y) (by simp)
      rw [graphAddress]
      simpa only [loopGraphLayout] using (show
        readSubscript original.heap (.reference (loopGraphLayout layout).dictionary)
          (.integer ((loopGraphLayout layout).label (some y))) ≠ none from
        by rw [read]; exact Option.some_ne_none _)
  have unchanged := sourceCallerInsertionRegisterLoop_existingKeys callerMemory present register
  subst registered
  have actualReads : DfsSnapshotReads inserted.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data := by
    cases rollback with
    | rollback reads probe restore crosscheck withdraw => exact reads
  have reads := sourceCallerEdgeRun_beforeDfsReads actualReads insert
  obtain ⟨finalCaller, finalReads, treeFrame, lnfFrame, succFrame, predFrame⟩ :=
    sourceRedSeqInsertionRollbackRun_beforeEdgeData callerMemory reads insert rollback
  have members := sourceRedSeqInsertionRollbackRun_graphMembership callerMemory successorRead predecessorRead
    successorAbsent predecessorAbsent insert rollback
  have retainedAfter : ∀ node ∈ [layout.children.label (some x), layout.children.label (some y)],
      node = 1 ∨ ∃ dictionary cell neighbor,
        (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
        readSubscript withdrawn.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers withdrawn.heap cell neighbor := by
    intro node member
    rcases retained node member with root | ⟨dictionary, cell, neighbor, selected, read, incident⟩
    · exact Or.inl root
    · have owner := sourceCallerGraphReference_owned callerMemory selected read
      have dictionaryFrame : withdrawn.heap dictionary = original.heap dictionary := by
        rcases selected with rfl | rfl
        · exact succFrame
        · exact predFrame
      exact Or.inr ⟨dictionary, cell, neighbor, selected,
        by simpa only [readSubscript, dictionaryFrame] using read,
        by rw [members cell owner]; exact incident⟩
  have cleanupUnchanged := sourceCallerInsertionCleanupLoop_nonisolated finalCaller retainedAfter cleanup
  subst after
  exact sourceRedSeqInsertionRollbackRun_nextMemory callerMemory domain treeAddress childrenAddress
    intervalAddress reverseAddress graphAddress memory parents pre post reads mode successorRead predecessorRead
    successorAbsent predecessorAbsent insert rollback nextSource nextTarget

end LNF.Reducible.DfsD3
