module

public import LNF.Reducible.SourceRedSeqInsertionRejectedNextMemory
import LNF.Reducible.SourceCallerSemanticGuardProduction
import LNF.Reducible.SourceCallerCompleteAttributeFrames

public section

/-! Derive actual rejection guards from semantic BEFORE graph absence and a
rooted configuration. No native guard, saved-payload or AFTER memory premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceRedSeqInsertionRun_rejectedExistingDomain {V : Type u} {C : Configuration V} {root : V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {successors : Option V → List (Option V)} {original after : OwnedHeap}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {capture : SourceLnfClosureCapture}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent C.jungle) (pre : clock.pre = C.jungle.pre) (post : clock.post = C.jungle.post)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : layout.children.label (some root) = 1)
    (absent : some y ∉ successors (some x))
    (run : SourceRedSeqInsertionRun caller capture (layout.children.label (some x))
      (layout.children.label (some y)) original after (.returned false)) (nextSource nextTarget : V) :
    after.heap caller.dfs.tree = original.heap caller.dfs.tree ∧
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent C.jungle ∧ clock.pre = C.jungle.pre ∧ clock.post = C.jungle.post ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller := by
  have graphReads : GraphInputReads original.heap (loopGraphLayout layout) none successors :=
    ⟨memory.graph.dictionaryTyped, memory.graph.cellRead, memory.graph.sets, memory.graph.realChildren⟩
  have address : (loopGraphLayout layout).dictionary = caller.successors := graphAddress.symm
  obtain ⟨predecessor, predecessorRead, successorAbsent, predecessorAbsent, retained⟩ :=
    sourceCallerInsertion_semanticNativeGuards callerMemory domain address graphReads edges onlyRoot rootLabel absent
  have successorRead : readSubscript original.heap (.reference caller.successors)
      (.integer (layout.children.label (some x))) = some (.reference (layout.graphCell (some x))) := by
    simpa only [graphAddress, loopGraphLayout] using memory.graph.cellRead (some x) (by simp)
  exact ⟨sourceRedSeqInsertionRun_attributeFrame callerMemory run,
    sourceRedSeqInsertionRun_rejectedNextMemory callerMemory domain treeAddress childrenAddress intervalAddress
      reverseAddress graphAddress memory parents pre post mode successorRead predecessorRead
      successorAbsent predecessorAbsent retained run nextSource nextTarget⟩

end LNF.Reducible.DfsD3
