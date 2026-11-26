module

public import LNF.Reducible.SourceCallerInsertionSemanticLayout
import LNF.Reducible.SourceDeletionNativeNonTreeFrame

public section

/-! Actual next non-tree deletion after literal insertion, with operands
read from the preserved caller tuple and no intervening Jungle oracle.
The non-tree hypothesis concerns the computed current parent, not the old one.
This is the DFS segment, not a complete accepted caller update. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceInsertionLiteral_nextNonTreeDeletionMemory {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {caller : SourceRedSeqStateLayout} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after produced : SourceTreeEnvironment (Option V)}
    {nextEnv : Environment} {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nextSource nextTarget : V)
    (evaluated : sourceDfsOuterCallEnvironment after.storage.heap caller.dfsTuple layout.graph
      (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv)
    (nonTree : after.tree.parent (some nextTarget) ≠ some (some nextSource))
    (deletion : SourceDeletionLiteralRun layout suffix after.storage
      (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) after.tree produced) :
    ∃ currentClock,
      SourceOuterMemory layout none (some nextSource) (some nextTarget) successors
        produced.storage produced.env after.tree currentClock ∧
      produced.tree = after.tree ∧ ExistingObjectFrame after.storage.heap produced.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference layout.children.tree) name =
        readAttribute after.storage.heap (.reference layout.children.tree) name) ∧
      (∀ address object, after.storage.heap address = some object → ∀ key,
        readSubscript produced.storage.heap (.reference address) key =
        readSubscript after.storage.heap (.reference address) key) := by
  obtain ⟨currentClock,actualEnv,actualEvaluation,insertionMemory,deletionMemory,graph,finalCaller⟩ :=
    sourceInsertionLiteral_nextCallerMemory callerMemory treeAddress childrenAddress intervalAddress
      reverseAddress graphAddress graphReads reads parents pre post run nextSource nextTarget
  have same : actualEnv = nextEnv := Option.some.inj (actualEvaluation.symm.trans evaluated)
  subst actualEnv
  have current := sourceDeletionLiteral_nativeNonTree_outerMemory deletionMemory nonTree deletion
  have fields := sourceDeletionLiteral_nativeNonTree_allFields deletionMemory nonTree deletion
  exact ⟨currentClock,current.1,current.2.1,fields.1,fields.2.1,fields.2.2⟩

end LNF.Reducible.DfsD3
