module

import LNF.Reducible.SourceRedSeqInsertionComputedLayout
public import LNF.Reducible.SourceCallerInsertionGraphDomain
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceDeletionNativeNonTreeFrame
public import LNF.Reducible.SourceCallerOuterEnvironment

public section

/-! The next deletion reads the actual caller tuple after paired graph removal.
A complete accepted insertion supplies one computed semantic layout for both
that graph edit and the following literal non-tree guard. Legal-history Jungle
validity and the remainder of the deletion caller are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem nextMemory {N : Type} {layout : SourceLoopLayout N}
    {caller : SourceRedSeqStateLayout} {root source target : N} {successors : N → List N}
    {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (callerMemory : SourceJointCallerMemory state caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (nextSource nextTarget : N) :
    ∃ nextEnv,
      sourceDfsOuterCallEnvironment state.heap caller.dfsTuple layout.graph
        (layout.children.label nextSource) (layout.children.label nextTarget) = some nextEnv ∧
      SourceOuterMemory layout root nextSource nextTarget successors state nextEnv tree clock ∧
      SourceOuterMemory layout root nextSource nextTarget successors state
        (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock := by
  have operands : sourceCallerDfsOperands state.heap caller.dfsTuple =
      some (layout.children.tree,layout.intervals,layout.reverse) := by
    simpa only [treeAddress,intervalAddress,reverseAddress] using sourceCallerDfsTupleMemory_operands callerMemory.dfsTuple
  have existsEnv : ∃ nextEnv, sourceDfsOuterCallEnvironment state.heap caller.dfsTuple layout.graph
      (layout.children.label nextSource) (layout.children.label nextTarget) = some nextEnv := by
    simp [sourceDfsOuterCallEnvironment,operands]
  obtain ⟨nextEnv,evaluated⟩ := existsEnv
  exact ⟨nextEnv,evaluated,
    ⟨memory.live,memory.hierarchy,memory.events,memory.graph,memory.rootRead,memory.nilOnlyRoot,
      sourceDfsOuterCallEnvironment_bindings operands evaluated⟩,
    ⟨memory.live,memory.hierarchy,memory.events,memory.graph,memory.rootRead,memory.nilOnlyRoot,
      sourceDfsOuterCallEnvironment_deletionBindings operands evaluated⟩⟩

theorem sourceDeletionWhole_currentNonTree_outerMemory {N : Type}
    {layout : SourceLoopLayout N} {root source target : N} {successors : N → List N}
    {before after : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {pred : Nat}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse layout.graph pred (layout.children.label source) (layout.children.label target) before after) :
    SourceOuterMemory layout root source target successors after env tree clock ∧
      ExistingObjectFrame before.heap after.heap ∧
      (∀ name ∈ treeFields, readAttribute after.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  cases run with
  | returned allocateVisited parentField parentRead different =>
    have frame := allocateOwned_existingObjects allocateVisited
    obtain ⟨object,typed⟩ := memory.live _ _ memory.hierarchy.hierarchy.children.treeOwned
    exact ⟨sourceOuter_allocate memory allocateVisited,frame,
      fun name member => existingObjects_attribute frame typed name,
      fun address object typed key => existingObjects_subscript frame typed key⟩
  | active allocateVisited actualField actualRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have current := sourceOuter_allocate memory allocateVisited
    have same := Option.some.inj (actualField.symm.trans current.hierarchy.hierarchy.parentField)
    rw [same] at actualRead
    have equal := Option.some.inj ((current.hierarchy.hierarchy.parentReads target).symm.trans actualRead)
    have semantic : tree.parent target = some source :=
      sourceNodeValue_injective layout.children.label layout.children.label_injective
      (by simpa only [sourceNodeValue] using equal)
    exact False.elim (nonTree semantic)

theorem sourceCallerEdgeRun_nextNonTreeDeletionMemory {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {source target : V} {successors : Option V → List (Option V)}
    {before deleted : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    (callerMemory : SourceJointCallerMemory before caller)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock)
    (nextSource nextTarget : V)
    (remove : SourceCallerEdgeRun .remove caller.successors caller.predecessors
      (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) before deleted) :
    ∃ current beforeEnv deletedEnv,
      sourceDfsOuterCallEnvironment before.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some beforeEnv ∧
      sourceDfsOuterCallEnvironment deleted.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some deletedEnv ∧
      SourceOuterMemory layout none (some nextSource) (some nextTarget) successors before beforeEnv tree clock ∧
      SourceOuterMemory layout none (some nextSource) (some nextTarget) current deleted deletedEnv tree clock ∧
      SourceOuterMemory layout none (some nextSource) (some nextTarget) current deleted
        (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔
        (a ≠ nextSource ∨ b ≠ nextTarget) ∧ some b ∈ successors (some a)) ∧
      (∀ (suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop)
        (produced : SourceTreeEnvironment (Option V)),
        tree.parent (some nextTarget) ≠ some (some nextSource) →
        SourceDeletionLiteralRun layout suffix deleted
          (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree produced →
        SourceOuterMemory layout none (some nextSource) (some nextTarget) current
          produced.storage produced.env tree clock ∧
        produced.tree = tree ∧ ExistingObjectFrame deleted.heap produced.storage.heap ∧
        (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference layout.children.tree) name =
          readAttribute deleted.heap (.reference layout.children.tree) name) ∧
        (∀ address object, deleted.heap address = some object → ∀ key,
          readSubscript produced.storage.heap (.reference address) key =
          readSubscript deleted.heap (.reference address) key)) ∧
      (∀ final : OwnedHeap,
        tree.parent (some nextTarget) ≠ some (some nextSource) →
        SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse
          layout.graph caller.predecessors (layout.children.label (some nextSource))
          (layout.children.label (some nextTarget)) deleted final →
        SourceOuterMemory layout none (some nextSource) (some nextTarget) current final
          (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree clock ∧
        ExistingObjectFrame deleted.heap final.heap ∧
        (∀ name ∈ treeFields, readAttribute final.heap (.reference layout.children.tree) name =
          readAttribute deleted.heap (.reference layout.children.tree) name) ∧
        (∀ address object, deleted.heap address = some object → ∀ key,
          readSubscript final.heap (.reference address) key =
          readSubscript deleted.heap (.reference address) key)) := by
  obtain ⟨beforeEnv,beforeEvaluation,nextInsertion,nextDeletion⟩ := nextMemory callerMemory
    treeAddress intervalAddress reverseAddress memory (some nextSource) (some nextTarget)
  obtain ⟨current,currentMemory,currentStorage,members⟩ := sourceCallerEdgeRun_outerMemory
    callerMemory domain treeAddress.symm childrenAddress.symm intervalAddress.symm reverseAddress.symm
      graphAddress.symm nextInsertion remove
  have deletedCaller := sourceJointCallerMemory_edge callerMemory remove
  obtain ⟨deletedEnv,deletedEvaluation,deletedInsertion,deletedDeletion⟩ := nextMemory deletedCaller
    treeAddress intervalAddress reverseAddress currentMemory (some nextSource) (some nextTarget)
  refine ⟨current,beforeEnv,deletedEnv,beforeEvaluation,deletedEvaluation,nextInsertion,
    deletedInsertion,deletedDeletion,?_,?_,?_⟩
  · intro a b
    simpa only [reduceCtorEq,ite_false] using members a b
  · intro suffix produced nonTree deletion
    have result := sourceDeletionLiteral_nativeNonTree_outerMemory deletedDeletion nonTree deletion
    have fields := sourceDeletionLiteral_nativeNonTree_allFields deletedDeletion nonTree deletion
    exact ⟨result.1,result.2.1,fields.1,fields.2.1,fields.2.2⟩
  · intro final nonTree deletion
    exact sourceDeletionWhole_currentNonTree_outerMemory deletedDeletion nonTree deletion

theorem sourceRedSeqInsertionRun_acceptedNextCallerMemory
    {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {before after : OwnedHeap}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (run : SourceRedSeqInsertionRun caller capture source target before after (.returned true)) :
    ∃ (V : Type) (_ : DecidableEq V) (layout : SourceLoopLayout (Option V)) (x y : V)
      (successors : Option V → List (Option V)) (env : Environment)
      (tree : HybridTree (Option V)) (clock : HybridClock (Option V)),
      layout.children.tree = caller.dfs.tree ∧ layout.children.dictionary = caller.dfs.successors ∧
      layout.intervals = caller.intervals ∧ layout.reverse = caller.reverse ∧ layout.graph = caller.successors ∧
      layout.children.label (some x) = source ∧ layout.children.label (some y) = target ∧
      SourceOuterMemory layout none (some x) (some y) successors after env tree clock ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
      (∀ (nextSource nextTarget : V) (deleted : OwnedHeap),
        SourceCallerEdgeRun .remove caller.successors caller.predecessors
          (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) after deleted →
        ∃ current beforeEnv deletedEnv,
          sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
            (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some beforeEnv ∧
          sourceDfsOuterCallEnvironment deleted.heap caller.dfsTuple layout.graph
            (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some deletedEnv ∧
          SourceOuterMemory layout none (some nextSource) (some nextTarget) successors after beforeEnv tree clock ∧
          SourceOuterMemory layout none (some nextSource) (some nextTarget) current deleted deletedEnv tree clock ∧
          SourceOuterMemory layout none (some nextSource) (some nextTarget) current deleted
            (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree clock ∧
          (∀ a b : V, some b ∈ current (some a) ↔
            (a ≠ nextSource ∨ b ≠ nextTarget) ∧ some b ∈ successors (some a)) ∧
          (∀ (suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop)
            (produced : SourceTreeEnvironment (Option V)),
            tree.parent (some nextTarget) ≠ some (some nextSource) →
            SourceDeletionLiteralRun layout suffix deleted
              (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree produced →
            SourceOuterMemory layout none (some nextSource) (some nextTarget) current
              produced.storage produced.env tree clock ∧
            produced.tree = tree ∧ ExistingObjectFrame deleted.heap produced.storage.heap ∧
            (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference layout.children.tree) name =
              readAttribute deleted.heap (.reference layout.children.tree) name) ∧
            (∀ address object, deleted.heap address = some object → ∀ key,
              readSubscript produced.storage.heap (.reference address) key =
              readSubscript deleted.heap (.reference address) key)) ∧
          (∀ final : OwnedHeap,
            tree.parent (some nextTarget) ≠ some (some nextSource) →
            SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse
              layout.graph caller.predecessors (layout.children.label (some nextSource))
              (layout.children.label (some nextTarget)) deleted final →
            SourceOuterMemory layout none (some nextSource) (some nextTarget) current final
              (bindEnvironment deletedEnv "pred" (.reference caller.predecessors)) tree clock ∧
            ExistingObjectFrame deleted.heap final.heap ∧
            (∀ name ∈ treeFields, readAttribute final.heap (.reference layout.children.tree) name =
              readAttribute deleted.heap (.reference layout.children.tree) name) ∧
            (∀ address object, deleted.heap address = some object → ∀ key,
              readSubscript final.heap (.reference address) key =
              readSubscript deleted.heap (.reference address) key))) := by
  obtain ⟨registered,inserted,captured,snapshot,tuple,register,insert,save,computed,finalCaller⟩ :=
    sourceRedSeqInsertionRun_acceptedCurrentSemanticLayout memory run
  obtain ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,oldClock,clock,produced,
    treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
    parents,pre,post,literal,graphReads,reads,currentMemory⟩ := computed
  have finalDomain := sourceRedSeqInsertionRun_graphDomain memory different domain run
  refine ⟨V,instanceV,layout,x,y,successors,env,produced.tree,clock,
    treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
    currentMemory,finalCaller,finalDomain,?_⟩
  intro nextSource nextTarget deleted remove
  exact sourceCallerEdgeRun_nextNonTreeDeletionMemory finalCaller finalDomain treeAddress childrenAddress
    intervalAddress reverseAddress graphAddress currentMemory nextSource nextTarget remove

end LNF.Reducible.DfsD3
