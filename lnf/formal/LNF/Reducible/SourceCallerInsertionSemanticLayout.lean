module

public import LNF.Reducible.SourceCallerInsertionCurrentOuter
public import LNF.Reducible.SourceCallerOuterEnvironment

public section

/-! The actual caller's existential semantic witness is shared by its input
and computed result. Next operands are read from the preserved caller tuple.
Representation output does not assert the repaired tree is a valid Jungle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem outerReads {N : Type} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock) :
    SourceOuterReads layout root source target state.heap env tree clock :=
  ⟨memory.hierarchy.hierarchy.children.fieldRead,memory.hierarchy.hierarchy.children.cellRead,
    memory.hierarchy.hierarchy.children.arrays,memory.hierarchy.hierarchy.parentField,
    memory.hierarchy.hierarchy.parentReads,memory.hierarchy.parentTyped,memory.hierarchy.consistent,
    memory.hierarchy.unique,memory.hierarchy.rootNil,memory.hierarchy.levelTyped,
    memory.events.cellRead,memory.events.cells,memory.events.reverseTyped,memory.events.reverseRead,
    memory.rootRead,memory.nilOnlyRoot,memory.bindings⟩

theorem sourceCallerInsertionDfsRun_currentSemanticLayout
    {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    ∃ (V : Type) (_ : DecidableEq V) (J : Jungle V) (x y : V)
      (layout : SourceLoopLayout (Option V)) (successors : Option V → List (Option V))
      (env : Environment) (hierarchy : HybridTree (Option V)) (clock currentClock : HybridClock (Option V))
      (produced : SourceTreeEnvironment (Option V)),
      layout.children.tree = tree ∧ layout.children.dictionary = children ∧
      layout.intervals = intervals ∧ layout.reverse = reverse ∧ layout.graph = graph ∧
      layout.children.label (some x) = source ∧ layout.children.label (some y) = target ∧
      produced.storage = after ∧ hierarchy.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceInsertionLiteralRun layout none (some x) (some y) before env hierarchy produced ∧
      GraphInputReads before.heap (loopGraphLayout layout) none successors ∧
      SourceOuterReads layout none (some x) (some y) before.heap env hierarchy clock ∧
      SourceOuterReads layout none (some x) (some y) after.heap env produced.tree currentClock ∧
      GraphInputReads after.heap (loopGraphLayout layout) none successors := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := jointBackendStorage_outerMemory
      (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
    obtain ⟨currentClock,current⟩ := sourceInsertionLiteral_currentOuterMemory initial parents pre post actual
    exact ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,clock,currentClock,produced,
      treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
      rfl,parents,pre,post,actual,graphReads,reads,outerReads current,
      ⟨current.graph.dictionaryTyped,current.graph.cellRead,current.graph.sets,current.graph.realChildren⟩⟩

theorem sourceInsertionLiteral_nextCallerMemory {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {caller : SourceRedSeqStateLayout} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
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
    (nextSource nextTarget : V) :
    ∃ currentClock nextEnv,
      sourceDfsOuterCallEnvironment after.storage.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory layout none (some nextSource) (some nextTarget) successors after.storage nextEnv after.tree currentClock ∧
      SourceOuterMemory layout none (some nextSource) (some nextTarget) successors after.storage
        (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) after.tree currentClock ∧
      GraphInputReads after.storage.heap (loopGraphLayout layout) none successors ∧
      SourceJointCallerMemory after.storage caller := by
  have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using callerMemory.storage
  have initial := jointBackendStorage_outerMemory
    (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl graphReads) reads
  obtain ⟨currentClock,current⟩ := sourceInsertionLiteral_currentOuterMemory initial parents pre post run
  have callerRun : SourceCallerInsertionDfsRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse caller.successors
      (layout.children.label (some x)) (layout.children.label (some y)) before after.storage :=
    .execute treeAddress.symm childrenAddress.symm intervalAddress.symm reverseAddress.symm graphAddress.symm
      rfl rfl graphReads reads parents pre post run
  have finalCaller := sourceJointCallerMemory_insertionDfs callerMemory callerRun
  have operands : sourceCallerDfsOperands after.storage.heap caller.dfsTuple =
      some (layout.children.tree,layout.intervals,layout.reverse) := by
    simpa only [treeAddress,intervalAddress,reverseAddress] using sourceCallerDfsTupleMemory_operands finalCaller.dfsTuple
  have existsEnv : ∃ nextEnv, sourceDfsOuterCallEnvironment after.storage.heap caller.dfsTuple layout.graph
      (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv := by
    simp [sourceDfsOuterCallEnvironment,operands]
  obtain ⟨nextEnv,evaluated⟩ := existsEnv
  have bindings := sourceDfsOuterCallEnvironment_bindings operands evaluated
  have deletionBindings := sourceDfsOuterCallEnvironment_deletionBindings (predecessor := caller.predecessors) operands evaluated
  exact ⟨currentClock,nextEnv,evaluated,
    ⟨current.live,current.hierarchy,current.events,current.graph,current.rootRead,current.nilOnlyRoot,bindings⟩,
    ⟨current.live,current.hierarchy,current.events,current.graph,current.rootRead,current.nilOnlyRoot,deletionBindings⟩,
    ⟨current.graph.dictionaryTyped,current.graph.cellRead,current.graph.sets,current.graph.realChildren⟩,finalCaller⟩

end LNF.Reducible.DfsD3
