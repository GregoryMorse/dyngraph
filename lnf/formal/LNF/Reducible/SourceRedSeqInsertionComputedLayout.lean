module

import LNF.Reducible.SourceCallerInsertionSemanticLayout
public import LNF.Reducible.SourceRedSeqInsertionCaller
import LNF.Reducible.SourceCallerNodeTreeEffects
import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceDfsRestoredOuterMemory

public section

/-! Actual accepted insertion: capture, DFS, false-mode probe and true-mode
LNF apply share the computed DFS representation. This is a representation
result, not validity of the repaired Jungle or correctness of the verdict. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem outerMemory_afterOutside {N : Type} {layout : SourceLoopLayout N}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {pred : Nat}
    (storage : CallerGraphStorage after layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (frame : SourceLnfOutsideFrame before after) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have treeFrame := sourceLnfOutsideFrame_ownedTree frame
  have clockFrame := sourceLnfOutsideFrame_clockPayload frame
  have intervals := clockFrame _ _ (clockEvent_intervalOwner memory.events) trivial
  have reverse := clockFrame _ _ (clockEvent_reverseOwner memory.events) trivial
  obtain ⟨entries,order,typed⟩ := memory.events.reverseTyped
  have events : ClockEventMemory after (loopClockLayout layout) clock := by
    refine ⟨storage.core.clock, ?_, ?_, ⟨entries,order,reverse.1.trans typed⟩, ?_⟩
    · intro node
      simpa only [readSubscript,intervals.1] using memory.events.cellRead node
    · intro node
      exact (clockFrame _ _ (clockEvent_cellsOwner memory.events node) trivial).1.trans (memory.events.cells node)
    · intro stamp
      simpa only [readSubscript,reverse.1] using memory.events.reverseRead stamp
  exact ⟨storage.core.live,graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    events,graphSource_afterPayloadFrame memory.graph (sourceLnfOutsideFrame_graphPayload frame),
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.nilOnlyRoot,memory.bindings⟩

theorem sourceLnfInsertionCallbackRun_currentOuterMemory {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceLnfInsertionCallbackRun (sourceJointCallerCapture caller capture)
      caller.lnf x y mode before after outcome) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have result := sourceLnfInsertionCallbackRun_result callerMemory.storage callerMemory.lnf run
  have finalCaller := sourceJointCallerMemory_insertion callerMemory run
  have shaped : CallerGraphStorage after layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using finalCaller.storage
  exact outerMemory_afterOutside shaped memory result.2.2

/-- A single actual DFS witness fixes both endpoint labels and all five
addresses. The final representation contains its computed tree and clock. -/
@[expose] def SourceCallerInsertionComputedLayout (caller : SourceRedSeqStateLayout)
    (source target : Int) (captured after : OwnedHeap) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (J : Jungle V) (x y : V)
    (layout : SourceLoopLayout (Option V)) (successors : Option V → List (Option V))
    (env : Environment) (hierarchy : HybridTree (Option V))
    (clock currentClock : HybridClock (Option V)) (produced : SourceTreeEnvironment (Option V)),
    layout.children.tree = caller.dfs.tree ∧ layout.children.dictionary = caller.dfs.successors ∧
    layout.intervals = caller.intervals ∧ layout.reverse = caller.reverse ∧ layout.graph = caller.successors ∧
    layout.children.label (some x) = source ∧ layout.children.label (some y) = target ∧
    hierarchy.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
    SourceInsertionLiteralRun layout none (some x) (some y) captured env hierarchy produced ∧
    GraphInputReads captured.heap (loopGraphLayout layout) none successors ∧
    SourceOuterReads layout none (some x) (some y) captured.heap env hierarchy clock ∧
    SourceOuterMemory layout none (some x) (some y) successors after env produced.tree currentClock

private theorem computedLayout_afterCallback {caller : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : Int} {captured before after : OwnedHeap}
    {mode : Bool} {outcome : SourceLnfInsertionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (current : SourceCallerInsertionComputedLayout caller source target captured before)
    (run : SourceLnfInsertionCallbackRun (sourceJointCallerCapture caller capture)
      caller.lnf source target mode before after outcome) :
    SourceCallerInsertionComputedLayout caller source target captured after := by
  obtain ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,clock,currentClock,produced,
    treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
    parents,pre,post,literal,graphReads,reads,memory⟩ := current
  exact ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,clock,currentClock,produced,
    treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
    parents,pre,post,literal,graphReads,reads,
    sourceLnfInsertionCallbackRun_currentOuterMemory callerMemory treeAddress childAddress
      intervalAddress reverseAddress graphAddress memory run⟩

theorem sourceRedSeqInsertionProbeRun_acceptedCurrentSemanticLayout
    {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {snapshot : DfsRestoreInputs} {before after : OwnedHeap}
    (memory : SourceJointCallerMemory before caller)
    (run : SourceRedSeqInsertionProbeRun caller capture source target snapshot before after true) :
    ∃ captured tuple,
      SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse before snapshot tuple captured ∧
      SourceCallerInsertionComputedLayout caller source target captured after ∧
      SourceJointCallerMemory after caller := by
  cases run with
  | probe save dfsOperands dfs lnfOperands callback =>
    have capturedMemory := sourceJointCallerMemory_snapshot memory save
    have dfsMemory := sourceJointCallerMemory_insertionDfs capturedMemory dfs
    obtain ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,clock,currentClock,produced,
      treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
      producedStorage,parents,pre,post,literal,graphReads,reads,currentReads,currentGraph⟩ :=
      sourceCallerInsertionDfsRun_currentSemanticLayout capturedMemory.storage dfs
    rw [← producedStorage] at dfsMemory currentGraph currentReads callback
    have shaped : CallerGraphStorage produced.storage layout.children.tree layout.children.dictionary
        layout.intervals layout.reverse layout.graph caller.predecessors := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using dfsMemory.storage
    have current := jointBackendStorage_outerMemory
      (maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl currentGraph) currentReads
    have computed : SourceCallerInsertionComputedLayout caller source target _ _ :=
      ⟨V,instanceV,J,x,y,layout,successors,env,hierarchy,clock,currentClock,produced,
        treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress,sourceLabel,targetLabel,
        parents,pre,post,literal,graphReads,reads,current⟩
    exact ⟨_,_,save,computedLayout_afterCallback dfsMemory computed callback,
      sourceJointCallerMemory_insertion dfsMemory callback⟩

theorem sourceRedSeqInsertionRun_acceptedCurrentSemanticLayout
    {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {before after : OwnedHeap}
    (memory : SourceJointCallerMemory before caller)
    (run : SourceRedSeqInsertionRun caller capture source target before after (.returned true)) :
    ∃ registered inserted captured snapshot tuple,
      SourceCallerInsertionRegisterLoop caller [source,target] before registered ∧
      SourceCallerEdgeRun .add caller.successors caller.predecessors source target registered inserted ∧
      SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse inserted snapshot tuple captured ∧
      SourceCallerInsertionComputedLayout caller source target captured after ∧
      SourceJointCallerMemory after caller := by
  cases run with
  | accepted register insert reads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    obtain ⟨captured,tuple,save,computed,probed⟩ :=
      sourceRedSeqInsertionProbeRun_acceptedCurrentSemanticLayout inserted probe
    exact ⟨_,_,captured,_,tuple,register,insert,save,
      computedLayout_afterCallback probed computed apply,sourceJointCallerMemory_insertion probed apply⟩

end LNF.Reducible.DfsD3
