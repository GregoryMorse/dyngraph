module

public import LNF.Reducible.SourceCallerGraphInputTransition
import LNF.Reducible.SourceCallerInsertionReturnOperands

public section

/-! Actual fixed-vertex caller graph edits derive probe-entry outer memory.
The semantic graph uses the current native enumeration; tree and clock data
retain their BEFORE semantics. All alignment and representation hypotheses
are ordinary BEFORE facts, with no desired AFTER representation premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceCallerEdgeRun_ownedTreeFrame {before after : OwnedHeap}
    {tree children intervals reverse succ pred : Nat} {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerEdgeRun method succ pred x y before after) : OwnedTreeFrame before after := by
  obtain ⟨successor, predecessor, middle, successorRead, predecessorRead, successorOwned, predecessorOwned, first, second⟩ :=
    sourceCallerEdgeRun_currentReceivers storage run
  intro address role owned treeRole
  have differentSuccessor : address ≠ successor := by
    intro same
    subst address
    have equal := Option.some.inj (owned.symm.trans successorOwned)
    subst role
    cases treeRole
  have differentPredecessor : address ≠ predecessor := by
    intro same
    subst address
    have equal := Option.some.inj (owned.symm.trans predecessorOwned)
    subst role
    cases treeRole
  exact ⟨(sourceNativeGraphSetRun_addressFrame differentPredecessor second).trans
      (sourceNativeGraphSetRun_addressFrame differentSuccessor first),
    congrFun (sourceCallerEdgeRun_owners run) address⟩

theorem sourceCallerEdgeRun_sameTreeClockOuter {N : Type u}
    {layout : SourceLoopLayout N} {root source target : N}
    {successors current : N → List N} {before after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceCallerEdgeRun method layout.graph pred x y before after)
    (graphReads : GraphInputReads after.heap (loopGraphLayout layout) root current) :
    SourceOuterMemory layout root source target current after env tree clock := by
  have currentStorage := sourceCallerEdgeRun_storage storage run
  have frame := sourceCallerEdgeRun_nonSetFrame run
  have treeFrame := sourceCallerEdgeRun_ownedTreeFrame storage run
  have hierarchy := graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame
  obtain ⟨intervalEntries, intervalOrder, intervalTyped⟩ := clockEvent_intervalTyped memory.events
  obtain ⟨reverseEntries, reverseOrder, reverseTyped⟩ := memory.events.reverseTyped
  have intervalFrame := frame _ _ intervalTyped trivial
  have reverseFrame := frame _ _ reverseTyped trivial
  have events : ClockEventMemory after (loopClockLayout layout) clock :=
    ⟨currentStorage.core.clock,
      fun node => by simpa only [readSubscript, intervalFrame] using memory.events.cellRead node,
      fun node => (frame _ _ (memory.events.cells node) trivial).trans (memory.events.cells node),
      ⟨reverseEntries, reverseOrder, reverseFrame.trans reverseTyped⟩,
      fun stamp => by simpa only [readSubscript, reverseFrame] using memory.events.reverseRead stamp⟩
  have graph := (maintainedStorage_currentJoint (callerGraphStorage_successors currentStorage) rfl graphReads).graph
  exact ⟨currentStorage.core.live, hierarchy, events, graph,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.nilOnlyRoot, memory.bindings⟩

theorem sourceCallerEdgeRun_outerMemory {V : Type u}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {source target : V} {successors : Option V → List (Option V)}
    {before after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {method : NativeGraphSetMethod}
    (callerMemory : SourceJointCallerMemory before caller)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock)
    (run : SourceCallerEdgeRun method caller.successors caller.predecessors
      (layout.children.label (some source)) (layout.children.label (some target)) before after) :
    ∃ current : Option V → List (Option V),
      SourceOuterMemory layout none (some source) (some target) current after env tree clock ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph caller.predecessors ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        if method = .add then (a = source ∧ b = target) ∨ some b ∈ successors (some a)
        else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a) := by
  have reads : GraphInputReads before.heap (loopGraphLayout layout) none successors :=
    ⟨memory.graph.dictionaryTyped, memory.graph.cellRead, memory.graph.sets, memory.graph.realChildren⟩
  obtain ⟨current, currentReads, members⟩ := sourceCallerEdgeRun_semanticGraphInputReads callerMemory domain graphAddress.symm reads run
  have storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress, childrenAddress, intervalAddress, reverseAddress, graphAddress] using callerMemory.storage
  have actual : SourceCallerEdgeRun method layout.graph caller.predecessors
      (layout.children.label (some source)) (layout.children.label (some target)) before after := by
    simpa only [graphAddress] using run
  exact ⟨current, sourceCallerEdgeRun_sameTreeClockOuter storage memory actual currentReads,
    sourceCallerEdgeRun_storage storage actual, members⟩

end LNF.Reducible.DfsD3
