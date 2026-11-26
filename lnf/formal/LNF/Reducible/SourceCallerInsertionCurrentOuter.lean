module

public import LNF.Reducible.SourceCallerInsertionSemanticRows
import LNF.Reducible.SourceDfsLiteralNilOnlyRoot

public section

/-! Current full hierarchy and clock payloads after literal insertion. The
original caller environment supplies operands for the next evaluation; it is
not identified with the callee's local environment. No AFTER reads are inputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceInsertionLiteral_currentOuterMemory {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    ∃ currentClock, SourceOuterMemory layout none (some x) (some y) successors after.storage env after.tree currentClock := by
  cases run with
  | returned visit guard =>
    have current := (sourceVisitedStart_projection memory visit).1
    exact ⟨clock, ⟨current.live, current.hierarchy, current.events, current.graph,
      current.rootRead, current.nilOnlyRoot, memory.bindings⟩⟩
  | active startup call =>
    obtain ⟨startNode,callee,different,parent,initialFalse,forward,notOld⟩ :=
      sourceOuterStart_jungle_projection memory parents pre post startup
    have initial : ∀ node, changedParent tree.parent (some y) (some x) node = none → node = (none : Option V) := by
      intro node nil
      by_cases same : node = some y
      · simp [changedParent,same] at nil
      · exact memory.nilOnlyRoot node (by simpa [changedParent,same] using nil)
    have nilOnlyRoot := sourceLiteralHybridCall_nilOnlyRoot callee different parent initialFalse
      (by simpa only [sourceOuterStart_parent_effect startup] using initial) call
    obtain ⟨state,slots,same,current,empty,frame⟩ :=
      sourceLiteralHybridCall_projection callee different parent initialFalse call
    refine ⟨state.control.clock, ?_⟩
    rw [← same]
    exact ⟨current.live,current.hierarchy,current.clock.events,current.graph,
      current.rootRead,nilOnlyRoot,memory.bindings⟩

theorem sourceInsertionLiteral_currentOuterReads {V : Type} [DecidableEq V]
    {J : Jungle V} {x y : V} {layout : SourceLoopLayout (Option V)}
    {successors : Option V → List (Option V)} {pred : Nat}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)}
    {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    ∃ currentClock, SourceOuterReads layout none (some x) (some y) after.storage.heap env after.tree currentClock := by
  have joint := maintainedStorage_currentJoint (callerGraphStorage_successors storage) rfl graphReads
  obtain ⟨currentClock,current⟩ := sourceInsertionLiteral_currentOuterMemory
    (jointBackendStorage_outerMemory joint reads) parents pre post run
  exact ⟨currentClock, ⟨current.hierarchy.hierarchy.children.fieldRead,
    current.hierarchy.hierarchy.children.cellRead,current.hierarchy.hierarchy.children.arrays,
    current.hierarchy.hierarchy.parentField,current.hierarchy.hierarchy.parentReads,
    current.hierarchy.parentTyped,current.hierarchy.consistent,current.hierarchy.unique,
    current.hierarchy.rootNil,current.hierarchy.levelTyped,current.events.cellRead,
    current.events.cells,current.events.reverseTyped,current.events.reverseRead,
    current.rootRead,current.nilOnlyRoot,current.bindings⟩⟩

end LNF.Reducible.DfsD3
