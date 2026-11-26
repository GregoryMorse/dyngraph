module

public import LNF.Reducible.SourceWholeRebuildEventsDistinct

public section

/-! Exact paper events_distinct on the actual constructed caller certificate.
Laminarity and ancestry intervals remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem clockEventMemory_eventsDistinct {N : Type u}
    {after : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory after layout clock)
    (distinct : SourceIntervalEventsDistinct after.heap layout.intervals) :
    ∀ a b, clock.pre a ≠ clock.post b := by
  intro a b same
  have entry : SourceIntervalEntryAt after.heap layout.intervals (layout.label a) (clock.pre a : Int) :=
    ⟨layout.cell a,.integer (clock.post a),memory.cellRead a,memory.cells a⟩
  have post : SourceIntervalPostAt after.heap layout.intervals (layout.label b) (clock.pre a : Int) := by
    rw [same]
    exact ⟨layout.cell b,.integer (clock.pre b),memory.cellRead b,memory.cells b⟩
  exact distinct _ _ _ entry post

theorem sourceRedSeqRegistration_constructedEventsDistinct {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ childLayout : ChildLayout (Option V), ∃ parents : Nat, ∃ tree : HybridTree (Option V),
    ∃ clockLayout : ClockLayout (Option V), ∃ clock : HybridClock (Option V), ∃ parent : V → Option V,
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧ parents = treeLayout.parents ∧
      GraphHierarchy after childLayout parents none tree ∧
      (∀ node, tree.parent node = none ↔ node = none) ∧
      (∀ target source, tree.parent target = some source ↔ target ∈ tree.children source) ∧
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      ClockEventMemory after clockLayout clock ∧
      SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals reverse (clock.time : Int) ∧
      1 ≤ clock.time ∧ (∀ node, clock.pre node < clock.time ∧ clock.post node < clock.time) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, clock.pre node < clock.post node) ∧
      (∀ node, tree.parent (some node) = some (parent node)) ∧
      (∀ node, Reach (LNF.parentEdge parent) none (some node)) ∧
      (∀ node, clock.pre (parent node) < clock.pre (some node)) ∧
      (∀ a b, clock.pre a = clock.pre b → a = b) ∧
      (∀ a b, clock.post a = clock.post b → a = b) ∧
      (∀ a b, clock.pre a ≠ clock.post b) := by
  obtain ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique⟩ :=
    sourceRedSeqRegistration_constructedPostInjective live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have distinct := sourceWholeRebuild_eventsDistinct sourcedLive sourcedRegistry run
  have decoded := clockEventMemory_eventsDistinct memory (by simpa only [intervalSame] using distinct)
  exact ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,decoded⟩

end LNF.Reducible.DfsD3
