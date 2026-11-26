module

public import LNF.Reducible.SourceWholeRebuildPostInjective

public section

/-! Paper post_injective on the actual caller certificate retaining entry
injectivity, parent_strict, spans and interval_valid. No Jungle is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem clockEventMemory_postInjective {N : Type u}
    {after : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory after layout clock)
    (unique : SourceIntervalPostInjective after.heap layout.intervals) :
    Function.Injective clock.post := by
  intro a b same
  have left : SourceIntervalPostAt after.heap layout.intervals (layout.label a) (clock.post b : Int) := by
    rw [← same]
    exact ⟨layout.cell a,.integer (clock.pre a),memory.cellRead a,memory.cells a⟩
  have right : SourceIntervalPostAt after.heap layout.intervals (layout.label b) (clock.post b : Int) :=
    ⟨layout.cell b,.integer (clock.pre b),memory.cellRead b,memory.cells b⟩
  exact layout.injective (unique _ _ _ left right)

theorem sourceRedSeqRegistration_constructedPostInjective {V : Type u}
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
      (∀ a b, clock.post a = clock.post b → a = b) := by
  obtain ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique⟩ :=
    sourceRedSeqRegistration_constructedPreInjective live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have unique := sourceWholeRebuild_postInjective sourcedLive sourcedRegistry run
  have decoded := clockEventMemory_postInjective memory (by simpa only [intervalSame] using unique)
  exact ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,decoded⟩

end LNF.Reducible.DfsD3
