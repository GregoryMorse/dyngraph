module

public import LNF.Reducible.SourceGraphHierarchyIntervalAncestry

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem sourceRedSeqRegistration_constructedAncestry {V : Type u}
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
      (∀ a b, clock.pre a ≠ clock.post b) ∧
      (∀ a b, (clock.pre a ≤ clock.pre b ∧ clock.post b ≤ clock.post a) ∨
        (clock.pre b ≤ clock.pre a ∧ clock.post a ≤ clock.post b) ∨
        clock.post a < clock.pre b ∨ clock.post b < clock.pre a) ∧
      (∀ node, clock.post (some node) < clock.post (parent node)) ∧
      (∀ a b, Reach (LNF.parentEdge parent) a b ↔ clock.pre a ≤ clock.pre b ∧ clock.post b ≤ clock.post a) := by
  obtain ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar,postStrict,forward⟩ :=
    sourceRedSeqRegistration_constructedParentPostStrict live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have ancestry := sourceWholeRebuild_intervalAncestry sourcedLive sourcedRegistry run
  have reverseAncestry := graphHierarchy_clockAncestryReverse hierarchy memory
    (childLabel.trans clockLabel.symm) (by simpa only [childLabel] using injective) parentReads valid
    (by simpa only [parentAddress,intervalSame] using ancestry)
  exact ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar,postStrict,
    (fun a b => ⟨forward a b,reverseAncestry a b⟩)⟩

theorem sourceRedSeqRegistration_constructedJungle {V : Type u}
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
    ∃ clockLayout : ClockLayout (Option V), ∃ clock : HybridClock (Option V), ∃ jungle : LNF.Jungle V,
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧ parents = treeLayout.parents ∧
      GraphHierarchy after childLayout parents none tree ∧
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      ClockEventMemory after clockLayout clock ∧
      SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals reverse (clock.time : Int) ∧
      jungle.pre = clock.pre ∧ jungle.post = clock.post ∧
      (∀ node, tree.parent (some node) = some (jungle.parent node)) := by
  obtain ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar,postStrict,ancestry⟩ :=
    sourceRedSeqRegistration_constructedAncestry live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  let jungle : LNF.Jungle V :=
    { parent := parent, pre := clock.pre, post := clock.post,
      interval_valid := valid, pre_injective := preUnique, post_injective := postUnique,
      interval_laminar := laminar, events_distinct := eventsDistinct, parent_strict := parentStrict,
      spans := spans, ancestry_intervals := ancestry }
  exact ⟨childLayout,parents,tree,clockLayout,clock,jungle,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,clockLabel,intervalSame,reverseSame,memory,trace,rfl,rfl,parentReads⟩

end LNF.Reducible.DfsD3
