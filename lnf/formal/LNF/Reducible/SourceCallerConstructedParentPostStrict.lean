module

import LNF.Reducible.SourceCallerConstructedLaminar
public import LNF.Reducible.SourceWholeRebuildParentPostProgress

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem graphHierarchy_clockParentPostStrict {N : Type u}
    {after : OwnedHeap} {childLayout : ChildLayout N} {parents : Nat} {root : N}
    {tree : HybridTree N} {clockLayout : ClockLayout N} {clock : HybridClock N}
    (hierarchy : GraphHierarchy after childLayout parents root tree)
    (memory : ClockEventMemory after clockLayout clock)
    (sameLabels : childLayout.label = clockLayout.label)
    (ordering : ∀ child parent stamp,
      readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) →
      SourceIntervalPostAt after.heap clockLayout.intervals child stamp →
      ∃ parentStamp, SourceIntervalPostAt after.heap clockLayout.intervals parent parentStamp ∧ stamp < parentStamp) :
    ∀ target source, tree.parent target = some source → clock.post target < clock.post source := by
  intro target source parent
  have read : readSubscript after.heap (.reference parents) (.integer (clockLayout.label target)) =
      some (.integer (clockLayout.label source)) := by
    simpa only [sameLabels,parent,sourceNodeValue] using hierarchy.hierarchy.parentReads target
  have post : SourceIntervalPostAt after.heap clockLayout.intervals (clockLayout.label target) (clock.post target : Int) :=
    ⟨clockLayout.cell target,.integer (clock.pre target),memory.cellRead target,memory.cells target⟩
  obtain ⟨parentStamp,parentPost,strict⟩ := ordering _ _ _ read post
  obtain ⟨cell,pre,cellRead,array⟩ := parentPost
  have address := Value.reference.inj (Option.some.inj (cellRead.symm.trans (memory.cellRead source)))
  subst cell
  have equal := Option.some.inj (array.symm.trans (memory.cells source))
  have stamp : parentStamp = (clock.post source : Int) := by
    cases equal
    rfl
  omega

theorem parentClock_ancestryForward {V : Type u} {parent : V → Option V}
    {pre post : Option V → Nat}
    (preStrict : ∀ node, pre (parent node) < pre (some node))
    (postStrict : ∀ node, post (some node) < post (parent node)) :
    ∀ a b, Reach (LNF.parentEdge parent) a b → pre a ≤ pre b ∧ post b ≤ post a := by
  intro a b walk
  induction walk with
  | refl => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @tail previous target history edge ih =>
    obtain ⟨node,same,parentRead⟩ := edge
    subst target
    exact ⟨Nat.le_trans ih.1 (by simpa only [parentRead] using Nat.le_of_lt (preStrict node)),
      Nat.le_trans (by simpa only [parentRead] using Nat.le_of_lt (postStrict node)) ih.2⟩

theorem sourceRedSeqRegistration_constructedParentPostStrict {V : Type u}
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
      (∀ a b, Reach (LNF.parentEdge parent) a b → clock.pre a ≤ clock.pre b ∧ clock.post b ≤ clock.post a) := by
  obtain ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar⟩ :=
    sourceRedSeqRegistration_constructedLaminar live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have ordering := sourceWholeRebuild_parentPostStrict sourcedLive sourcedRegistry run
  have decoded := graphHierarchy_clockParentPostStrict hierarchy memory
    (childLabel.trans clockLabel.symm) (by simpa only [parentAddress,intervalSame] using ordering)
  exact ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar,(fun node => decoded (some node) (parent node) (parentReads node)),
    parentClock_ancestryForward parentStrict (fun node => decoded (some node) (parent node) (parentReads node))⟩

end LNF.Reducible.DfsD3
