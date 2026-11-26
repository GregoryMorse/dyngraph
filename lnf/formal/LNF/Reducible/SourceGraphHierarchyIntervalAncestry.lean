module

public import LNF.Reducible.SourceWholeRebuildIntervalAncestry

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem sourceIntervalPostAt_functional {heap : Heap} {intervals : Nat} {node first second : Int}
    (one : SourceIntervalPostAt heap intervals node first)
    (two : SourceIntervalPostAt heap intervals node second) : first = second := by
  obtain ⟨cell,pre,read,typed⟩ := one
  obtain ⟨other,otherPre,otherRead,otherTyped⟩ := two
  have address := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
  subst other
  have equal := Option.some.inj (typed.symm.trans otherTyped)
  cases equal
  rfl

theorem graphHierarchy_parentReadReach_decode {V : Type u} {after : OwnedHeap}
    {layout : ChildLayout (Option V)} {parents : Nat} {tree : HybridTree (Option V)}
    {parent : V → Option V}
    (hierarchy : GraphHierarchy after layout parents none tree)
    (injective : Function.Injective layout.label)
    (parentReads : ∀ node, tree.parent (some node) = some (parent node))
    (a b : Option V)
    (path : Reach (sourceRebuildParentReadEdge after.heap parents) (layout.label a) (layout.label b)) :
    Reach (LNF.parentEdge parent) a b := by
  have decode : ∀ {last}, Reach (sourceRebuildParentReadEdge after.heap parents) (layout.label a) last →
      ∀ target, last = layout.label target → Reach (LNF.parentEdge parent) a target := by
    intro last walk
    induction walk with
    | refl =>
      intro target equal
      have same := injective equal
      subst target
      exact .refl
    | @tail previous target history edge ih =>
      intro semantic equal
      subst target
      have read := hierarchy.hierarchy.parentReads semantic
      dsimp only [sourceRebuildParentReadEdge] at edge
      cases semantic with
      | none =>
        rw [hierarchy.rootNil] at read
        simp only [sourceNodeValue] at read
        have impossible := Option.some.inj (edge.symm.trans read)
        cases impossible
      | some node =>
        rw [parentReads node] at read
        simp only [sourceNodeValue] at read
        have previousLabel := Value.integer.inj (Option.some.inj (edge.symm.trans read))
        exact .tail (ih (parent node) previousLabel) ⟨node,rfl,rfl⟩
  exact decode path b rfl

theorem graphHierarchy_clockAncestryReverse {V : Type u} {after : OwnedHeap}
    {childLayout : ChildLayout (Option V)} {parents : Nat} {tree : HybridTree (Option V)}
    {clockLayout : ClockLayout (Option V)} {clock : HybridClock (Option V)}
    {parent : V → Option V}
    (hierarchy : GraphHierarchy after childLayout parents none tree)
    (memory : ClockEventMemory after clockLayout clock)
    (sameLabels : childLayout.label = clockLayout.label)
    (injective : Function.Injective childLayout.label)
    (parentReads : ∀ node, tree.parent (some node) = some (parent node))
    (valid : ∀ node, clock.pre node < clock.post node)
    (ancestry : SourceIntervalAncestry after.heap parents clockLayout.intervals) :
    ∀ a b, clock.pre a ≤ clock.pre b ∧ clock.post b ≤ clock.post a →
      Reach (LNF.parentEdge parent) a b := by
  intro a b inside
  have entry (node : Option V) : SourceIntervalEntryAt after.heap clockLayout.intervals
      (clockLayout.label node) (clock.pre node : Int) :=
    ⟨clockLayout.cell node,.integer (clock.post node),memory.cellRead node,memory.cells node⟩
  have post (node : Option V) : SourceIntervalPostAt after.heap clockLayout.intervals
      (clockLayout.label node) (clock.post node : Int) :=
    ⟨clockLayout.cell node,.integer (clock.pre node),memory.cellRead node,memory.cells node⟩
  have path := ancestry _ _ _ _ (entry a) (entry b) (by omega) (by
    intro stamp observation
    have same := sourceIntervalPostAt_functional observation (post a)
    have bounded := valid b
    omega)
  exact graphHierarchy_parentReadReach_decode hierarchy injective parentReads a b
    (by simpa only [sameLabels] using path)

end LNF.Reducible.DfsD3
