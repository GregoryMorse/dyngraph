module

public import LNF.Reducible.SourceCallerSeedKeyOrder
import LNF.Reducible.SourceSelectorLabelPrimitives

public section

/-! Actual rebuild setup preserves graph semantics. Real successor and virtual
    source branches are bound to actual arrays/sets before scan correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildSetup_semanticGraphReads {V : Type u}
    {before after : OwnedHeap} {sources graph allsources stack visited : Nat}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (reads : GraphInputReads before.heap layout none successors)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    GraphInputReads after.heap layout none successors := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    exact graphInputReads_existingObjects
      (graphInputReads_existingObjects
        (graphInputReads_existingObjects
          (graphInputReads_existingObjects
            (graphInputReads_existingObjects reads (allocateOwned_existingObjects filterList))
            (allocateOwned_existingObjects concatenate))
          (allocateOwned_existingObjects initialTuple))
        (allocateOwned_existingObjects initialStack))
      (allocateOwned_existingObjects initialVisited)

theorem sourceRebuildSuccessorsRun_semanticRows {V : Type u}
    {heap : Heap} {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {allsources : Nat} {node : V} {receiver : Value} {values : List Value}
    (reads : GraphInputReads heap layout none successors) (virtualLabel : layout.label none = 0)
    (run : SourceRebuildSuccessorsRun layout.dictionary allsources (layout.label (some node)) heap receiver values) :
    receiver = .reference (layout.cell (some node)) ∧
      values = encodeNodes layout.label (successors (some node)) := by
  have nonzero : layout.label (some node) ≠ 0 := by
    intro same
    have equal := layout.injective (same.trans virtualLabel.symm)
    cases equal
  cases run with
  | root root read => exact False.elim (nonzero root)
  | graphNode notRoot lookup read =>
    have same := Option.some.inj ((reads.cellRead (some node) (by simp)).symm.trans lookup)
    subst receiver
    exact ⟨rfl,by simpa [sourceRebuildIterable,reads.sets (some node) (by simp)] using read.symm⟩

theorem sourceRebuildSetup_rootSuccessorsCoverage {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat} {receiver : Value} {values : List Value}
    (live : StorageLive before) (order : SourceDictionaryKeyOrder before graph)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before after)
    (run : SourceRebuildSuccessorsRun graph allsources 0 after.heap receiver values) :
    receiver = .reference allsources ∧ ∃ sourceValues : List Value,
      before.heap sources = some (.array sourceValues) ∧
      ∀ key, .integer key ∈ values ↔ .integer key ∈ sourceValues ∨
        sourceGraphKeyContains before.heap graph key = some true := by
  obtain ⟨sourceValues,combined,sourceRead,typed,coverage⟩ := sourceRebuildSetup_allsourcesKeyCoverage live order setup
  cases run with
  | root root read =>
    have same : combined = values := by simpa [sourceRebuildIterable,typed] using read
    exact ⟨rfl,sourceValues,sourceRead,by simpa only [same] using coverage⟩
  | graphNode notRoot lookup read => exact False.elim (notRoot rfl)

theorem sourceRebuildPreRun_nativeSemanticCursor {V : Type u}
    {before after : OwnedHeap} {layout : GraphSourceLayout (Option V)}
    {successors : Option V → List (Option V)} {allsources : Nat} {node : V} {pre : Value}
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (run : SourceRebuildPreRun layout.dictionary allsources none (layout.label (some node)) before pre after) :
    ∃ address, pre = .reference address ∧
      after.heap address = some (.array [.reference (layout.cell (some node)),.integer 0]) ∧
      GraphInputReads after.heap layout none successors := by
  cases run with
  | native mode source allocate =>
    have row := sourceRebuildSuccessorsRun_semanticRows reads virtualLabel source
    have created := (allocateOwned_new_role allocate).2
    exact ⟨_,rfl,by simpa only [row.1] using created,
      graphInputReads_existingObjects reads (allocateOwned_existingObjects allocate)⟩
  | sorted mode source keyReads enumeration allocate => cases mode

end LNF.Reducible.DfsD3
