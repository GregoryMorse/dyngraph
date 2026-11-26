module

public import LNF.Reducible.SourceRebuildScopedChildPayloads
import LNF.Reducible.SourceRebuildSemanticNext
import LNF.Reducible.SourceRebuildRootPreparation

public section

/-! Scoped child payload conservation uses children decoded from actual native
    graph/root iterators, including arbitrarily many executed skip steps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_scopedChildPayloadLabelDomain {V : Type u}
    {baseline : Heap} {layout : GraphSourceLayout (Option V)}
    {successors : Option V → List (Option V)} {before after : OwnedHeap}
    {tree children intervals reverse stack visited cursor localIndex : Nat} {node : V}
    {time finalTime index : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before layout.label none)
    (reads : GraphInputReads before.heap layout none successors)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after layout.label none := by
  induction run generalizing index with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact ih (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next)
      (sourceRebuildNativeNext_semanticGraphReads reads next) stackOwned owned
      (sourceRebuildNativeNext_cursorContents typed next)
  | child next guard descend =>
    obtain ⟨child,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact sourceRebuildDescend_scopedChildPayloadLabelDomain
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next)
      (by simp : some child ≠ none) stackOwned (by simpa only [label] using descend)
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact sourceRebuildExitClock_scopedChildPayloadLabelDomain
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next) clock

theorem sourceRebuildRootScan_scopedChildPayloadLabelDomain {V : Type u}
    {baseline : Heap} {label : Option V → Int} {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor allsources localIndex : Nat}
    {time finalTime index : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label none)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer index]))
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference cursor) localIndex before finalTime after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label none := by
  induction run generalizing index with
  | @skip localIndex before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) rootOwned owned (by decide)
    have framed : nextHeap allsources = some (.array values) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result typed advance]
        exact (replaceObject_other _ _ _ _ separate).trans roots
      | sortedYield mode => cases mode
    exact ih (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next)
      stackOwned owned (sourceRebuildNativeNext_cursorContents typed next) rootOwned framed
  | child next guard descend =>
    obtain ⟨child,equal⟩ := sourceRebuildNativeRootNext_realLabel roots real
      (by simp [readSubscript,typed]) next
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildDescend_scopedChildPayloadLabelDomain
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next)
      (by simp : some child ≠ none) stackOwned (by simpa only [equal] using descend)
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_scopedChildPayloadLabelDomain
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_scopedChildPayloadLabelDomain domain ⟨cursor,rfl,owned⟩ next) clock

end LNF.Reducible.DfsD3
