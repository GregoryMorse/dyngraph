module

public import LNF.Reducible.SourceRebuildVirtualRootNilFrames
import LNF.Reducible.SourceRebuildSemanticNext
import LNF.Reducible.SourceRebuildRootPreparation

public section

/-! Actual graph/root iterator contents force every descended child away from
    virtual zero. Native skip/child/exhausted scans preserve Python None there. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildScan_virtualRootNil {V : Type u}
    {layout : GraphSourceLayout (Option V)}
    {successors : Option V → List (Option V)} {before after : OwnedHeap}
    {tree children intervals reverse stack visited cursor localIndex : Nat} {node : V}
    {time finalTime index : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  induction run generalizing index with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact ih (maintainedHistory_projection storage history)
      (sourceRebuildNext_virtualRootNil domain next)
      (sourceRebuildNativeNext_semanticGraphReads reads next) owned
      (sourceRebuildNativeNext_cursorContents typed next)
  | child next guard descend =>
    obtain ⟨child,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact sourceRebuildDescend_virtualRootNil (child := layout.label (some child))
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_virtualRootNil domain next)
      (by intro same; have impossible := layout.injective (virtualLabel.trans same); cases impossible)
      (by simpa only [label] using descend)
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := layout.dictionary) next
    exact sourceRebuildExitClock_virtualRootNil
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_virtualRootNil domain next) clock

theorem sourceRebuildRootScan_virtualRootNil {V : Type u}
    {label : Option V → Int} {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor allsources localIndex : Nat}
    {time finalTime index : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [.reference allsources,.integer index]))
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference cursor) localIndex before finalTime after) :
    SourceRebuildVirtualRootNil after.heap tree := by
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
      (sourceRebuildNext_virtualRootNil domain next)
      owned (sourceRebuildNativeNext_cursorContents typed next) rootOwned framed
  | child next guard descend =>
    obtain ⟨child,equal⟩ := sourceRebuildNativeRootNext_realLabel roots real
      (by simp [readSubscript,typed]) next
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildDescend_virtualRootNil (child := label (some child))
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_virtualRootNil domain next)
      (by intro same; have impossible := injective (virtualLabel.trans same); cases impossible)
      (by simpa only [equal] using descend)
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact sourceRebuildExitClock_virtualRootNil
      (maintainedHistory_projection storage history)
      (sourceRebuildNext_virtualRootNil domain next) clock

end LNF.Reducible.DfsD3
