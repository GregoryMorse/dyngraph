module

public import LNF.Reducible.SourceRebuildPrepareStack
import LNF.Reducible.SourceRebuildExhaustionCoverage

public section

/-! Derive the first actual scan's descent context and compose parent/stack
    and next child while results. Constructor-to-BEFORE binding is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem next_setFrame {heap after : Heap} {cursor : Value} {index : Nat} {result : Option Int}
    (run : SourceRebuildNextRun none cursor index heap result after) : SetObjectFrame heap after := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_setObjectFrame (arraySet_mutation advance)
  | nativeDone => exact fun _ _ _ => rfl
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildRootScan_firstRealRoot_context {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited allsources address parents localIndex : Nat}
    {time finalTime : Int} {rest current : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (contents : before.heap allsources = some (.array (.integer 1 :: rest)))
    (cursor : before.heap address = some (.array [.reference allsources,.integer 0]))
    (visitedTyped : before.heap visited = some (.set current))
    (membership : ∀ value, value ∈ current ↔ value = .integer 0)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference address) localIndex before finalTime after) :
    finalTime = time ∧ ∃ descentBefore : OwnedHeap,
      MaintainedBackendStorage descentBefore tree children intervals reverse graph ∧
      descentBefore.owners stack = some (.privateStorage 2) ∧
      descentBefore.heap stack = some (.array []) ∧
      readAttribute descentBefore.heap (.reference tree) "virtual_root" = some (.integer 0) ∧
      readAttribute descentBefore.heap (.reference tree) "pred" = some (.reference parents) ∧
      SourceRebuildDescendRun tree children stack 0 1 (.reference address) descentBefore after := by
  have absent : .integer 1 ∉ current := by simp [membership]
  cases run with
  | skip next guard tail =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    have childOne := observation.2
    simp at childOne
    have nextTyped := (next_setFrame next visited current visitedTyped).trans visitedTyped
    simp [nativeIntSetContains,nextTyped,← childOne,absent] at guard
  | @child localIndex before after nextHeap child next guard descend =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    have childOne : child = 1 := by simpa using observation.2.symm
    subst child
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) (before := before) next
    have nextStorage := maintainedHistory_projection storage history
    obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
    have treeFrame := maintainedHistory_attributeFrame treeTyped history
    change nextHeap tree = before.heap tree at treeFrame
    have nextRoot : readAttribute nextHeap (.reference tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute,treeFrame] using rootRead
    have nextParent : readAttribute nextHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,treeFrame] using parentRead
    exact ⟨rfl,⟨nextHeap,before.owners⟩,nextStorage,owned,
      sourceRebuildNativeNext_emptyStack empty cursor next,nextRoot,nextParent,descend⟩
  | exhausted next clock =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    simp at observation

theorem sourceRebuildRootScan_firstRealRoot_parentAndStack {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited allsources address parents localIndex : Nat}
    {time finalTime : Int} {rest current : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (contents : before.heap allsources = some (.array (.integer 1 :: rest)))
    (cursor : before.heap address = some (.array [.reference allsources,.integer 0]))
    (visitedTyped : before.heap visited = some (.set current))
    (membership : ∀ value, value ∈ current ↔ value = .integer 0)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference address) localIndex before finalTime after) :
    finalTime = time ∧
      readSubscript after.heap (.reference parents) (.integer 1) = some (.integer 0) ∧
      ∃ parentTuple childTuple,
        after.heap parentTuple = some (.array [.integer 0,.reference address]) ∧
        after.heap childTuple = some (.array [.integer 1,.none]) ∧
        after.heap stack = some (.array [.reference parentTuple,.reference childTuple]) := by
  obtain ⟨same,descentBefore,nextStorage,nextOwner,nextEmpty,nextRoot,nextParent,descend⟩ :=
    sourceRebuildRootScan_firstRealRoot_context storage owned empty rootRead parentRead contents cursor
      visitedTyped membership run
  exact ⟨same,sourceRebuildDescend_virtualParentAndStack nextStorage nextOwner nextEmpty nextRoot nextParent descend⟩

theorem sourceRebuildRootScan_firstRealRoot_childWhile {before iterated after : OwnedHeap}
    {tree children intervals reverse graph stack visited allsources address parents localIndex : Nat}
    {time scanTime finalTime : Int} {rest current : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (contents : before.heap allsources = some (.array (.integer 1 :: rest)))
    (cursor : before.heap address = some (.array [.reference allsources,.integer 0]))
    (visitedTyped : before.heap visited = some (.set current))
    (membership : ∀ value, value ∈ current ↔ value = .integer 0)
    (scan : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference address) localIndex before scanTime iterated)
    (loop : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      scanTime iterated finalTime after) :
    scanTime = time ∧
      readSubscript iterated.heap (.reference parents) (.integer 1) = some (.integer 0) ∧
      ∃ (popped : Heap) (prepared nextIterated : OwnedHeap) (childCursor : Value)
        (parentTuple : Nat) (nextTime : Int),
        popped parentTuple = some (.array [.integer 0,.reference address]) ∧
        popped stack = some (.array [.reference parentTuple]) ∧
        SourceRebuildPrepareRun intervals reverse graph allsources visited none 1 time .none
          ⟨popped,iterated.owners⟩ childCursor (time + 1) prepared ∧
        SourceRebuildScanRun tree children intervals reverse graph stack visited none 1 (time + 1)
          childCursor 0 prepared nextTime nextIterated ∧
        SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
          nextTime nextIterated finalTime after := by
  obtain ⟨same,descentBefore,nextStorage,nextOwner,nextEmpty,nextRoot,nextParent,descend⟩ :=
    sourceRebuildRootScan_firstRealRoot_context storage owned empty rootRead parentRead contents cursor
      visitedTyped membership scan
  subst scanTime
  exact ⟨rfl,sourceRebuildDescend_virtualChildWhile nextStorage nextOwner nextEmpty nextRoot nextParent descend loop⟩

end LNF.Reducible.DfsD3
