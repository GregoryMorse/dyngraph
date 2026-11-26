module

public import LNF.Reducible.SourceRebuildIntervalPayloadShape
public import LNF.Reducible.SourceRebuildPendingLoop
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Unfinished exit slots follow actual native scan and pending tuple pushes.
    This is storage/control conservation, not semantic timestamp correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildUnfinishedPost (heap : Heap) (intervals : Nat) (node : Int) : Prop :=
  ∃ cell start, readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) ∧
    heap cell = some (.array [.integer start,.none])

@[expose] def SourceRebuildPendingPostCoverage (heap : Heap) (intervals : Nat)
    (rows : List RebuildPendingRow) : Prop :=
  ∀ candidate, SourceRebuildUnfinishedPost heap intervals candidate →
    ∃ row ∈ rows, row.2.1 = candidate

private theorem unfinished_frame {heap after : Heap} {intervals : Nat} {candidate : Int}
    (dictionaryFrame : after intervals = heap intervals)
    (arrayFrame : ∀ cell, readSubscript heap (.reference intervals) (.integer candidate) =
      some (.reference cell) → after cell = heap cell)
    (unfinished : SourceRebuildUnfinishedPost after intervals candidate) :
    SourceRebuildUnfinishedPost heap intervals candidate := by
  obtain ⟨cell,start,read,typed⟩ := unfinished
  have previous : readSubscript heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
    by simpa only [readSubscript,dictionaryFrame] using read
  exact ⟨cell,start,previous,(arrayFrame cell previous).symm.trans typed⟩

theorem sourceRebuildNativeNext_unfinishedPost {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph cursor localIndex : Nat} {candidate cursorIndex : Int}
    {receiver : Value} {result : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after)
    (unfinished : SourceRebuildUnfinishedPost after intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have dictTyped : before.heap intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) :=
      by simpa only [same] using clock.intervalHeap
    apply unfinished_frame (arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ dictTyped) _ unfinished
    intro cell read
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ read
    have equal : address = cell := Value.reference.inj reference.symm
    subst address
    exact arraySet_roleFrame cursorTyped cursorOwned advance cell (.intervalList candidate) owned (by simp)
  | nativeDone => exact unfinished
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildDescend_unfinishedPost {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after)
    (unfinished : SourceRebuildUnfinishedPost after.heap intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
  apply unfinished_frame (sourceRebuildDescend_intervalDictionaryFrame storage run) _ unfinished
  intro cell read
  obtain ⟨address,start,post,reference,typed⟩ := shape candidate _ read
  have equal : cell = address := Value.reference.inj reference
  subst address
  obtain ⟨clock⟩ := storage.core.clock
  obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ read
  have equal : address = cell := Value.reference.inj reference.symm
  subst address
  exact (sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned typed childField run).2.trans typed.symm

theorem sourceRebuildExitClock_unfinishedPost {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node candidate time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (different : candidate ≠ node)
    (run : SourceRebuildExitClockRun intervals reverse node time before after)
    (unfinished : SourceRebuildUnfinishedPost after.heap intervals candidate) :
    SourceRebuildUnfinishedPost before.heap intervals candidate := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | exit lookup slot reverseWrite =>
    have dictionaryFrame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at dictionaryFrame
    apply unfinished_frame dictionaryFrame _ unfinished
    intro cell read
    obtain ⟨address,start,post,reference,typed⟩ := shape candidate _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned candidate _ read
    have equal : address = cell := Value.reference.inj reference.symm
    subst address
    obtain ⟨target,targetReference,targetOwned⟩ := clock.cellsOwned node _ lookup
    rw [targetReference] at slot
    have actual := slot
    cases targetTyped : before.heap target <;> simp [arraySet,targetTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame targetTyped targetOwned actual cell (.intervalList candidate) owned (by simpa using different)
    have slotted := first.trans typed
    exact (dictionaryWrite_array_frame slotted reverseWrite).trans first

theorem sourceRebuildExitClock_postClosed {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    ¬ SourceRebuildUnfinishedPost after.heap intervals node := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | @exit slottedHeap afterHeap intervalCell lookup slot reverseWrite =>
    have dictionaryFrame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at dictionaryFrame
    obtain ⟨cell,start,post,reference,typed⟩ := shape node _ lookup
    rw [reference] at slot
    have slotted : slottedHeap cell = some (.array [.integer start,.integer time]) := by
      rw [arraySet_result typed slot]
      simp [replaceObject]
    have finalTyped := (dictionaryWrite_array_frame slotted reverseWrite).trans slotted
    intro unfinished
    obtain ⟨address,entry,read,noneTyped⟩ := unfinished
    have previous : readSubscript before.heap (.reference intervals) (.integer node) = some (.reference address) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    have equal : cell = address := Value.reference.inj (reference.symm.trans (Option.some.inj (lookup.symm.trans previous)))
    subst address
    have impossible := finalTyped.symm.trans noneTyped
    simp at impossible

theorem sourceRebuildScan_pendingPostConservation {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadShape before.heap intervals)
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingPostCoverage after.heap intervals finalRows := by
  induction run generalizing cursorIndex rows with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField)
      (sourceRebuildNext_intervalPayloadShape storage shape next)
      (fun candidate unfinished => coverage candidate
        (sourceRebuildNativeNext_unfinishedPost storage cursorOwned cursorTyped next unfinished))
  | @child index before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    have currentField : readAttribute nextHeap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,frame] using childField
    obtain ⟨parentTuple,childTuple,finalPending⟩ := sourceRebuildPendingStack_descend current currentPending
      (Or.inr ⟨cursor,receiver,_,rfl,cursorOwned,currentCursor⟩) currentField descend
    refine ⟨_,finalPending,?_⟩
    intro candidate unfinished
    have prior := sourceRebuildDescend_unfinishedPost current currentPending.owned currentField
      (sourceRebuildNext_intervalPayloadShape storage shape next) descend unfinished
    rcases coverage candidate (sourceRebuildNativeNext_unfinishedPost storage cursorOwned cursorTyped next prior) with active | ⟨row,member,equal⟩
    · exact ⟨(parentTuple,node,.reference cursor),by simp,active.symm⟩
    · exact ⟨row,List.mem_append_left _ member,equal⟩
  | exhausted next exit =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentShape := sourceRebuildNext_intervalPayloadShape storage shape next
    refine ⟨rows,sourceRebuildPendingStack_exitClock current currentPending exit,?_⟩
    intro candidate unfinished
    have different : candidate ≠ node := by
      intro equal
      subst candidate
      exact sourceRebuildExitClock_postClosed current currentShape exit unfinished
    have prior := sourceRebuildExitClock_unfinishedPost current currentShape different exit unfinished
    rcases coverage candidate (sourceRebuildNativeNext_unfinishedPost storage cursorOwned cursorTyped next prior) with active | covered
    · exact False.elim (different active)
    · exact covered

end LNF.Reducible.DfsD3
