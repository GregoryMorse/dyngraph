module

public import LNF.Reducible.SourceWholeRebuildOpenRows
public import LNF.Reducible.SourceRebuildEntryInjective

public section

/-! Strict entry order concerns initialized pending tuples. A fresh None tuple
    has not entered yet; actual pop/preparation establishes its active order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildPendingEntryOrder (heap : Heap) (intervals : Nat) (rows : List RebuildPendingRow) : Prop :=
  rows.Pairwise (fun left right => left.2.2 ≠ .none → right.2.2 ≠ .none →
    ∀ first second, SourceIntervalEntryAt heap intervals left.2.1 first →
      SourceIntervalEntryAt heap intervals right.2.1 second → first < second)

@[expose] def SourceRebuildActiveEntryAfter (heap : Heap) (intervals : Nat) (rows : List RebuildPendingRow) (node : Int) : Prop :=
  ∀ row ∈ rows, row.2.2 ≠ .none → ∀ first second,
    SourceIntervalEntryAt heap intervals row.2.1 first → SourceIntervalEntryAt heap intervals node second → first < second

theorem sourceRebuildPendingEntryOrder_ofFrames {heap after : Heap} {intervals : Nat} {rows : List RebuildPendingRow}
    (ordered : SourceRebuildPendingEntryOrder heap intervals rows)
    (frame : ∀ row ∈ rows, ∀ start, SourceIntervalEntryAt after intervals row.2.1 start →
      SourceIntervalEntryAt heap intervals row.2.1 start) : SourceRebuildPendingEntryOrder after intervals rows := by
  induction rows with
  | nil => exact .nil
  | cons head tail ih =>
    obtain ⟨beforeHead,beforeTail⟩ := List.pairwise_cons.mp ordered
    apply List.pairwise_cons.mpr
    refine ⟨?_,?_⟩
    · intro row member headReady rowReady first second headEntry rowEntry
      exact beforeHead row member headReady rowReady first second
        (frame head (by simp) first headEntry) (frame row (by simp [member]) second rowEntry)
    · exact ih beforeTail (fun row member start entry => frame row (by simp [member]) start entry)

theorem sourceRebuildActiveEntryAfter_ofFrames {heap after : Heap} {intervals : Nat}
    {rows : List RebuildPendingRow} {node : Int}
    (ordered : SourceRebuildActiveEntryAfter heap intervals rows node)
    (rowFrame : ∀ row ∈ rows, ∀ start, SourceIntervalEntryAt after intervals row.2.1 start →
      SourceIntervalEntryAt heap intervals row.2.1 start)
    (activeFrame : ∀ start, SourceIntervalEntryAt after intervals node start → SourceIntervalEntryAt heap intervals node start) :
    SourceRebuildActiveEntryAfter after intervals rows node := by
  intro row member ready first second rowEntry activeEntry
  exact ordered row member ready first second (rowFrame row member first rowEntry) (activeFrame second activeEntry)

theorem sourceRebuildPendingEntryOrder_pop {heap : Heap} {intervals : Nat} {rows prior : List RebuildPendingRow}
    {tuple : Nat} {node : Int} {pre : Value}
    (split : rows = prior ++ [(tuple,node,pre)])
    (ordered : SourceRebuildPendingEntryOrder heap intervals rows) :
    SourceRebuildPendingEntryOrder heap intervals prior ∧
      (pre ≠ .none → SourceRebuildActiveEntryAfter heap intervals prior node) := by
  have pairwise := ordered
  rw [SourceRebuildPendingEntryOrder,split,List.pairwise_append] at pairwise
  refine ⟨pairwise.1,?_⟩
  intro ready row member rowReady first second rowEntry activeEntry
  exact pairwise.2.2 row member (tuple,node,pre) (by simp) rowReady ready first second rowEntry activeEntry

theorem sourceRebuildPendingEntryOrder_enter {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordered : SourceRebuildPendingEntryOrder before.heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildPendingEntryOrder after.heap intervals rows ∧ SourceRebuildActiveEntryAfter after.heap intervals rows node := by
  have different : ∀ row ∈ rows, row.2.1 ≠ node := by
    intro row member equal
    exact activeAbsent (List.mem_map.mpr ⟨row,member,equal⟩)
  have frame : ∀ row ∈ rows, ∀ start, SourceIntervalEntryAt after.heap intervals row.2.1 start →
      SourceIntervalEntryAt before.heap intervals row.2.1 start :=
    fun row member start entry => (sourceRebuildEnterClock_otherEntryAt_iff storage shape (different row member) run).mp entry
  refine ⟨sourceRebuildPendingEntryOrder_ofFrames ordered frame,?_⟩
  intro row member ready first second rowEntry activeEntry
  have below := sourceIntervalEntryAt_below shape (frame row member first rowEntry)
  have same := (sourceRebuildEnterClock_nodeEntryAt_iff storage run).mp activeEntry
  omega

theorem sourceRebuildPendingEntryOrder_prepare {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {pre prepared : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordered : SourceRebuildPendingEntryOrder before.heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (activeAfter : pre ≠ .none → SourceRebuildActiveEntryAfter before.heap intervals rows node)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) :
    SourceRebuildPendingEntryOrder after.heap intervals rows ∧ SourceRebuildActiveEntryAfter after.heap intervals rows node := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨currentOrder,currentActive⟩ := sourceRebuildPendingEntryOrder_enter storage shape ordered activeAbsent clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      have frames := fun candidate start => (sourceRebuildAllocation_entryAt_iff (candidate := candidate) (start := start) current allocate).mp
      exact ⟨sourceRebuildPendingEntryOrder_ofFrames currentOrder (fun row _ start => frames row.2.1 start),
        sourceRebuildActiveEntryAfter_ofFrames currentActive (fun row _ start => frames row.2.1 start) (frames node)⟩
    | sorted mode => cases mode
  | resume ready => exact ⟨ordered,activeAfter ready⟩

theorem sourceRebuildPop_pendingEntryBounds {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {ceiling : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals ceiling)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : SourceIntervalPayloadBelowShape after intervals ceiling := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  intro candidate cell read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some cell :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate cell previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate cell previous
  have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have different := storage_roles_separate before.owners address stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  have frame := callerArrayPop_addressFrame different run
  exact ⟨address,start,post,reference,frame.trans array,startBound,postBound⟩

theorem sourceRebuildPendingEntryOrder_popPrepare {before after : OwnedHeap} {popped : Heap}
    {tree children intervals reverse graph stack allsources visited : Nat} {node time nextTime : Int}
    {value pre cursor : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (pending : SourceRebuildPendingStack before stack rows)
    (unique : SourceRebuildPendingDistinct rows)
    (ordered : SourceRebuildPendingEntryOrder before.heap intervals rows)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,popped))
    (nodeRead : readSubscript popped value (.integer 0) = some (.integer node))
    (preRead : readSubscript popped value (.integer 1) = some pre)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      ⟨popped,before.owners⟩ cursor nextTime after) :
    ∃ prior tuple, rows = prior ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack after stack prior ∧ SourceRebuildPendingDistinct prior ∧
      node ∉ prior.map (fun row => row.2.1) ∧
      SourceRebuildPendingEntryOrder after.heap intervals prior ∧ SourceRebuildActiveEntryAfter after.heap intervals prior node := by
  obtain ⟨prior,tuple,split,equal,poppedPending,_⟩ := sourceRebuildPendingStack_pop pending pop nodeRead preRead
  obtain ⟨prefixUnique,activeAbsent⟩ := sourceRebuildPendingDistinct_pop split unique
  obtain ⟨prefixOrder,activeOrder⟩ := sourceRebuildPendingEntryOrder_pop split ordered
  have frames := fun candidate start => (sourceRebuildPop_entryAt_iff (candidate := candidate) (start := start) storage pending.owned pop).mp
  have poppedOrder := sourceRebuildPendingEntryOrder_ofFrames prefixOrder (fun row _ start => frames row.2.1 start)
  have poppedActive : pre ≠ .none → SourceRebuildActiveEntryAfter popped intervals prior node := by
    intro ready
    exact sourceRebuildActiveEntryAfter_ofFrames (activeOrder ready) (fun row _ start => frames row.2.1 start) (frames node)
  have poppedStorage := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
  obtain ⟨afterOrder,afterActive⟩ := sourceRebuildPendingEntryOrder_prepare poppedStorage
    (sourceRebuildPop_pendingEntryBounds storage pending.owned shape pop) poppedOrder activeAbsent poppedActive prepare
  exact ⟨prior,tuple,split,equal,sourceRebuildPendingStack_prepare poppedPending prepare,
    prefixUnique,activeAbsent,afterOrder,afterActive⟩

end LNF.Reducible.DfsD3
