module

public import LNF.Reducible.SourceCallerConstructedPreInjective

public section

/-! Native post observations and exact exit writes. Distinct node ownership
separates interval cells, and the current timestamp exceeds previous posts. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalPostAt (heap : Heap) (intervals : Nat) (node stamp : Int) : Prop :=
  ∃ cell pre, readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) ∧
    heap cell = some (.array [pre,.integer stamp])

@[expose] def SourceIntervalPostInjective (heap : Heap) (intervals : Nat) : Prop :=
  ∀ a b stamp, SourceIntervalPostAt heap intervals a stamp →
    SourceIntervalPostAt heap intervals b stamp → a = b

private theorem postAt_frame {heap after : Heap} {intervals : Nat} {node stamp : Int}
    (dictionaryFrame : after intervals = heap intervals)
    (cellFrame : ∀ candidate cell,
      readSubscript heap (.reference intervals) (.integer candidate) = some (.reference cell) →
      after cell = heap cell) :
    SourceIntervalPostAt after intervals node stamp ↔ SourceIntervalPostAt heap intervals node stamp := by
  constructor
  · rintro ⟨cell,pre,read,array⟩
    have previous : readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,pre,previous,by simpa only [cellFrame node cell previous] using array⟩
  · rintro ⟨cell,pre,read,array⟩
    exact ⟨cell,pre,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame node cell read).trans array⟩

theorem sourceIntervalPostAt_below {heap : Heap} {intervals : Nat} {node stamp ceiling : Int}
    (shape : SourceIntervalPayloadBelowShape heap intervals ceiling)
    (post : SourceIntervalPostAt heap intervals node stamp) : stamp < ceiling := by
  obtain ⟨cell,pre,read,array⟩ := post
  obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape node _ read
  have cells : cell = oldCell := Value.reference.inj reference
  subst oldCell
  have equal := Option.some.inj (oldArray.symm.trans array)
  cases oldPost with
  | none => simp [sourceIntervalPostValue] at equal
  | some value =>
    have bound := postBound value rfl
    simp [sourceIntervalPostValue] at equal
    omega

theorem sourceIntervalPostInjective_ofFrames {heap after : Heap} {intervals : Nat}
    (unique : SourceIntervalPostInjective heap intervals)
    (frame : ∀ node stamp, SourceIntervalPostAt after intervals node stamp ↔ SourceIntervalPostAt heap intervals node stamp) :
    SourceIntervalPostInjective after intervals := by
  intro a b stamp left right
  exact unique a b stamp ((frame a stamp).mp left) ((frame b stamp).mp right)

theorem sourceRebuildExitClock_nodePostAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time stamp : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPostAt after.heap intervals node stamp ↔ stamp = time := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | @exit slotted afterHeap receiver lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    obtain ⟨cell,start,post,reference,array,startBound,postBound⟩ := shape node receiver lookup
    rw [reference] at slot
    have slottedArray : slotted cell = some (.array [.integer start,.integer time]) := by
      rw [arraySet_result array slot]
      simp [replaceObject]
    have currentArray := (dictionaryWrite_array_frame slottedArray reverseWrite).trans slottedArray
    have currentRead : readSubscript afterHeap (.reference intervals) (.integer node) = some (.reference cell) := by
      simpa only [readSubscript,frame,reference] using lookup
    constructor
    · rintro ⟨actualCell,pre,read,typed⟩
      have equalCell : actualCell = cell := Value.reference.inj (Option.some.inj (read.symm.trans currentRead))
      subst actualCell
      have equal := Option.some.inj (typed.symm.trans currentArray)
      have tail := (List.cons.inj (Object.array.inj equal)).2
      exact Value.integer.inj (List.cons.inj tail).1
    · intro equal
      subst stamp
      exact ⟨cell,.integer start,currentRead,currentArray⟩

theorem sourceRebuildExitClock_otherPostAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time candidate stamp : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (different : candidate ≠ node)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPostAt after.heap intervals candidate stamp ↔ SourceIntervalPostAt before.heap intervals candidate stamp := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | @exit slotted afterHeap receiver lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    obtain ⟨target,start,post,reference,targetArray,_,_⟩ := shape node receiver lookup
    obtain ⟨ownedTarget,targetReference,targetOwned⟩ := clock.cellsOwned node receiver lookup
    have sameTarget : ownedTarget = target := Value.reference.inj (targetReference.symm.trans reference)
    subst ownedTarget
    rw [reference] at slot
    constructor
    · rintro ⟨cell,pre,read,array⟩
      have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
        by simpa only [readSubscript,frame] using read
      obtain ⟨ownedCell,cellReference,cellOwned⟩ := clock.cellsOwned candidate _ previous
      have sameCell : cell = ownedCell := Value.reference.inj cellReference
      subst ownedCell
      have separated := storage_roles_separate before.owners cell target (.intervalList candidate) (.intervalList node)
        cellOwned targetOwned (by intro equal; exact different (StorageRole.intervalList.inj equal))
      obtain ⟨oldCell,oldStart,oldPost,oldReference,oldArray,_,_⟩ := shape candidate _ previous
      have sameCell : cell = oldCell := Value.reference.inj oldReference
      subst oldCell
      have slotFrame : slotted cell = before.heap cell := by
        rw [arraySet_result targetArray slot]
        exact replaceObject_other _ _ _ _ separated
      have slottedArray := slotFrame.trans oldArray
      have reverseFrame := dictionaryWrite_array_frame slottedArray reverseWrite
      exact ⟨cell,pre,previous,(reverseFrame.trans slotFrame).symm.trans array⟩
    · rintro ⟨cell,pre,read,array⟩
      obtain ⟨ownedCell,cellReference,cellOwned⟩ := clock.cellsOwned candidate _ read
      have sameCell : cell = ownedCell := Value.reference.inj cellReference
      subst ownedCell
      have separated := storage_roles_separate before.owners cell target (.intervalList candidate) (.intervalList node)
        cellOwned targetOwned (by intro equal; exact different (StorageRole.intervalList.inj equal))
      have slotFrame : slotted cell = before.heap cell := by
        rw [arraySet_result targetArray slot]
        exact replaceObject_other _ _ _ _ separated
      have slottedArray := slotFrame.trans array
      exact ⟨cell,pre,by simpa only [readSubscript,frame] using read,
        (dictionaryWrite_array_frame slottedArray reverseWrite).trans slottedArray⟩

theorem sourceRebuildExitClock_postInjective {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (unique : SourceIntervalPostInjective before.heap intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalPostInjective after.heap intervals := by
  intro a b stamp left right
  by_cases leftNew : a = node
  · subst a
    have stampSame := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp left
    by_cases rightNew : b = node
    · exact rightNew.symm
    · have previous := (sourceRebuildExitClock_otherPostAt_iff storage shape rightNew run).mp right
      have below := sourceIntervalPostAt_below shape previous
      omega
  · by_cases rightNew : b = node
    · subst b
      have stampSame := (sourceRebuildExitClock_nodePostAt_iff storage shape run).mp right
      have previous := (sourceRebuildExitClock_otherPostAt_iff storage shape leftNew run).mp left
      have below := sourceIntervalPostAt_below shape previous
      omega
    · exact unique a b stamp
        ((sourceRebuildExitClock_otherPostAt_iff storage shape leftNew run).mp left)
        ((sourceRebuildExitClock_otherPostAt_iff storage shape rightNew run).mp right)

theorem sourceRebuildNext_postAt_iff {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceIntervalPostAt after intervals candidate start ↔ SourceIntervalPostAt before.heap intervals candidate start := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨clock⟩ := storage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed
    have actual := advance
    cases pre <;> try simp [arraySet] at advance
    rename_i cursor
    apply postAt_frame dictionaryFrame
    intro node cell read
    obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    have different := storage_roles_separate before.owners cell cursor
      (.intervalList node) (.privateStorage 11) cellOwned (owned mode cursor rfl) (by intro equal; cases equal)
    cases cursorTyped : before.heap cursor <;> simp [cursorTyped] at advance
    rename_i object
    cases object <;> try simp at advance
    rw [arraySet_result cursorTyped actual]
    exact replaceObject_other _ _ _ _ different
  | nativeDone => rfl
  | sortedYield => rfl
  | sortedDone => rfl

theorem sourceRebuildPop_postAt_iff {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceIntervalPostAt after intervals candidate start ↔ SourceIntervalPostAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  apply postAt_frame (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed)
  intro node cell read
  obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ read
  have equal : cell = address := Value.reference.inj reference
  subst address
  have different := storage_roles_separate before.owners cell stack (.intervalList node)
    privateStackRole cellOwned stackOwned (by simp [privateStackRole])
  exact callerArrayPop_addressFrame different run

theorem sourceRebuildAllocation_postAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph allocated : Nat} {role : StorageRole} {object : Object}
    {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before allocated role object = some after) :
    SourceIntervalPostAt after.heap intervals candidate start ↔ SourceIntervalPostAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := allocateOwned_existingObjects run _ _ typed
  have cellFrame : ∀ node cell,
      readSubscript before.heap (.reference intervals) (.integer node) = some (.reference cell) →
      after.heap cell = before.heap cell := by
    intro node cell read
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned node _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    obtain ⟨existing,typed⟩ := storage.core.live _ _ owned
    exact allocateOwned_existingObjects run _ _ typed
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,post,previous,by simpa only [cellFrame candidate cell previous] using array⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame candidate cell read).trans array⟩


theorem sourceRebuildEnterClock_noNodePost {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time stamp : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    ¬ SourceIntervalPostAt after.heap intervals node stamp := by
  obtain ⟨newCell,newRead,newArray⟩ := sourceRebuildEnterClock_intervalEntry storage run
  rintro ⟨cell,pre,read,array⟩
  have same : cell = newCell := Value.reference.inj (Option.some.inj (read.symm.trans newRead))
  subst newCell
  have equal := Option.some.inj (array.symm.trans newArray)
  simp at equal

theorem sourceRebuildEnterClock_otherPostAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time candidate stamp : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (different : candidate ≠ node)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalPostAt after.heap intervals candidate stamp ↔ SourceIntervalPostAt before.heap intervals candidate stamp := by
  have frame := sourceRebuildEnterClock_otherIntervalRead storage different run
  constructor
  · rintro ⟨cell,pre,read,array⟩
    have previous := frame.symm.trans read
    obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,_,_⟩ := shape candidate _ previous
    have same : cell = oldCell := Value.reference.inj reference
    subst oldCell
    have current := sourceRebuildEnterClock_arrayContents oldArray run
    have cellFrame := current.trans oldArray.symm
    exact ⟨cell,pre,previous,cellFrame.symm.trans array⟩
  · rintro ⟨cell,pre,read,array⟩
    exact ⟨cell,pre,frame.trans read,sourceRebuildEnterClock_arrayContents array run⟩

theorem sourceRebuildEnterClock_postInjective {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (unique : SourceIntervalPostInjective before.heap intervals)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalPostInjective after.heap intervals := by
  intro a b stamp left right
  by_cases leftNew : a = node
  · subst a
    exact False.elim (sourceRebuildEnterClock_noNodePost storage run left)
  · by_cases rightNew : b = node
    · subst b
      exact False.elim (sourceRebuildEnterClock_noNodePost storage run right)
    · exact unique a b stamp
        ((sourceRebuildEnterClock_otherPostAt_iff storage shape leftNew run).mp left)
        ((sourceRebuildEnterClock_otherPostAt_iff storage shape rightNew run).mp right)

theorem sourceRebuildPrepare_postInjective {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (unique : SourceIntervalPostInjective before.heap intervals)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalPostInjective after.heap intervals := by
  cases run with
  | fresh pending clock iterator =>
    have currentUnique := sourceRebuildEnterClock_postInjective storage shape unique clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceIntervalPostInjective_ofFrames currentUnique (fun _ _ => sourceRebuildAllocation_postAt_iff current allocate)
    | sorted mode source keys enumeration allocate =>
      exact sourceIntervalPostInjective_ofFrames currentUnique (fun _ _ => sourceRebuildAllocation_postAt_iff current allocate)
  | resume initialized => exact unique

theorem sourceRebuildDescend_postAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate stamp time : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceIntervalPostAt after.heap intervals candidate stamp ↔ SourceIntervalPostAt before.heap intervals candidate stamp := by
  have frame := sourceRebuildDescend_intervalDictionaryFrame storage run
  obtain ⟨clock⟩ := storage.core.clock
  apply postAt_frame frame
  intro node cell read
  obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,_,_⟩ := shape node _ read
  have same : cell = oldCell := Value.reference.inj reference
  subst oldCell
  obtain ⟨ownedCell,ownedReference,owned⟩ := clock.cellsOwned node _ read
  have same : cell = ownedCell := Value.reference.inj ownedReference
  subst ownedCell
  exact (sourceRebuildDescend_existingIntervalPayloadFrame storage stackOwned owned oldArray childField run).2.trans oldArray.symm

end LNF.Reducible.DfsD3
