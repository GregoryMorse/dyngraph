module

public import LNF.Reducible.SourceRebuildParentEntryOrdering
import LNF.Reducible.SourceRebuildPrepareTreeData
import LNF.Reducible.SourceRebuildScanConstructedKeys
public import LNF.Reducible.SourceTreeParentChildReverse

public section

/-! Actual exit, iterator and pop preserve entry observations and existing
parent ordering. Fresh-entry frontier and whole-loop propagation remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceIntervalEntryAt (heap : Heap) (intervals : Nat) (node start : Int) : Prop :=
  ∃ cell post, readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) ∧
    heap cell = some (.array [.integer start,post])

@[expose] def SourceParentEntryOrder (heap : Heap) (parents intervals : Nat) : Prop :=
  ∀ child parent childStart parentStart,
    readSubscript heap (.reference parents) (.integer child) = some (.integer parent) →
    SourceIntervalEntryAt heap intervals child childStart →
    SourceIntervalEntryAt heap intervals parent parentStart → parentStart < childStart

private theorem entryAt_frame {heap after : Heap} {intervals : Nat} {node start : Int}
    (dictionaryFrame : after intervals = heap intervals)
    (cellFrame : ∀ candidate cell,
      readSubscript heap (.reference intervals) (.integer candidate) = some (.reference cell) →
      after cell = heap cell) :
    SourceIntervalEntryAt after intervals node start ↔ SourceIntervalEntryAt heap intervals node start := by
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous : readSubscript heap (.reference intervals) (.integer node) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,post,previous,by simpa only [cellFrame node cell previous] using array⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame node cell read).trans array⟩

private theorem arraySet_entryStart {heap after : Heap} {receiver : Value} {cell : Nat}
    {start : Int} {post value : Value}
    (typed : heap cell = some (.array [.integer start,post]))
    (run : arraySet heap receiver 1 value = some after) :
    ∃ newPost, after cell = some (.array [.integer start,newPost]) := by
  have actual := run
  cases receiver <;> try simp [arraySet] at run
  rename_i target
  by_cases same : target = cell
  · subst target
    rw [arraySet_result typed actual]
    exact ⟨value,by simp [replaceObject]⟩
  · cases targetTyped : heap target <;> simp [targetTyped] at run
    rename_i object
    cases object <;> try simp at run
    rw [arraySet_result targetTyped actual]
    exact ⟨post,(replaceObject_other _ _ _ _ (Ne.symm same)).trans typed⟩

theorem sourceRebuildExitClock_entryAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  cases run with
  | @exit slotted afterHeap cell lookup slot reverseWrite =>
    have frame := timestampHeapRun_interval_frame clock (.write lookup slot reverseWrite)
    rw [← same] at frame
    have forward : ∀ cell oldStart post,
        readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) →
        before.heap cell = some (.array [.integer oldStart,post]) →
        ∃ newPost, afterHeap cell = some (.array [.integer oldStart,newPost]) := by
      intro cell oldStart post read typed
      obtain ⟨newPost,slotted⟩ := arraySet_entryStart typed slot
      exact ⟨newPost,(dictionaryWrite_array_frame slotted reverseWrite).trans slotted⟩
    constructor
    · rintro ⟨cell,post,read,array⟩
      have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
        by simpa only [readSubscript,frame] using read
      obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape candidate _ previous
      have equal : cell = oldCell := Value.reference.inj reference
      subst oldCell
      obtain ⟨newPost,current⟩ := forward cell oldStart _ previous oldArray
      have starts : oldStart = start := by
        have equal := Option.some.inj (current.symm.trans array)
        exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1
      subst oldStart
      exact ⟨cell,sourceIntervalPostValue oldPost,previous,oldArray⟩
    · rintro ⟨cell,post,read,array⟩
      obtain ⟨newPost,current⟩ := forward cell start post read array
      exact ⟨cell,newPost,by simpa only [readSubscript,frame] using read,current⟩

theorem sourceRebuildNext_entryAt_iff {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int} {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceIntervalEntryAt after intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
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
    apply entryAt_frame dictionaryFrame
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

theorem sourceRebuildPop_entryAt_iff {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceIntervalEntryAt after intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  apply entryAt_frame (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed)
  intro node cell read
  obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ read
  have equal : cell = address := Value.reference.inj reference
  subst address
  have different := storage_roles_separate before.owners cell stack (.intervalList node)
    privateStackRole cellOwned stackOwned (by simp [privateStackRole])
  exact callerArrayPop_addressFrame different run

theorem sourceParentEntryOrder_ofFrames {heap after : Heap} {parents intervals : Nat}
    (ordering : SourceParentEntryOrder heap parents intervals)
    (parentFrame : after parents = heap parents)
    (entryFrame : ∀ node start, SourceIntervalEntryAt after intervals node start ↔ SourceIntervalEntryAt heap intervals node start) :
    SourceParentEntryOrder after parents intervals := by
  intro child parent childStart parentStart read childEntry parentEntry
  exact ordering child parent childStart parentStart
    (by simpa only [readSubscript,parentFrame] using read)
    ((entryFrame child childStart).mp childEntry) ((entryFrame parent parentStart).mp parentEntry)

theorem sourceRebuildExitClock_parentEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph parents : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceParentEntryOrder after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have frame := (sourceRebuildExitClock_treeSetFrames storage run).1
  exact sourceParentEntryOrder_ofFrames ordering (frame parents .parentDictionary parentOwned rfl).1
    (fun _ _ => sourceRebuildExitClock_entryAt_iff storage shape run)

theorem sourceRebuildNext_parentEntryOrder {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceParentEntryOrder after parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have frame := (sourceRebuildNext_treeSetFrames owned run).1
  exact sourceParentEntryOrder_ofFrames ordering (frame parents .parentDictionary parentOwned rfl).1
    (fun _ _ => sourceRebuildNext_entryAt_iff storage owned run)

theorem sourceRebuildPop_parentEntryOrder {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph parents stack : Nat} {entries : Int → Option Value} {keys : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (parentTyped : before.heap parents = some (.dictionary entries keys))
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceParentEntryOrder after parents intervals := by
  exact sourceParentEntryOrder_ofFrames ordering
    (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ parentTyped)
    (fun _ _ => sourceRebuildPop_entryAt_iff storage stackOwned run)


theorem sourceRebuildEnterClock_otherEntryAt_iff {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (different : candidate ≠ node)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  have frame := sourceRebuildEnterClock_otherIntervalRead storage different run
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous := frame.symm.trans read
    obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape candidate _ previous
    have equal : cell = oldCell := Value.reference.inj reference
    subst oldCell
    have current := sourceRebuildEnterClock_arrayContents oldArray run
    have starts : oldStart = start := by
      have equal := Option.some.inj (current.symm.trans array)
      exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1
    subst oldStart
    exact ⟨cell,sourceIntervalPostValue oldPost,previous,oldArray⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,frame.trans read,sourceRebuildEnterClock_arrayContents array run⟩

theorem sourceRebuildEnterClock_parentEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph parents visited : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (noOutgoing : ∀ child, readSubscript before.heap (.reference parents) (.integer child) ≠ some (.integer node))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceParentEntryOrder after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  intro child parent childStart parentStart read childEntry parentEntry
  have previous : readSubscript before.heap (.reference parents) (.integer child) = some (.integer parent) :=
    by simpa only [readSubscript,parentFrame] using read
  have parentDifferent : parent ≠ node := by
    intro same
    subst parent
    exact noOutgoing child previous
  have previousParent := (sourceRebuildEnterClock_otherEntryAt_iff storage shape parentDifferent run).mp parentEntry
  by_cases same : child = node
  · subst child
    obtain ⟨cell,post,childRead,childArray⟩ := childEntry
    obtain ⟨newCell,newRead,newArray⟩ := sourceRebuildEnterClock_intervalEntry storage run
    have cells : cell = newCell := Value.reference.inj (Option.some.inj (childRead.symm.trans newRead))
    subst newCell
    have starts : childStart = time := by
      have equal := Option.some.inj (childArray.symm.trans newArray)
      exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1
    subst childStart
    obtain ⟨parentCell,parentPost,parentRead,parentArray⟩ := previousParent
    obtain ⟨oldCell,oldStart,oldPost,reference,oldArray,bound,postBound⟩ := shape parent _ parentRead
    have cells : parentCell = oldCell := Value.reference.inj reference
    subst oldCell
    have starts : oldStart = parentStart := by
      have equal := Option.some.inj (oldArray.symm.trans parentArray)
      exact Value.integer.inj (List.cons.inj (Object.array.inj equal)).1
    simpa only [starts] using bound
  · exact ordering child parent childStart parentStart previous
      ((sourceRebuildEnterClock_otherEntryAt_iff storage shape same run).mp childEntry) previousParent

theorem sourceRebuildEmptyChildRow_noOutgoing {heap : Heap} {parents : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {keys : List Int} {node : Int}
    (typed : heap parents = some (.dictionary parentData keys))
    (reverse : SnapshotParentChildReverse childData parentData)
    (empty : childData node = some []) :
    ∀ child, readSubscript heap (.reference parents) (.integer child) ≠ some (.integer node) := by
  intro child read
  have parentRead : parentData child = some (.integer node) := by
    simpa only [readSubscript,typed] using read
  obtain ⟨values,childRead,membership⟩ := reverse child node parentRead
  have equal : values = [] := Option.some.inj (childRead.symm.trans empty)
  simpa only [equal,List.not_mem_nil] using membership

private theorem entryAt_allocation {before after : OwnedHeap}
    {tree children intervals reverse graph allocated : Nat} {role : StorageRole} {object : Object}
    {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before allocated role object = some after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  apply entryAt_frame (allocateOwned_existingObjects run _ _ typed)
  intro node cell read
  obtain ⟨address,reference,owned⟩ := clock.cellsOwned node _ read
  have equal : cell = address := Value.reference.inj reference
  subst address
  obtain ⟨existing,typed⟩ := storage.core.live _ _ owned
  exact allocateOwned_existingObjects run _ _ typed

theorem sourceRebuildPrepare_parentEntryOrder {before after : OwnedHeap}
    {tree children intervals reverse graph parents allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ordering : SourceParentEntryOrder before.heap parents intervals)
    (noOutgoing : pre = .none → ∀ child,
      readSubscript before.heap (.reference parents) (.integer child) ≠ some (.integer node))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceParentEntryOrder after.heap parents intervals := by
  cases run with
  | fresh pending clock iterator =>
    have currentOrdering := sourceRebuildEnterClock_parentEntryOrder storage visitedOwned parentField shape ordering (noOutgoing pending) clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    have oldParentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have currentParentOwned := maintainedHistory_existingOwner storage oldParentOwned (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      have frame := ownedTreeFrame_allocation current.core.live allocate
      exact sourceParentEntryOrder_ofFrames currentOrdering
        (frame parents .parentDictionary currentParentOwned rfl).1
        (fun _ _ => entryAt_allocation current allocate)
    | sorted mode source keys enumeration allocate =>
      have frame := ownedTreeFrame_allocation current.core.live allocate
      exact sourceParentEntryOrder_ofFrames currentOrdering
        (frame parents .parentDictionary currentParentOwned rfl).1
        (fun _ _ => entryAt_allocation current allocate)
  | resume initialized => exact ordering

end LNF.Reducible.DfsD3
