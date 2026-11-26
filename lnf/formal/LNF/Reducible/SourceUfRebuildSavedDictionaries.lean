module

public import LNF.Reducible.SourceUfFallbackFailure

public section

/-! Saved native dictionaries survive the actual DFS rebuild and failed sweep.
Array/cursor and saved-row contents are separate: generic maintained histories
permit private auxiliary writes and are not used as a protection certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem nodeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph cell address token : Nat} {node : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.heap address = before.heap address := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocatedStorage := maintainedStorage_allocate storage allocate
    have allocatedOwned := (allocateOwned_old_frame storage.core.live owned allocate).2.trans owned
    have first := allocateOwned_existingObjects allocate _ _ typed
    have childOwner := treeFieldRegistry_readOwner (role := .childDictionary) allocatedStorage.core.fields (by decide) childField
    have second := dictionaryWrite_other_owner_frame childOwner allocatedOwned (by simp) childAssign
    have childStorage := maintainedStorage_childStore storage (.store allocate childAssign)
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have third := dictionaryWrite_other_owner_frame parentOwner allocatedOwned (by simp) parentAssign
    exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
      (third.trans (second.trans (first.trans typed)))).trans (third.trans (second.trans first))

private theorem edgeCoreFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address token : Nat} {source target root : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) :
    after address = before.heap address := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
  | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have firstMutation := arrayRemove_mutation _ _ _ _ erase
    have secondMutation := arrayAppend_mutation _ _ _ _ append
    have first := arrayMutation_dictionary _ _ firstMutation _ _ _ typed
    have second := arrayMutation_dictionary _ _ secondMutation _ _ _ (first.trans typed)
    have current := maintainedStorage_array (maintainedStorage_array storage firstMutation) secondMutation
    obtain ⟨parent,reference,parentOwned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) dictionary parentRead
    rw [reference] at assign
    exact (dictionaryWrite_other_owner_frame parentOwned owned (by simp) assign).trans (second.trans first)

private theorem edgeFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address token : Nat} {source target root : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after address = before.heap address := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    exact edgeCoreFrame storage typed owned (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact edgeCoreFrame storage typed owned body

private theorem tupleFrame {before after : OwnedHeap} {stack address : Nat}
    {node : Int} {pre : Value} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceRebuildTuplePushRun stack node pre before after) : after.heap address = before.heap address := by
  cases run with
  | push allocate append =>
    have first := allocateOwned_existingObjects allocate _ _ typed
    exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)).trans first

private theorem descendFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack address token : Nat} {node child : Int} {pre : Value}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildDescendRun tree children stack node child pre before after) :
    after.heap address = before.heap address := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    have first := nodeFrame storage typed owned treeNode
    have nodes := sourceTreeAddNode_history storage treeNode
    have current := maintainedHistory_projection storage nodes
    have nextOwned := maintainedHistory_oldOwners storage nodes _ _ owned
    have second := edgeFrame current (first.trans typed) nextOwned treeEdge
    have third := tupleFrame (second.trans (first.trans typed)) parentPush
    exact (tupleFrame (third.trans (second.trans (first.trans typed))) childPush).trans
      (third.trans (second.trans first))

private theorem nextFrame {before : OwnedHeap} {after : Heap} {address : Nat}
    {mode : Option Nat} {pre : Value} {index : Nat} {next : Option Int}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceRebuildNextRun mode pre index before.heap next after) :
    after address = before.heap address := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_dictionary _ _ (arraySet_mutation advance) _ _ _ typed
  | nativeDone => rfl
  | sortedYield => rfl
  | sortedDone => rfl

private theorem reverseFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address token : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some (.privateStorage token))
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    after address = before.heap address := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have reverseOwned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact dictionaryWrite_other_owner_frame reverseOwned owned (by simp) run

private theorem enterFrame {before after : OwnedHeap}
    {tree children intervals reverse graph visited address token : Nat} {node time : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.heap address = before.heap address := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) visit
    have first : visitedHeap address = before.heap address := by
      rcases rebuildVisitedInsert_primitive visit with same | mutation
      · exact congrFun same address
      · exact setMutation_dictionary mutation typed
    have visitedStorage := maintainedHistory_projection storage visits
    have visitedOwned := maintainedHistory_oldOwners storage visits _ _ owned
    cases interval with
    | store allocate assign =>
      have allocated := maintainedStorage_allocate visitedStorage allocate
      have nextOwned := (allocateOwned_old_frame visitedStorage.core.live visitedOwned allocate).2.trans visitedOwned
      have second := allocateOwned_existingObjects allocate _ _ (first.trans typed)
      obtain ⟨clock⟩ := allocated.core.clock
      rw [clock.intervalReference] at assign
      have third := dictionaryWrite_other_owner_frame clock.intervalOwned nextOwned (by simp) assign
      have current := maintainedStorage_intervalStore visitedStorage (.store allocate (by simpa only [clock.intervalReference] using assign))
      have fourth := reverseFrame current nextOwned reverseWrite
      exact fourth.trans (third.trans (second.trans first))

private theorem exitFrame {before after : OwnedHeap}
    {tree children intervals reverse graph address token : Nat} {node time : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.heap address = before.heap address := by
  cases run with
  | exit lookup slot reverseWrite =>
    have mutation := arraySet_mutation slot
    have first := arrayMutation_dictionary _ _ mutation _ _ _ typed
    exact (reverseFrame (maintainedStorage_array storage mutation) owned reverseWrite).trans first

private theorem prepareFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited address token : Nat}
    {mode : Option Nat} {node time nextTime : Int} {pre prepared : Value}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited mode node time pre before prepared nextTime after) :
    after.heap address = before.heap address := by
  cases run with
  | resume => rfl
  | fresh pending clock iterator =>
    have first := enterFrame storage typed owned clock
    cases iterator with
    | native mode source allocate => exact (allocateOwned_existingObjects allocate _ _ (first.trans typed)).trans first
    | sorted mode source keyReads enumeration allocate => exact (allocateOwned_existingObjects allocate _ _ (first.trans typed)).trans first

private theorem scanFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited address token : Nat}
    {mode : Option Nat} {node time finalTime : Int} {pre : Value} {index : Nat}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited mode node time pre index before finalTime after) :
    after.heap address = before.heap address := by
  induction run with
  | skip next guard tail ih =>
    have first := nextFrame typed next
    have history := sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact (ih (maintainedHistory_projection storage history) (first.trans typed) owned).trans first
  | child next guard descend =>
    have first := nextFrame typed next
    have history := sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact (descendFrame (maintainedHistory_projection storage history) (first.trans typed) owned descend).trans first
  | exhausted next clock =>
    have first := nextFrame typed next
    have history := sourceRebuildNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    exact (exitFrame (maintainedHistory_projection storage history) (first.trans typed) owned clock).trans first

theorem sourceRebuildWhile_savedDictionaryFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited address token : Nat}
    {mode : Option Nat} {time finalTime : Int} {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage token))
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited mode time before finalTime after) :
    after.heap address = before.heap address ∧ after.owners address = some (.privateStorage token) := by
  constructor
  · induction run with
    | done => rfl
    | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
      have mutation := rebuildArrayPop_mutation pop
      have first := arrayMutation_dictionary _ _ mutation _ _ _ typed
      have poppedStorage := maintainedStorage_array storage mutation
      have second := prepareFrame poppedStorage (first.trans typed) owned prepare
      have prepares := sourceRebuildPrepare_history poppedStorage prepare
      have preparedStorage := maintainedHistory_projection poppedStorage prepares
      have preparedOwned := maintainedHistory_oldOwners poppedStorage prepares _ _ owned
      have third := scanFrame preparedStorage (second.trans (first.trans typed)) preparedOwned scan
      have scans := sourceRebuildScan_history preparedStorage scan
      have iteratedOwned := maintainedHistory_oldOwners preparedStorage scans _ _ preparedOwned
      exact (ih (maintainedHistory_projection preparedStorage scans)
        (third.trans (second.trans (first.trans typed))) iteratedOwned).trans (third.trans (second.trans first))
  · exact maintainedHistory_oldOwners storage (sourceRebuildWhile_history storage run) _ _ owned

end LNF.Reducible.DfsD3
