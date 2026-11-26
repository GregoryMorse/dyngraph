module

public import LNF.Reducible.SourceNodeClockAddData

public section

/-! Actual last-node clock shift. Ordinary BEFORE reverse/root interval reads
    force the postorder alternative and derive the decrement/store. Source
    range control proves exactly one step, rather than assuming its output. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRemoveNodeRangeLoop_finished {intervals reverse : Nat} {limit index : Int} {before after : Heap}
    (finished : limit ≤ index) (run : SourceRemoveNodeRangeLoop intervals reverse limit index before after) : after = before := by
  cases run with
  | done => rfl
  | step continues head tail => omega

theorem nodeClock_removeRootPost_data {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {root low index : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (rootData : data root = some [.integer low,.integer index]) (differentLow : low ≠ index)
    (typed : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (event : reverseData index = some (.integer root)) (targetPresent : reverseData (index - 2) ≠ none)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) :
    SnapshotDictionaryLists after intervals (snapshotListDataSet data root [.integer low,.integer (index - 2)]) order ∧
    after reverse = some (.dictionary (fun key => if key = index - 2 then some (.integer root) else reverseData key) reverseOrder) := by
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    simpa [same] using clock.intervalOwned
  have reverseOwned : before.owners reverse = some .reverseDictionary := by
    have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    simpa [same] using clock.reverseOwned
  have different : intervals ≠ reverse := storage_roles_separate before.owners intervals reverse _ _ intervalOwned reverseOwned (by decide)
  obtain ⟨rootCell,rootRead,rootTyped⟩ := snapshotDictionaryLists_dataRead view rootData
  cases run with
  | @preorder node augmentedNode stamp cell augmentedCell value slotted afterHeap nodeRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have nodeEqual : node = root := by simpa [readSubscript,typed,event] using nodeRead.symm
    subst node
    have cellEqual : cell = .reference rootCell := Option.some.inj (lookup.symm.trans rootRead)
    rw [cellEqual] at guard
    have equal : low = index := by simpa [readSubscript,rootTyped] using guard
    exact False.elim (differentLow equal)
  | @postorder node augmentedNode preorder stamp cell augmentedCell value slotted afterHeap nodeRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have augmentedEqual : augmentedNode = root := by simpa [readSubscript,typed,event] using augmentedNodeRead.symm
    subst augmentedNode
    have cellEqual : augmentedCell = .reference rootCell := Option.some.inj (augmentedLookup.symm.trans rootRead)
    rw [cellEqual] at stampRead slot
    have stampEqual : stamp = index := by simpa [readSubscript,rootTyped] using stampRead.symm
    subst stamp
    have changed := nodeClock_slotData clock view rootData rootRead slot
    have reverseFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed
    have valueEqual : value = .integer root := by simpa [readSubscript,reverseFrame,typed,event] using rhs.symm
    subst value
    have reverseResult := dictionaryWrite_dictionary slotted after reverse reverseData reverseOrder (index - 2) (.integer root)
      (reverseFrame.trans typed) write
    simp only [targetPresent,ite_false] at reverseResult
    have finalView := snapshotDictionaryLists_otherWrite changed different write
    exact ⟨by simpa using finalView,reverseResult⟩

theorem nodeClock_lastRange_data {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {root low index : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (rootData : data root = some [.integer low,.integer index]) (differentLow : low ≠ index)
    (typed : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (event : reverseData index = some (.integer root)) (targetPresent : reverseData (index - 2) ≠ none)
    (run : SourceRemoveNodeRangeLoop intervals reverse (index + 1) index before.heap after) :
    SnapshotDictionaryLists after intervals (snapshotListDataSet data root [.integer low,.integer (index - 2)]) order ∧
    after reverse = some (.dictionary (fun key => if key = index - 2 then some (.integer root) else reverseData key) reverseOrder) := by
  cases run with
  | done heap finished => omega
  | step continues head tail =>
    have result := nodeClock_removeRootPost_data storage view rootData differentLow typed event targetPresent head
    have same := sourceRemoveNodeRangeLoop_finished (by omega) tail
    subst after
    exact result

end LNF.Reducible.DfsD3
