module

public import LNF.Reducible.SourceDfsTimestampHeapFrame

public section

/-! Ordinary source constructor provenance for the clock's owned storage.
    do_dfs creates TWO fresh dictionaries, then each dfs_int[x]=[t,None]
    creates a fresh list and stores its reference. add_node_dfs uses the same
    list-allocation/store semantics with [l,l+1]. Current representations are
    constructed from these operations; no correct after-storage is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def timestampStorage_afterAllocation {before allocated : OwnedHeap} {intervals reverse : Value}
    {address : Nat} {role : StorageRole} {object : Object} (live : StorageLive before)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : allocateOwned before address role object = some allocated) :
    TimestampStorage allocated.owners allocated.heap intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := (allocateOwned_old_frame live storage.intervalOwned run).2.trans storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (allocateOwned_old_frame live storage.intervalOwned run).1.trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := (allocateOwned_old_frame live storage.reverseOwned run).2.trans storage.reverseOwned
  cellsOwned := by
    intro node cell read
    have lookupFrame : readSubscript allocated.heap intervals (.integer node) =
        readSubscript before.heap intervals (.integer node) := by
      have frame := (allocateOwned_old_frame live storage.intervalOwned run).1
      simp only [storage.intervalReference, readSubscript, frame]
    rw [lookupFrame] at read
    obtain ⟨cellAddress, equal, owned⟩ := storage.cellsOwned node cell read
    exact ⟨cellAddress, equal, (allocateOwned_old_frame live owned run).2.trans owned⟩

@[expose] def timestampStorage_afterCellStore {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} {node : Int} {address : Nat}
    (storage : TimestampStorage owners heap intervals reverse)
    (owned : owners address = some (.intervalList node))
    (run : dictionaryWrite heap intervals node (.reference address) = some after) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := fun key => if key = node then some (.reference address) else storage.intervalEntries key
  intervalOrder := if storage.intervalEntries node = none then storage.intervalOrder ++ [node] else storage.intervalOrder
  intervalHeap := by
    rw [storage.intervalReference] at run
    exact dictionaryWrite_dictionary _ _ _ _ _ _ _ storage.intervalHeap run
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro key cell read
    have write := run
    rw [storage.intervalReference] at write
    have afterRead := dictionaryWrite_dictionary _ _ _ _ _ _ _ storage.intervalHeap write
    have lookup : (if key = node then some (.reference address) else storage.intervalEntries key) = some cell := by
      simpa only [storage.intervalReference, readSubscript, afterRead] using read
    by_cases same : key = node
    · have cellEqual : .reference address = cell := by simpa [same] using lookup
      exact ⟨address, cellEqual.symm, by simpa [same] using owned⟩
    · have oldRead : readSubscript heap intervals (.integer key) = some cell := by
        simpa [storage.intervalReference, readSubscript, storage.intervalHeap, same] using lookup
      exact storage.cellsOwned key cell oldRead

theorem ownedIntervalStore_storage {before after : OwnedHeap} {intervals reverse : Value}
    {node : Int} {address : Nat} {values : List Value} (live : StorageLive before)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : OwnedArrayStoreRun before intervals node address (.intervalList node) values after) :
    Nonempty (TimestampStorage after.owners after.heap intervals reverse) := by
  cases run with
  | store allocate assign =>
    let allocatedStorage := timestampStorage_afterAllocation live storage allocate
    exact ⟨timestampStorage_afterCellStore allocatedStorage (allocateOwned_new_role allocate).1 assign⟩

inductive EmptyClockConstructionRun (before : OwnedHeap) (intervalAddress reverseAddress : Nat) :
    OwnedHeap → Prop where
  | dictionaries {middle after : OwnedHeap}
      (interval : allocateOwned before intervalAddress .intervalDictionary (.dictionary (fun _ => none) []) = some middle)
      (reverse : allocateOwned middle reverseAddress .reverseDictionary (.dictionary (fun _ => none) []) = some after) :
      EmptyClockConstructionRun before intervalAddress reverseAddress after

theorem emptyClockConstruction_storage {before after : OwnedHeap} {intervalAddress reverseAddress : Nat}
    (live : StorageLive before)
    (run : EmptyClockConstructionRun before intervalAddress reverseAddress after) :
    Nonempty (TimestampStorage after.owners after.heap (.reference intervalAddress) (.reference reverseAddress)) := by
  cases run with
  | dictionaries interval reverse =>
    have middleLive := allocateOwned_live live interval
    have intervalOwned := (allocateOwned_new_role interval).1
    have intervalHeap := (allocateOwned_new_role interval).2
    have keep := allocateOwned_old_frame middleLive intervalOwned reverse
    refine ⟨{ intervalAddress := intervalAddress
              intervalReference := rfl
              intervalOwned := keep.2.trans intervalOwned
              intervalEntries := fun _ => none
              intervalOrder := []
              intervalHeap := keep.1.trans intervalHeap
              reverseAddress := reverseAddress
              reverseReference := rfl
              reverseOwned := (allocateOwned_new_role reverse).1
              cellsOwned := ?_ }⟩
    intro node cell read
    have empty := keep.1.trans intervalHeap
    simp [readSubscript, empty] at read

inductive IntervalCellConstructionRun (intervals : Value) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : IntervalCellConstructionRun intervals state state
  | store {before middle after : OwnedHeap} {node : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before intervals node address (.intervalList node) values middle)
      (tail : IntervalCellConstructionRun intervals middle after) :
      IntervalCellConstructionRun intervals before after

theorem intervalCellConstruction_storage {before after : OwnedHeap} {intervals reverse : Value}
    (live : StorageLive before) (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : IntervalCellConstructionRun intervals before after) :
    Nonempty (TimestampStorage after.owners after.heap intervals reverse) := by
  induction run with
  | done => exact ⟨storage⟩
  | store head tail ih =>
    obtain ⟨middleStorage⟩ := ownedIntervalStore_storage live storage head
    exact ih (ownedArrayStore_live live head) middleStorage

/- This starts with no ownership certificates. All interval/reverse ownership
   and fresh list roles are outputs of the literal normal allocation/store trace.
   The caller's FULL interleaved Tree construction/history remains separate. -/
theorem sourceClockConstruction_storage {heap : Heap} {middle after : OwnedHeap}
    {intervalAddress reverseAddress : Nat}
    (empty : EmptyClockConstructionRun (unownedHeap heap) intervalAddress reverseAddress middle)
    (cells : IntervalCellConstructionRun (.reference intervalAddress) middle after) :
    Nonempty (TimestampStorage after.owners after.heap (.reference intervalAddress) (.reference reverseAddress)) := by
  have initialLive := storageLive_unowned heap
  obtain ⟨storage⟩ := emptyClockConstruction_storage initialLive empty
  have middleLive : StorageLive middle := by
    cases empty with
    | dictionaries interval reverse => exact allocateOwned_live (allocateOwned_live initialLive interval) reverse
  exact intervalCellConstruction_storage middleLive storage cells

end LNF.Reducible.DfsD3
