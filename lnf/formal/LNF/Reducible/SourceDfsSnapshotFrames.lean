module

public import LNF.Reducible.SourceDfsDeletionHistoryOuter

public section

/-! Literal snapshot copying writes only the fresh comprehension dictionary.
    EVERY object present before copying is preserved, including arbitrary
    aliases. Restore payload/identity and caller rejection are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem existingObjects_trans {before middle after : Heap}
    (first : ExistingObjectFrame before middle) (second : ExistingObjectFrame middle after) :
    ExistingObjectFrame before after := by
  intro address object typed
  exact (second address object ((first address object typed).trans typed)).trans (first address object typed)

theorem ownedArrayCopyStore_addressFrame {before after : OwnedHeap} {source : Value} {temporary cell address : Nat}
    {key : Int} {role : StorageRole} {object : Object}
    (typed : before.heap address = some object) (different : address ≠ temporary)
    (run : OwnedArrayCopyStoreRun before source (.reference temporary) key cell role after) :
    after.heap address = before.heap address := by
  cases run with
  | copy reference read allocate assign =>
    exact (dictionaryWrite_addressFrame assign different).trans (allocateOwned_existingObjects allocate _ _ typed)

theorem dictionaryListCopyLoop_addressFrame {before after : OwnedHeap} {source temporary address : Nat}
    {family : Int → StorageRole} {keys : List Int} {object : Object}
    (typed : before.heap address = some object) (different : address ≠ temporary)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | step item copy tail ih =>
    have first := ownedArrayCopyStore_addressFrame typed different copy
    exact (ih (first.trans typed)).trans first

theorem sourceListComprehension_existingFrame {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    (run : SourceListComprehensionRun source temporary family before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | build items allocate loop =>
    intro address object typed
    have separate : address ≠ temporary := by
      intro same
      rw [same, allocateOwned_fresh allocate] at typed
      cases typed
    have first := allocateOwned_existingObjects allocate address object typed
    exact (dictionaryListCopyLoop_addressFrame (first.trans typed) separate loop).trans first

inductive SourceSnapshotShallowDictionaryRun (source target : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | copy {entries : Int → Option Value} {order : List Int} {after : OwnedHeap}
      (read : before.heap source = some (.dictionary entries order))
      (allocate : allocateOwned before target (.privateStorage 30) (.dictionary entries order) = some after) :
      SourceSnapshotShallowDictionaryRun source target before after

theorem sourceSnapshotShallowDictionary_existingFrame {before after : OwnedHeap} {source target : Nat}
    (run : SourceSnapshotShallowDictionaryRun source target before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | copy read allocate => exact allocateOwned_existingObjects allocate

theorem sourceSnapshotShallowDictionary_contents {before after : OwnedHeap} {source target : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap source = some (.dictionary entries order))
    (run : SourceSnapshotShallowDictionaryRun source target before after) :
    after.heap target = some (.dictionary entries order) := by
  cases run with
  | copy read allocate =>
    have same := Option.some.inj (read.symm.trans typed)
    cases same
    exact (allocateOwned_new_role allocate).2

inductive SourceSnapshotListRun (source target : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | copy {values : List Value} {after : OwnedHeap}
      (read : before.heap source = some (.array values))
      (allocate : allocateOwned before target (.privateStorage 31) (.array values) = some after) :
      SourceSnapshotListRun source target before after

theorem sourceSnapshotList_existingFrame {before after : OwnedHeap} {source target : Nat}
    (run : SourceSnapshotListRun source target before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | copy read allocate => exact allocateOwned_existingObjects allocate

theorem sourceSnapshotList_contents {before after : OwnedHeap} {source target : Nat} {values : List Value}
    (typed : before.heap source = some (.array values)) (run : SourceSnapshotListRun source target before after) :
    after.heap target = some (.array values) ∧ target ≠ source := by
  cases run with
  | copy read allocate =>
    have same := Option.some.inj (read.symm.trans typed)
    cases same
    refine ⟨(allocateOwned_new_role allocate).2, ?_⟩
    intro equal
    rw [← equal, allocateOwned_fresh allocate] at read
    cases read

end LNF.Reducible.DfsD3
