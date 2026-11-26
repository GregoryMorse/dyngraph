module

public import LNF.Reducible.SourceNodeClockTailInverse

public section

/-! The exact interval dictionary/rows and reverse dictionary mutated by
    actual callers. Existing owned-region frames are specialized to those
    fields; graph and LNF effects derive protection from their real receivers. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def CallerClockPayloadRegion : StorageRole → Prop
  | .intervalDictionary | .reverseDictionary | .intervalList _ => True
  | _ => False

@[expose] def CallerClockPayloadFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after CallerClockPayloadRegion

theorem callerClockPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ CallerClockPayloadRegion role) :
    CallerClockPayloadFrame before ⟨after,before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

theorem callerClockPayloadFrame_allocate {before after : OwnedHeap} {cell : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before cell role object = some after) : CallerClockPayloadFrame before after :=
  fun address oldRole owned _ => allocateOwned_old_frame (location := address) (oldRole := oldRole) live owned run

theorem sourceGraphCellStore_clockPayloadFrame {before after : OwnedHeap} {dictionary cell : Nat} {node : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some graphDictionaryRole)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) : CallerClockPayloadFrame before after := by
  cases run with
  | store allocate assign =>
    have first := callerClockPayloadFrame_allocate live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType assign
    have second := callerClockPayloadFrame_role (dictionaryWrite_roleFrame typed current assign)
      (by simp [CallerClockPayloadRegion,graphDictionaryRole])
    exact storedRegionFrame_trans first second

theorem callerClockPayload_dictionaryDelete {before : OwnedHeap} {after : Heap} {dictionary : Nat} {node : Int}
    (owned : before.owners dictionary = some graphDictionaryRole)
    (run : dictionaryDelete before.heap (.reference dictionary) node = some after) : CallerClockPayloadFrame before ⟨after,before.owners⟩ := by
  obtain ⟨entries,order,typed⟩ := dictionaryDelete_beforeType run
  exact callerClockPayloadFrame_role (dictionaryDelete_roleFrame typed owned run)
    (by simp [CallerClockPayloadRegion,graphDictionaryRole])

theorem sourceLnfOutsideFrame_clockPayload {before after : OwnedHeap}
    (frame : SourceLnfOutsideFrame before after) : CallerClockPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp [CallerClockPayloadRegion] at member
  all_goals exact frame _ _ owned (by simp [SourceLnfOutsideRegion])

theorem callerClockPayload_intervals {before after : OwnedHeap} {intervals reverse : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (clock : TimestampStorage before.owners before.heap (.reference intervals) (.reference reverse))
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (frame : CallerClockPayloadFrame before after) : SnapshotDictionaryLists after.heap intervals data order := by
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have owned : before.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
  exact snapshotDictionaryLists_region view owned (by simp [CallerClockPayloadRegion])
    (timestampStorage_arrayRegistry clock view) (fun _ => by simp [CallerClockPayloadRegion]) frame

theorem callerClockPayload_reverse {before after : OwnedHeap} {intervals reverse : Nat}
    (clock : TimestampStorage before.owners before.heap (.reference intervals) (.reference reverse))
    (frame : CallerClockPayloadFrame before after) : after.heap reverse = before.heap reverse := by
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact (frame _ _ owned (by simp [CallerClockPayloadRegion])).1

end LNF.Reducible.DfsD3
