module

public import LNF.NativeGCCollectionGuard

public section

/-! SAME four-byte generation count increment precedes lazy current-byte
collection tests. Other control fields/word clients are framed from physical
range separation. TRUE exposes required collector handoff; no completed
collector/header/GC_New or global count history is assumed or certified. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeGCCountSeparated (addresses : NativeGCControlAddresses) : Prop :=
  NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨addresses.threshold, 4⟩ ∧
    NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨addresses.enabled, 4⟩ ∧
    NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨addresses.collecting, 4⟩ ∧
    NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨addresses.errorType, 8⟩

theorem nativeGCControlAddresses_count_separated (gcState errorType : Nat)
    (errorSeparate : NativeByteBuffersDisjoint ⟨gcState + 44, 4⟩ ⟨errorType, 8⟩) :
    NativeGCCountSeparated (nativeGCControlAddresses gcState errorType) := by
  refine ⟨Or.inr ?_, Or.inr ?_, Or.inl ?_, errorSeparate⟩ <;>
    change _ ≤ _ <;> simp only [nativeGCControlAddresses] <;> omega

theorem nativeGCControlFields_increment (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (fields : NativeGCControlFields allocations heap addresses values)
    (separate : NativeGCCountSeparated addresses) (bounded : values.count + 1 < 2 ^ 31) :
    NativeGCControlFields allocations (nativeByteStoreLE heap addresses.count 4 (values.count + 1)) addresses { values with count := values.count + 1 } := by
  have increment := nativeInt32IncrementRun_exists allocations heap addresses.count values.count fields.count.owned fields.count.observed bounded
  exact ⟨⟨fields.count.owned, (nativeInt32IncrementRun_result allocations heap addresses.count values.count increment).1⟩,
    nativeOwnedByteRead_storeLE_frame allocations heap addresses.count 4 (values.count + 1) _ _ _ fields.threshold separate.1,
    nativeOwnedByteRead_storeLE_frame allocations heap addresses.count 4 (values.count + 1) _ _ _ fields.enabled separate.2.1,
    nativeOwnedByteRead_storeLE_frame allocations heap addresses.count 4 (values.count + 1) _ _ _ fields.collecting separate.2.2.1,
    nativeOwnedByteRead_storeLE_frame allocations heap addresses.count 4 (values.count + 1) _ _ _ fields.errorType separate.2.2.2⟩

inductive NativeGCAllocationControlRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) :
    Bool → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | checked {after : NativeByteHeap} {incrementEvents guardEvents : List NativeByteMemoryEvent} {collect : Bool} :
      NativeInt32IncrementRun allocations heap addresses.count values.count after incrementEvents →
      NativeGCCollectionGuardRun allocations after addresses { values with count := values.count + 1 } collect guardEvents →
      NativeGCAllocationControlRun allocations heap addresses values collect after (incrementEvents ++ guardEvents)

theorem nativeGCAllocationControlRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (fields : NativeGCControlFields allocations heap addresses values)
    (separate : NativeGCCountSeparated addresses) (bounded : values.count + 1 < 2 ^ 31) :
    ∃ collect after events, NativeGCAllocationControlRun allocations heap addresses values collect after events := by
  have increment := nativeInt32IncrementRun_exists allocations heap addresses.count values.count fields.count.owned fields.count.observed bounded
  have updated := nativeGCControlFields_increment allocations heap addresses values fields separate bounded
  obtain ⟨collect, events, guard⟩ := nativeGCCollectionGuardRun_exists allocations _ addresses _ updated
  exact ⟨collect, _, _, .checked increment guard⟩

theorem nativeGCAllocationControlRun_decision (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCAllocationControlRun allocations heap addresses values collect after events) :
    (collect = true ↔ nativeGCCollectionRequested { values with count := values.count + 1 }) ∧
      nativeByteLoadLE after addresses.count 4 = some (values.count + 1) ∧ 4 ≤ events.length ∧ events.length ≤ 8 := by
  cases run with
  | checked increment guard =>
    have first := nativeInt32IncrementRun_memory allocations heap addresses.count values.count increment
    have last := nativeGCCollectionGuardRun_memory allocations _ addresses _ guard
    exact ⟨nativeGCCollectionGuardRun_decision allocations _ addresses _ guard,
      (nativeInt32IncrementRun_result allocations heap addresses.count values.count increment).1,
      by simp only [List.length_append]; omega, by simp only [List.length_append]; omega⟩

theorem nativeGCAllocationControlRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCAllocationControlRun allocations heap addresses values collect after events) :
    NativeOwnedByteRun allocations events heap after := by
  cases run with
  | checked increment guard =>
    have first := (nativeInt32IncrementRun_memory allocations heap addresses.count values.count increment).1
    have last := (nativeGCCollectionGuardRun_memory allocations _ addresses _ guard).1
    exact nativeOwnedByteRun_append allocations first last

theorem nativeGCAllocationControlRun_word_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCAllocationControlRun allocations heap addresses values collect after events)
    (kept : NativeWordBuffer) (separate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨kept.base, 8 * kept.words⟩)
    (word : Nat) (member : NativeWordMember kept word) : nativeByteWordHeap after word = nativeByteWordHeap heap word := by
  cases run with
  | checked increment guard => exact nativeInt32IncrementRun_word_frame allocations heap addresses.count values.count increment kept separate word member

end LNF
