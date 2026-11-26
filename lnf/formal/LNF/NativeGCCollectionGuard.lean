module

public import LNF.NativeInt32Counter

public section

/-! Actual lazy collection guard reads current four-byte C int fields and
the eight-byte current exception pointer. The TRUE branch exposes collector
handoff; no collector effect is replaced by an empty run. Context/ABI binding
and global GC/list/callback proofs remain separate from this byte control body. -/

set_option autoImplicit false
namespace LNF

structure NativeGCControlAddresses where
  count : Nat
  threshold : Nat
  enabled : Nat
  collecting : Nat
  errorType : Nat

@[expose] def nativeGCControlAddresses (gcState errorType : Nat) : NativeGCControlAddresses :=
  ⟨gcState + 44, gcState + 40, gcState + 12, gcState + 200, errorType⟩

structure NativeGCControlValues where
  count : Nat
  threshold : Nat
  enabled : Nat
  collecting : Nat
  errorType : Nat

structure NativeGCControlFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) : Prop where
  count : NativeOwnedByteRead allocations heap addresses.count 4 values.count
  threshold : NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold
  enabled : NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled
  collecting : NativeOwnedByteRead allocations heap addresses.collecting 4 values.collecting
  errorType : NativeOwnedByteRead allocations heap addresses.errorType 8 values.errorType

@[expose] def nativeGCCollectionRequested (values : NativeGCControlValues) : Prop :=
  nativeSigned32Decode values.threshold < nativeSigned32Decode values.count ∧ values.enabled ≠ 0 ∧
    values.threshold ≠ 0 ∧ values.collecting = 0 ∧ values.errorType = 0

instance nativeGCCollectionRequestedDecidable (values : NativeGCControlValues) : Decidable (nativeGCCollectionRequested values) :=
  inferInstanceAs (Decidable (nativeSigned32Decode values.threshold < nativeSigned32Decode values.count ∧ values.enabled ≠ 0 ∧
    values.threshold ≠ 0 ∧ values.collecting = 0 ∧ values.errorType = 0))

def nativeGCCollectionComparisonEvents (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) : List NativeByteMemoryEvent :=
  [.read addresses.count 4 values.count, .read addresses.threshold 4 values.threshold]

inductive NativeGCCollectionGuardRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) : Bool → List NativeByteMemoryEvent → Prop where
  | below : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      ¬ nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeGCCollectionGuardRun allocations heap addresses values false (nativeGCCollectionComparisonEvents addresses values)
  | disabled : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled → values.enabled = 0 →
      NativeGCCollectionGuardRun allocations heap addresses values false
        (nativeGCCollectionComparisonEvents addresses values ++ [.read addresses.enabled 4 values.enabled])
  | zeroThreshold : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled → values.enabled ≠ 0 → values.threshold = 0 →
      NativeGCCollectionGuardRun allocations heap addresses values false
        (nativeGCCollectionComparisonEvents addresses values ++ [.read addresses.enabled 4 values.enabled, .read addresses.threshold 4 values.threshold])
  | collecting : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled → values.enabled ≠ 0 → values.threshold ≠ 0 →
      NativeOwnedByteRead allocations heap addresses.collecting 4 values.collecting → values.collecting ≠ 0 →
      NativeGCCollectionGuardRun allocations heap addresses values false
        (nativeGCCollectionComparisonEvents addresses values ++ [.read addresses.enabled 4 values.enabled, .read addresses.threshold 4 values.threshold,
          .read addresses.collecting 4 values.collecting])
  | error : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled → values.enabled ≠ 0 → values.threshold ≠ 0 →
      NativeOwnedByteRead allocations heap addresses.collecting 4 values.collecting → values.collecting = 0 →
      NativeOwnedByteRead allocations heap addresses.errorType 8 values.errorType → values.errorType ≠ 0 →
      NativeGCCollectionGuardRun allocations heap addresses values false
        (nativeGCCollectionComparisonEvents addresses values ++ [.read addresses.enabled 4 values.enabled, .read addresses.threshold 4 values.threshold,
          .read addresses.collecting 4 values.collecting, .read addresses.errorType 8 values.errorType])
  | collect : NativeOwnedByteRead allocations heap addresses.count 4 values.count →
      NativeOwnedByteRead allocations heap addresses.threshold 4 values.threshold →
      nativeSigned32Decode values.threshold < nativeSigned32Decode values.count →
      NativeOwnedByteRead allocations heap addresses.enabled 4 values.enabled → values.enabled ≠ 0 → values.threshold ≠ 0 →
      NativeOwnedByteRead allocations heap addresses.collecting 4 values.collecting → values.collecting = 0 →
      NativeOwnedByteRead allocations heap addresses.errorType 8 values.errorType → values.errorType = 0 →
      NativeGCCollectionGuardRun allocations heap addresses values true
        (nativeGCCollectionComparisonEvents addresses values ++ [.read addresses.enabled 4 values.enabled, .read addresses.threshold 4 values.threshold,
          .read addresses.collecting 4 values.collecting, .read addresses.errorType 8 values.errorType])

theorem nativeGCCollectionGuardRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (fields : NativeGCControlFields allocations heap addresses values) :
    ∃ collect events, NativeGCCollectionGuardRun allocations heap addresses values collect events := by
  by_cases above : nativeSigned32Decode values.threshold < nativeSigned32Decode values.count
  · by_cases enabled : values.enabled = 0
    · exact ⟨false, _, .disabled fields.count fields.threshold above fields.enabled enabled⟩
    · by_cases threshold : values.threshold = 0
      · exact ⟨false, _, .zeroThreshold fields.count fields.threshold above fields.enabled enabled threshold⟩
      · by_cases collecting : values.collecting = 0
        · by_cases error : values.errorType = 0
          · exact ⟨true, _, .collect fields.count fields.threshold above fields.enabled enabled threshold fields.collecting collecting fields.errorType error⟩
          · exact ⟨false, _, .error fields.count fields.threshold above fields.enabled enabled threshold fields.collecting collecting fields.errorType error⟩
        · exact ⟨false, _, .collecting fields.count fields.threshold above fields.enabled enabled threshold fields.collecting collecting⟩
  · exact ⟨false, _, .below fields.count fields.threshold above⟩

theorem nativeGCCollectionGuardRun_decision (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCCollectionGuardRun allocations heap addresses values collect events) :
    collect = true ↔ nativeGCCollectionRequested values := by
  cases run <;> simp_all [nativeGCCollectionRequested] <;> intro above <;> omega

theorem nativeGCCollectionGuardRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCCollectionGuardRun allocations heap addresses values collect events) :
    NativeOwnedByteRun allocations events heap heap ∧ 2 ≤ events.length ∧ events.length ≤ 6 := by
  cases run with
  | below countRead thresholdRead below => exact ⟨.next (.read countRead) (.next (.read thresholdRead) (.done _)), by simp [nativeGCCollectionComparisonEvents], by simp [nativeGCCollectionComparisonEvents]⟩
  | disabled countRead thresholdRead above enabledRead disabled =>
    exact ⟨.next (.read countRead) (.next (.read thresholdRead) (.next (.read enabledRead) (.done _))), by simp [nativeGCCollectionComparisonEvents], by simp [nativeGCCollectionComparisonEvents]⟩
  | zeroThreshold countRead thresholdRead above enabledRead enabled thresholdZero =>
    exact ⟨.next (.read countRead) (.next (.read thresholdRead) (.next (.read enabledRead) (.next (.read thresholdRead) (.done _)))), by simp [nativeGCCollectionComparisonEvents], by simp [nativeGCCollectionComparisonEvents]⟩
  | collecting countRead thresholdRead above enabledRead enabled thresholdNonzero collectingRead collecting =>
    exact ⟨.next (.read countRead) (.next (.read thresholdRead) (.next (.read enabledRead) (.next (.read thresholdRead) (.next (.read collectingRead) (.done _))))), by simp [nativeGCCollectionComparisonEvents], by simp [nativeGCCollectionComparisonEvents]⟩
  | error countRead thresholdRead above enabledRead enabled thresholdNonzero collectingRead notCollecting errorRead errorPresent
  | collect countRead thresholdRead above enabledRead enabled thresholdNonzero collectingRead notCollecting errorRead noError =>
    exact ⟨.next (.read countRead) (.next (.read thresholdRead) (.next (.read enabledRead) (.next (.read thresholdRead) (.next (.read collectingRead) (.next (.read errorRead) (.done _)))))), by simp [nativeGCCollectionComparisonEvents], by simp [nativeGCCollectionComparisonEvents]⟩

end LNF
