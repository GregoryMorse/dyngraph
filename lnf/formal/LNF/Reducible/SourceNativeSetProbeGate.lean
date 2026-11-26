module

public import LNF.Reducible.SourceNativeSetCompareControl

public section

/-! Literal single-entry hash/NULL/matching-hash reads before identity/type
selection. Repeated source hash/key expressions are retained. Reads stay on
SAME current heap; no equality callback is supplied by this gate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u

inductive NativeSetProbeEntryGate where
  | unused
  | next
  | inspect

@[expose] def nativeSetProbeEntryGate (cached pointer queryHash : Nat) : NativeSetProbeEntryGate :=
  if cached = 0 ∧ pointer = 0 then .unused else if cached = queryHash then .inspect else .next

@[expose] def nativeSetProbeEntryPointer (cached pointer queryHash : Nat) : Option Nat :=
  if cached = queryHash ∧ ¬ (cached = 0 ∧ pointer = 0) then some pointer else none

inductive NativeSetProbeEntryGateRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (table slots index queryHash : Nat) :
    NativeSetProbeEntryGate → Option Nat → List NativeOwnedMemoryEvent → Prop where
  | unused : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) 0 →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .unused none
        [.read (nativeSetTableBuffer table slots) (2 * index + 1) 0, .read (nativeSetTableBuffer table slots) (2 * index) 0]
  | missNonzero (cached : Nat) : cached ≠ 0 → cached ≠ queryHash →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) cached →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .next none
        [.read (nativeSetTableBuffer table slots) (2 * index + 1) cached, .read (nativeSetTableBuffer table slots) (2 * index + 1) cached]
  | missZero (pointer : Nat) : pointer ≠ 0 → queryHash ≠ 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .next none
        [.read (nativeSetTableBuffer table slots) (2 * index + 1) 0, .read (nativeSetTableBuffer table slots) (2 * index) pointer,
          .read (nativeSetTableBuffer table slots) (2 * index + 1) 0]
  | matchNonzero (pointer : Nat) : queryHash ≠ 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) queryHash →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer)
        [.read (nativeSetTableBuffer table slots) (2 * index + 1) queryHash, .read (nativeSetTableBuffer table slots) (2 * index + 1) queryHash,
          .read (nativeSetTableBuffer table slots) (2 * index) pointer]
  | matchZero (pointer : Nat) : pointer ≠ 0 → queryHash = 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) 0 →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer)
        [.read (nativeSetTableBuffer table slots) (2 * index + 1) 0, .read (nativeSetTableBuffer table slots) (2 * index) pointer,
          .read (nativeSetTableBuffer table slots) (2 * index + 1) 0, .read (nativeSetTableBuffer table slots) (2 * index) pointer]

theorem nativeSetProbeEntryGateRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (table slots index queryHash cached pointer : Nat)
    (hashRead : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) cached)
    (keyRead : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer) :
    ∃ events, NativeSetProbeEntryGateRun allocations heap table slots index queryHash (nativeSetProbeEntryGate cached pointer queryHash)
      (nativeSetProbeEntryPointer cached pointer queryHash) events := by
  by_cases zero : cached = 0
  · subst cached
    by_cases empty : pointer = 0
    · subst pointer; exact ⟨_, by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer] using NativeSetProbeEntryGateRun.unused hashRead keyRead⟩
    · by_cases matchHash : queryHash = 0
      · exact ⟨_, by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, empty, matchHash] using NativeSetProbeEntryGateRun.matchZero pointer empty matchHash hashRead keyRead⟩
      · exact ⟨_, by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, empty, matchHash, Ne.symm matchHash] using NativeSetProbeEntryGateRun.missZero pointer empty matchHash hashRead keyRead⟩
  · by_cases matchHash : cached = queryHash
    · subst cached; exact ⟨_, by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, zero] using NativeSetProbeEntryGateRun.matchNonzero pointer zero hashRead keyRead⟩
    · exact ⟨_, by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, zero, matchHash] using NativeSetProbeEntryGateRun.missNonzero cached zero matchHash hashRead⟩

theorem nativeSetProbeEntryGateRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (table slots index queryHash : Nat)
    {gate : NativeSetProbeEntryGate} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryGateRun allocations heap table slots index queryHash gate pointer events) :
    NativeOwnedMemoryRun allocations events heap heap ∧ events.length ≤ 4 := by
  cases run with
  | unused hashRead keyRead => exact ⟨.next (.read hashRead) (.next (.read keyRead) (.done heap)), by simp⟩
  | missNonzero cached nonzero different hashRead => exact ⟨.next (.read hashRead) (.next (.read hashRead) (.done heap)), by simp⟩
  | missZero pointer nonzero different hashRead keyRead => exact ⟨.next (.read hashRead) (.next (.read keyRead) (.next (.read hashRead) (.done heap))), by simp⟩
  | matchNonzero pointer nonzero hashRead keyRead => exact ⟨.next (.read hashRead) (.next (.read hashRead) (.next (.read keyRead) (.done heap))), by simp⟩
  | matchZero pointer nonzero zero hashRead keyRead => exact ⟨.next (.read hashRead) (.next (.read keyRead) (.next (.read hashRead) (.next (.read keyRead) (.done heap)))), by simp⟩

theorem nativeSetProbeEntryGateRun_inspect_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (table slots index queryHash pointer : Nat)
    {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer) events) :
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) queryHash ∧
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer := by
  cases run with
  | matchNonzero pointer nonzero hashRead keyRead => exact ⟨hashRead, keyRead⟩
  | matchZero pointer nonzero zero hashRead keyRead => rw [zero]; exact ⟨hashRead, keyRead⟩


theorem nativeSetProbeEntry_matching_not_dummy {V : Type u} (dummy : Nat) (objectValue : Nat → V) (entry : PythonSetProbeEntry V)
    (valid : NativeSetEntryValid dummy objectValue entry) (queryHash : Nat) (queryValid : queryHash ≠ 2 ^ 64 - 1)
    (matching : (nativeSetEntryWords dummy entry).2 = queryHash)
    (nonempty : ¬ ((nativeSetEntryWords dummy entry).2 = 0 ∧ (nativeSetEntryWords dummy entry).1 = 0)) :
    (nativeSetEntryWords dummy entry).1 ≠ dummy := by
  cases entry with
  | empty => exact False.elim (nonempty ⟨rfl, rfl⟩)
  | dummy => exact False.elim (queryValid matching.symm)
  | active key pointer cached => exact valid.2.2.1

end LNF.Reducible
