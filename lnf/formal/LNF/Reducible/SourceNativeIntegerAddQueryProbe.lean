module

public import LNF.Reducible.SourceNativeIntegerAddQueryFrame
public import LNF.Reducible.SourceNativePinnedIntegerAddProbe

public section

/-! SAME actual query pre-INCREF constructs the acquired byte heap and its
complete normal integer add probe. The query count is retained at probe exit;
existing-key return performs its actual DECREF and restores original bytes.
Only ordinary initial fields/count/geometry construct the episodes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerAddHeldHeap (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (count : Nat) : NativeByteHeap :=
  nativeByteStoreLE heap p.queryPointer 8 (count + 1)

inductive NativeIntegerAddQueryProbeRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (count : Nat) : Nat × Bool → List Nat → Nat → Nat → List NativeAtomicByteEvent → Prop where
  | acquired {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
      {acquireEvents : List NativeByteMemoryEvent} {events : List NativeAtomicByteEvent} :
      0 < count → NativeByteCountRun allocations heap p.queryPointer 8 true count (nativeIntegerAddHeldHeap heap p count) acquireEvents →
      NativePinnedIntegerAddProbeRun allocations (nativeIntegerAddHeldHeap heap p count) p entries answer positions rounds comparisons events →
      NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons (acquireEvents.map nativeAtomicScalarEvent ++ events)

theorem nativeIntegerAddQueryProbeRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (count : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events) :
    NativeAtomicByteRun allocations heap events allocations (nativeIntegerAddHeldHeap heap p count) ∧
      events.length ≤ 3 + rounds + nativeIntegerProbePositionsWeight p entries positions := by
  cases run with
  | acquired positive acquire probe =>
    have first := nativeByteCountRun_memory allocations heap p.queryPointer 8 acquire
    have second := nativePinnedIntegerAddProbeRun_memory allocations valid (nativeIntegerAddHeldHeap heap p count) p entries probe
    exact ⟨nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations first.1) second.1, by simp only [List.length_append, List.length_map]; omega⟩

theorem nativeIntegerAddQueryProbeRun_retained_count (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (count : Nat) {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events) :
    nativeByteLoadLE (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 = some (count + 1) ∧ count + 1 < 2 ^ 63 := by
  cases run with
  | acquired positive acquire probe => simpa only [nativeByteCountResult, ite_true] using nativeByteCountRun_result allocations heap p.queryPointer 8 acquire

theorem nativeIntegerAddQueryProbeRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (count : Nat) (queryFields : NativeLongFields allocations heap p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
      (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons := by
  cases run with
  | acquired positive acquire probe =>
    have decoded := nativeLongDecodedValue_store_frame allocations heap p.queryPointer _ _ queryFields p.queryPointer 8 (count + 1) (Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega))
    have source := nativePinnedIntegerAddProbeRun_spec allocations (nativeIntegerAddHeldHeap heap p count) p entries probe
    rw [nativeIntegerAddHeldHeap, decoded.2] at source
    exact source

theorem nativeIntegerAddQueryProbeRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (geometry : NativeIntegerAddQueryGeometry p entries)
    (signed : p.tableBits ≤ 63) (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events ∧
      NativeAtomicByteRun allocations heap events allocations (nativeIntegerAddHeldHeap heap p count) ∧
      events.length ≤ 3 + rounds + nativeIntegerProbePositionsWeight p entries positions ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length := by
  have read := nativeOwnedWordRead_byte allocations valid heap _ _ _ queryRead
  have acquire := NativeByteCountRun.increase count (Or.inr rfl) read bounded
  have first := nativeByteCountRun_memory allocations heap p.queryPointer 8 acquire
  have heldValid := nativeOwnedByteRun_valid allocations first.1 heapValid
  have current := nativeIntegerQuery_table_frame allocations valid heap p entries fields geometry (count + 1) queryRead.owned
  obtain ⟨answer, positions, rounds, comparisons, events, probe, memory, payloadBound, bounds⟩ := nativePinnedIntegerAddProbeRun_exists allocations valid (nativeIntegerAddHeldHeap heap p count) heldValid p entries current signed space
  have actual := NativeIntegerAddQueryProbeRun.acquired positive acquire probe
  have composed := nativeIntegerAddQueryProbeRun_memory allocations valid heap p entries count actual
  exact ⟨answer, positions, rounds, comparisons, _, actual, composed.1, composed.2, bounds.1, bounds.2.1, bounds.2.2.1⟩

theorem nativeIntegerAddQueryProbeRun_existing_return (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (count : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events) (found : answer.2 = true) :
    ∃ suffix, NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix ∧
      NativeAtomicByteRun allocations heap (events ++ suffix.map nativeAtomicScalarEvent) allocations heap ∧
      (events ++ suffix.map nativeAtomicScalarEvent).length ≤ 5 + rounds + nativeIntegerProbePositionsWeight p entries positions := by
  have memory := nativeIntegerAddQueryProbeRun_memory allocations valid heap p entries count run
  cases run with
  | acquired positive acquire probe =>
    have result := nativeByteCountRun_result allocations heap p.queryPointer 8 acquire
    simp only [nativeByteCountResult, ite_true] at result
    have originalRead : NativeOwnedByteRead allocations heap p.queryPointer 8 count := by cases acquire with | increase count allowed read => exact read
    have heldRead : NativeOwnedByteRead allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 (count + 1) := ⟨originalRead.owned, result.1⟩
    have release := NativeByteCountRun.decrease (count + 1) (Or.inr rfl) heldRead (by omega) result.2
    have restored : nativeByteStoreLE (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 count = heap := by
      rw [nativeIntegerAddHeldHeap, nativeByteStoreLE_overwrite heap p.queryPointer 8 (count + 1) count,
        nativeByteStoreLE_restores_count heap heapValid p.queryPointer 8 count (Or.inr rfl) originalRead.observed]
    simp only [Nat.add_sub_cancel] at release
    rw [restored] at release
    have suffix := nativeByteCountRun_memory allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 release
    exact ⟨_, release, nativeAtomicByteRun_append memory.1 (nativeOwnedByteRun_atomic allocations suffix.1), by
      simp only [List.length_append, List.length_map] at *; omega⟩

end LNF.Reducible
