module

public import LNF.Reducible.SourceNativeSetResizeStage

public section

/-! Successful resize body at the ACTUAL computed capacity: primitive live
target provenance, literal header staging, SAME old-slot/native clean rebuild,
and final stored/array matching. The old used field is fixed through every
partial insertion; matching is derived only at the end. The old source may be
the ordinary table or an actually saved stack copy. Free/allocator/GC/vendor
completion and complete graph/call histories remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetResizeTarget (allocations : List NativeWordBuffer) (object : Nat) : Nat → Nat → Prop where
  | small : NativeWordOwns allocations (nativeSetObjectBuffer object) → NativeSetResizeTarget allocations object (object + 64) 8
  | large (destination slots : Nat) : slots ≠ 8 → NativeWordOwns allocations (nativeSetObjectBuffer object) →
      NativeWordOwns allocations (nativeSetTableBuffer destination slots) →
      NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetObjectBuffer object) →
      NativeSetResizeTarget allocations object destination slots

theorem nativeSetResizeTarget_storage (allocations : List NativeWordBuffer) (object destination slots : Nat)
    (target : NativeSetResizeTarget allocations object destination slots) : NativeSetStorage allocations object destination slots := by
  cases target with
  | small owned => exact nativeSetStorage_small allocations object owned
  | large destination slots large owned tableOwned separate => exact nativeSetStorage_external allocations object destination slots owned tableOwned separate

theorem nativeSetResizeTarget_embedded (allocations : List NativeWordBuffer) (object destination slots : Nat)
    (target : NativeSetResizeTarget allocations object destination slots) (positive : 0 < slots) :
    decide (destination = object + 64) = decide (slots = 8) := by
  cases target with
  | small owned => simp
  | large destination slots large owned tableOwned separate =>
    have notSmall : destination ≠ object + 64 := by
      intro equal
      have objectMember : NativeWordMember (nativeSetObjectBuffer object) (object + 64) := nativeWordAddress_member _ 8 (by change 8 < 25; decide)
      have tableMember : NativeWordMember (nativeSetTableBuffer destination slots) destination := nativeWordAddress_member _ 0 (by change 0 < 2 * slots; omega)
      have atSmall : NativeWordMember (nativeSetTableBuffer destination slots) (object + 64) := by rw [← equal]; exact tableMember
      exact nativeWordBuffersDisjoint_member _ _ separate.symm _ objectMember atSmall
    simp [notSmall, large]

@[expose] def nativeSetResizeBodyState (minimum : Nat) (state : SourceSetStoredState V) (entries : List (PythonSetProbeEntry V)) : SourceSetStoredState V :=
  ⟨sourceSetArrayResizeState minimum entries, ⟨(pythonSetAllocationSize minimum).1, state.metadata.used, state.metadata.used⟩⟩

theorem nativeSetResizeCurrent_bounds (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (object original : Nat) (state : SourceSetStoredState V) (storage : NativeSetStorage allocations object original state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (positive : 0 < state.array.entries.length) :
    0 < original ∧ 0 < state.metadata.capacity ∧ state.metadata.capacity < 2 ^ 60 ∧
      state.metadata.used ≤ state.metadata.filled ∧ state.metadata.filled ≤ state.metadata.capacity ∧ state.metadata.filled < 2 ^ 63 := by
  have valid := nativeWordOwns_valid allocations allocationsValid _ storage.2.1
  have endBound := valid.2.2
  change original + 8 * (2 * state.array.entries.length) < 2 ^ 64 at endBound
  have powers : 2 ^ 64 = 16 * 2 ^ 60 := by decide
  have size : state.array.entries.length < 2 ^ 60 := by omega
  have usedFilled := sourceSetProbeKeys_le_filled state.array.entries
  have filledCapacity : (sourceSetProbeMetadata state.array.entries).filled ≤ state.array.entries.length := by
    simpa only [sourceSetProbeMetadata, List.length_map] using pythonSetFilledSlots_length (state.array.entries.map sourceSetProbeSlot)
  have wider : 2 ^ 60 < 2 ^ 63 := by decide
  rw [countMatch]
  exact ⟨valid.1, positive, size, usedFilled, filledCapacity, by omega⟩

theorem nativeSetResizeStage_old_words (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object source destination slots : Nat)
    (entries : List (PythonSetProbeEntry V)) (oldWords : NativeSetTableWords heap dummy objectValue source entries)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetTableBuffer source entries.length))
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) (nativeSetTableBuffer source entries.length)) :
    NativeSetTableWords (nativeSetResizeStage heap object destination slots) dummy objectValue source entries :=
  nativeSetTableWords_frame heap _ dummy objectValue source entries oldWords
    (nativeSetResizeStage_frame heap object destination slots _ tableSeparate headerSeparate)

theorem nativeSetResizeBody_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original source destination minimum : Nat) (signed : minimum < 2 ^ 63)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (currentStorage : NativeSetStorage allocations object original state.array.entries.length) (capacityPositive : 0 < state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (rebuild : ¬ ((pythonSetAllocationSize minimum).1 = 8 ∧ state.array.embedded = true ∧ state.metadata.filled = state.metadata.used))
    (sourceWords : NativeSetTableWords heap dummy objectValue source state.array.entries)
    (sourceOwned : NativeWordOwns allocations (nativeSetTableBuffer source state.array.entries.length))
    (target : NativeSetResizeTarget allocations object destination (pythonSetAllocationSize minimum).1)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1) (nativeSetTableBuffer source state.array.entries.length))
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) (nativeSetTableBuffer source state.array.entries.length)) :
    ∃ entries scans slots rounds finalHeap events,
      SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries entries scans slots rounds ∧
      NativeSetRehashMemoryRun allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) 0 state.array.entries
        (nativeSetResizeStage heap object destination (pythonSetAllocationSize minimum).1) finalHeap scans slots rounds ∧
      NativeOwnedMemoryRun allocations events heap finalHeap ∧
      NativeSetStoredWords finalHeap dummy objectValue object destination (nativeSetResizeBodyState minimum state entries) ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      scans = state.array.entries.length ∧
      rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
  have storage := nativeSetResizeTarget_storage allocations object destination _ target
  have currentBounds := nativeSetResizeCurrent_bounds allocations allocationsValid object original state currentStorage countMatch capacityPositive
  have destinationValid := nativeWordOwns_valid allocations allocationsValid _ storage.2.1
  have usedBound : state.metadata.used < 2 ^ 64 := heapValid _ _ represented.2.1
  have stageFields := nativeSetResizeStage_fields heap object destination _ state.metadata.filled state.metadata.used represented.1 represented.2.1 usedBound destinationValid storage.2.2
  have stageMemory := nativeSetResizeStage_owned allocations heap object destination _ state.metadata.filled state.metadata.used represented.1 represented.2.1 storage
  have stageValid := nativeOwnedMemoryRun_heap_valid allocations allocationsValid stageMemory heapValid
  have stageOld := nativeSetResizeStage_old_words heap dummy objectValue object source destination _ state.array.entries sourceWords tableSeparate headerSeparate
  have stageNew := nativeSetResizeStage_blank heap dummy objectValue object destination _ storage.2.2
  have power : (pythonSetAllocationSize minimum).1 = 2 ^ sourceSetResizeBits minimum := pythonSetAllocationSize_power minimum
  have capacity : (sourceSetResizeBlank minimum (V := V)).length = 2 ^ sourceSetResizeBits minimum := by
    simpa only [sourceSetResizeBlank, List.length_replicate] using power
  have fits := sourceSetResizeBits_signed minimum signed
  have requestArray : (sourceSetProbeMetadata state.array.entries).used ≤ minimum := by rw [← countMatch]; exact request
  have space : (sourceSetProbeKeys (sourceSetResizeBlank minimum (V := V))).length + (sourceSetProbeKeys state.array.entries).length <
      (sourceSetResizeBlank minimum (V := V)).length := by
    simp only [sourceSetResizeBlank, sourceSetProbeKeys_blank, List.length_nil, Nat.zero_add, List.length_replicate]
    exact Nat.lt_of_le_of_lt requestArray (pythonSetAllocationSize_bounds minimum).1
  obtain ⟨entries, scans, slots, rounds, kernel⟩ := sourceSetRehashRun_exists (sourceSetResizeBits minimum) (by omega) nativeSetHashWord64 nativeSetHashWord64_bound
    state.array.entries (sourceSetResizeBlank minimum) capacity (sourceSetProbeNoDummies_blank _) space
  have destinationOwned : NativeWordOwns allocations (nativeSetTableBuffer destination (2 ^ sourceSetResizeBits minimum)) := by rw [← power]; exact storage.2.1
  have newSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (2 ^ sourceSetResizeBits minimum)) (nativeSetTableBuffer source state.array.entries.length) := by
    rw [← power]; exact tableSeparate
  obtain ⟨finalHeap, native, finalWords⟩ := nativeSetRehashRun_lift allocations allocationsValid dummy dummyPositive dummyBound objectValue source state.array.entries.length
    destination (sourceSetResizeBits minimum) sourceOwned destinationOwned newSeparate kernel _ stageValid 0 (by omega)
      (by simpa only [nativeSetOldCursor, Nat.mul_zero, Nat.add_zero] using stageOld) capacity stageNew
  obtain ⟨loopEvents, loopMemory⟩ := nativeSetRehashMemoryRun_memory allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) native
  have headerFrame : ∀ field, field < 8 → finalHeap (object + 8 * field) =
      nativeSetResizeStage heap object destination (pythonSetAllocationSize minimum).1 (object + 8 * field) := by
    intro field inside
    exact nativeSetRehashMemoryRun_frame allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) native _
      (by rw [← power]; exact storage.2.2) _ (nativeWordAddress_member _ field inside)
  have counts := sourceSetRehashRun_metadata _ _ kernel capacity (sourceSetProbeNoDummies_blank _)
  have finalCounts : sourceSetProbeMetadata entries = (⟨(pythonSetAllocationSize minimum).1, state.metadata.used, state.metadata.used⟩ : PythonSetMetadata) := by
    rw [countMatch]
    simpa only [sourceSetResizeBlank, List.length_replicate, sourceSetProbeKeys_blank, List.length_nil, Nat.zero_add, sourceSetProbeMetadata] using counts
  have heapMatches : NativeSetStoredWords finalHeap dummy objectValue object destination (nativeSetResizeBodyState minimum state entries) := by
    refine ⟨(headerFrame 2 (by decide)).trans stageFields.1, (headerFrame 3 (by decide)).trans stageFields.2.1,
      (headerFrame 4 (by decide)).trans stageFields.2.2.1, (headerFrame 5 (by decide)).trans stageFields.2.2.2, finalWords, ?_⟩
    change decide ((pythonSetAllocationSize minimum).1 = 8) = decide (destination = object + 64)
    exact (nativeSetResizeTarget_embedded allocations object destination _ target (by rw [power]; exact Nat.two_pow_pos _)).symm
  have guard : ¬ ((pythonSetAllocationSize minimum).1 = 8 ∧ state.array.embedded = true ∧
      (sourceSetProbeMetadata state.array.entries).filled = (sourceSetProbeMetadata state.array.entries).used) := by
    rw [← countMatch]
    exact rebuild
  have resize := SourceSetResizeRun.rebuild guard kernel
  have keys := sourceSetResizeRun_keys minimum state.array.embedded nativeSetHashWord64 resize
  have costs := sourceSetRehashRun_cost _ (by omega) nativeSetHashWord64 nativeSetHashWord64_bound kernel capacity (sourceSetProbeNoDummies_blank _) space
  have nativeCosts : rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
    rw [countMatch]
    simpa only [sourceSetResizeBlank, List.length_replicate, sourceSetProbeMetadata] using costs
  exact ⟨entries, scans, slots, rounds, finalHeap, _, resize, native, nativeOwnedMemoryRun_append allocations stageMemory loopMemory, heapMatches,
    finalCounts.symm, keys, sourceSetRehashRun_scans _ _ kernel, nativeCosts.1, nativeCosts.2⟩

end LNF.Reducible
