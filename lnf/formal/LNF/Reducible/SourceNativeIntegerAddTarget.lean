module

public import LNF.Reducible.SourceNativeIntegerAddProbe

public section

/-! The derived add target selects dummy reuse or virgin insertion. Dummy
reuse increases used, retains fill and skips resize; its current owned read,
used store and key/hash stores have a four-event byte/word payload. These
compose with the actual normal add probe. Outer query ownership and the
complete existing/virgin-resize/global binding remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerAddDummy_keys (entries : List (PythonSetProbeEntry Int)) (index : Nat)
    (inside : index < entries.length) (dummy : sourceSetProbeArray entries index = .dummy)
    (query : Int) (identity : Nat) (hash : Int) :
    (sourceSetProbeKeys (sourceSetProbeWrite entries index (.active query identity hash))).Perm
      (query :: sourceSetProbeKeys entries) := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [dummy] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeKeys_append, sourceSetProbeKeys_active, sourceSetProbeKeys_dummy]
  exact List.perm_middle

theorem nativeIntegerAddDummy_counts (entries : List (PythonSetProbeEntry Int)) (index : Nat)
    (inside : index < entries.length) (dummy : sourceSetProbeArray entries index = .dummy)
    (query : Int) (identity : Nat) (hash : Int) :
    sourceSetProbeMetadata (sourceSetProbeWrite entries index (.active query identity hash)) =
      ⟨entries.length, (sourceSetProbeMetadata entries).used + 1, (sourceSetProbeMetadata entries).filled⟩ := by
  obtain ⟨before, after, split, length⟩ := sourceSetProbeArray_split entries index inside
  rw [dummy] at split
  rw [← length, split, sourceSetProbeWrite_split]
  simp only [sourceSetProbeMetadata, List.length_append, List.length_cons]
  congr 1
  · simp only [sourceSetProbeKeys_append, sourceSetProbeKeys_active,
      sourceSetProbeKeys_dummy, List.length_append, List.length_cons]
    omega
  · simp only [List.map_append, List.map_cons, sourceSetProbeSlot,
      pythonSetFilledSlots_append, pythonSetFilledSlots]

@[expose] def nativeIntegerAddSlots (entries : List (PythonSetProbeEntry Int)) (query : Int) (identity : Nat) (hash : Int)
    (answer : Nat × Bool) (free : Option Nat) : List (PythonSetProbeEntry Int) :=
  if answer.2 then entries else sourceSetProbeWrite entries (nativeIntegerAddTarget answer free) (.active query identity hash)

theorem nativeIntegerAddSlots_existing (entries : List (PythonSetProbeEntry Int)) (query : Int) (identity : Nat) (hash : Int)
    (answer : Nat × Bool) (free : Option Nat) (found : answer.2 = true) :
    nativeIntegerAddSlots entries query identity hash answer free = entries := by
  simp only [nativeIntegerAddSlots, found, ite_true]

theorem nativeIntegerAddSlots_counts (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) (missing : answer.2 = false) :
    sourceSetProbeMetadata (nativeIntegerAddSlots entries (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash answer resultFree) =
      ⟨entries.length, (sourceSetProbeMetadata entries).used + 1,
        (sourceSetProbeMetadata entries).filled + (if resultFree = none then 1 else 0)⟩ := by
  have target := nativeIntegerAddProbeRun_target allocations heap p entries fields run missing
  unfold nativeIntegerAddSlots
  rw [missing]
  simp only [Bool.false_eq_true, ite_false]
  rcases target.2 with ⟨none, unused⟩ | ⟨index, free, same, dummy⟩
  · have counts := sourceSetProbeWrite_add_counts entries (nativeIntegerAddTarget answer resultFree) target.1 unused (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
    simpa only [none, ite_true] using counts
  · have inside : index < entries.length := by rw [← same]; exact target.1
    rw [same]
    simpa only [free, Option.some_ne_none, ite_false, Nat.add_zero] using nativeIntegerAddDummy_counts entries index inside dummy (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash

def nativeIntegerAddDummyHeap (heap : NativeWordHeap) (p : NativeIntegerProbeParameters) (index used : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore (nativeWordStore heap (p.object + 24) (used + 1)) (nativeSetKeyAddress p.table index) p.queryPointer)
    (nativeSetHashAddress p.table index) (nativeIntegerProbeHashWord p)

def nativeIntegerAddDummyEvents (p : NativeIntegerProbeParameters) (index used : Nat) : List NativeOwnedMemoryEvent :=
  [.read (nativeSetHeaderBuffer p.object) 3 used,
   .write (.store (nativeSetHeaderBuffer p.object) 3 (used + 1)),
   .write (.store (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index) p.queryPointer),
   .write (.store (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) (nativeIntegerProbeHashWord p))]

theorem nativeIntegerAddDummy_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (p : NativeIntegerProbeParameters) (index used : Nat)
    (usedRead : NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer p.object) 3 used)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p))) (inside : index < nativeIntegerProbeCapacity p) :
    NativeOwnedMemoryRun allocations (nativeIntegerAddDummyEvents p index used) heap (nativeIntegerAddDummyHeap heap p index used) := by
  unfold nativeIntegerAddDummyEvents nativeIntegerAddDummyHeap
  rw [nativeSetKeyAddress_word p.table (nativeIntegerProbeCapacity p) index, nativeSetHashAddress_word p.table (nativeIntegerProbeCapacity p) index]
  refine .next (.read usedRead) (.next (.write (.store _ _ 3 (used + 1) usedRead.owned (by change 3 < 8; decide))) ?_)
  refine .next (.write (.store _ _ (2 * index) p.queryPointer tableOwned (by change 2 * index < 2 * nativeIntegerProbeCapacity p; omega))) ?_
  exact .next (.write (.store _ _ (2 * index + 1) (nativeIntegerProbeHashWord p) tableOwned (by change 2 * index + 1 < 2 * nativeIntegerProbeCapacity p; omega))) (.done _)

theorem nativeIntegerAddDummy_fields (heap : NativeWordHeap) (p : NativeIntegerProbeParameters) (index used : Nat)
    (inside : index < nativeIntegerProbeCapacity p) (usedBound : used + 1 < 2 ^ 64) (pointerBound : p.queryPointer < 2 ^ 64) (hashValid : NativeSigned64Valid p.hash)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (nativeSetHeaderBuffer p.object)) :
    nativeIntegerAddDummyHeap heap p index used (p.object + 24) = some (used + 1) ∧
      nativeIntegerAddDummyHeap heap p index used (p.object + 16) = heap (p.object + 16) ∧
      nativeIntegerAddDummyHeap heap p index used (nativeSetKeyAddress p.table index) = some p.queryPointer ∧
      nativeIntegerAddDummyHeap heap p index used (nativeSetHashAddress p.table index) = some (nativeIntegerProbeHashWord p) := by
  have frame (field : Nat) (fieldInside : field < 8) :
      nativeIntegerAddDummyHeap heap p index used (p.object + 8 * field) = nativeWordStore heap (p.object + 24) (used + 1) (p.object + 8 * field) :=
    nativeSetStoreEntry_header (nativeWordStore heap (p.object + 24) (used + 1)) p.dummy p.object p.table _ index (.active (0 : Int) p.queryPointer p.hash) inside separate field fieldInside
  have fields := nativeSetStoreEntry_words (nativeWordStore heap (p.object + 24) (used + 1)) p.dummy p.table index (.active (0 : Int) p.queryPointer p.hash)
    (And.intro pointerBound (nativeSigned64Encode_bound p.hash hashValid))
  refine ⟨?_, ?_, fields.1, fields.2⟩
  · rw [show p.object + 24 = p.object + 8 * 3 from by omega, frame 3 (by decide), nativeWordStore_self, Nat.mod_eq_of_lt usedBound]
  · rw [show p.object + 16 = p.object + 8 * 2 from by omega, frame 2 (by decide), nativeWordStore_other _ _ _ _ (by omega)]

theorem nativeIntegerAddDummy_byte_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index used : Nat)
    (usedRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 3 used)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p))) (inside : index < nativeIntegerProbeCapacity p) :
    ∃ after, nativeAlignedByteWordHeap after = nativeIntegerAddDummyHeap (nativeAlignedByteWordHeap heap) p index used ∧
      NativeAtomicByteRun allocations heap ((nativeIntegerAddDummyEvents p index used).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after := by
  have word := nativeIntegerAddDummy_owned allocations (nativeAlignedByteWordHeap heap) p index used usedRead tableOwned inside
  obtain ⟨after, matching, actual⟩ := nativeOwnedMemoryRun_library_bytes allocations valid word heap rfl
  have atomic := nativeByteLibraryLifetimeRun_atomic (nativeOwnedByteLibraryRun_lifetime allocations actual)
  exact ⟨after, matching, by simpa only [List.map_map, Function.comp_def] using atomic⟩

theorem nativeIntegerAddProbeRun_dummy_packet (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) (missing : answer.2 = false)
    (index : Nat) (selected : resultFree = some index) (used : Nat)
    (usedRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 3 used) :
    ∃ after,
      nativeAlignedByteWordHeap after = nativeIntegerAddDummyHeap (nativeAlignedByteWordHeap heap) p index used ∧
      NativeAtomicByteRun allocations heap (events ++ (nativeIntegerAddDummyEvents p index used).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
      (events ++ (nativeIntegerAddDummyEvents p index used).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤
        1 + rounds + nativeIntegerProbePositionsWeight p entries positions + 4 := by
  obtain ⟨before, afterPositions, split, dummy, clean⟩ := nativeIntegerAddProbeRun_last_dummy allocations heap p entries run index selected
  have logical := nativeIntegerAddProbeRun_spec allocations heap p entries run
  have present : index ∈ positions := by rw [split]; simp
  have inside := pythonSetProbeRun_indices _ 64 p.tableBits _ _ _ logical (pythonSetProbeInitial_inside p.tableBits (nativeIntegerProbeHashWord p)) index present
  have tableOwned := fields.tableOwned
  rw [fields.capacity] at tableOwned
  obtain ⟨after, matching, write⟩ := nativeIntegerAddDummy_byte_exists allocations valid heap p index used usedRead tableOwned inside
  have memory := nativeIntegerAddProbeRun_memory allocations valid heap p entries run
  exact ⟨after, matching, nativeAtomicByteRun_append memory.1 write, by
    simp only [List.length_append, List.length_map, nativeIntegerAddDummyEvents, List.length_cons, List.length_nil]; omega⟩

theorem nativeIntegerAddCachedDummy_iff (dummy : Nat) (objectValue : Nat → Int) (entry : PythonSetProbeEntry Int)
    (valid : NativeSetEntryValid dummy objectValue entry) :
    (nativeSetEntryWords dummy entry).2 = 2 ^ 64 - 1 ↔ entry = .dummy := by
  cases entry with
  | empty =>
    constructor
    · intro impossible; exact False.elim ((show (0 : Nat) ≠ 2 ^ 64 - 1 by decide) impossible)
    · intro impossible; cases impossible
  | dummy => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | active value pointer cached =>
    have different : nativeSigned64Encode cached ≠ 2 ^ 64 - 1 := by
      intro same
      have encoded : nativeSigned64Encode cached = nativeSigned64Encode (-1) := same.trans nativeSigned64Encode_minus_one.symm
      exact valid.2.2.2.2.2 ((nativeSigned64Encode_injective cached (-1) valid.2.2.2.2.1 (by unfold NativeSigned64Valid; decide)).mp encoded)
    constructor
    · intro impossible; exact False.elim (different impossible)
    · intro impossible; cases impossible

theorem nativeIntegerAddProbeDummy_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) (used : Nat)
    (usedRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 3 used) :
    ∃ answer positions rounds comparisons resultFree events,
      NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      (∀ index, answer.2 = false → resultFree = some index → ∃ after,
        nativeAlignedByteWordHeap after = nativeIntegerAddDummyHeap (nativeAlignedByteWordHeap heap) p index used ∧
        NativeAtomicByteRun allocations heap (events ++ (nativeIntegerAddDummyEvents p index used).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
        (events ++ (nativeIntegerAddDummyEvents p index used).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions + 4) := by
  obtain ⟨answer, positions, rounds, comparisons, events, actual, memory, payloadBound, bounds⟩ := nativeIntegerAddProbeRun_exists allocations valid heap heapValid p entries fields signed space
  refine ⟨answer, positions, rounds, comparisons, _, events, actual, bounds.1, bounds.2.1, bounds.2.2.1, ?_⟩
  intro index missing selected
  exact nativeIntegerAddProbeRun_dummy_packet allocations valid heap p entries fields actual missing index selected used usedRead

theorem nativeIntegerAddUsed_signed_bound (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (used : Nat)
    (countMatch : used = (sourceSetProbeMetadata entries).used) (metadata : PythonSetMetadataValid (sourceSetProbeMetadata entries)) :
    used + 1 < 2 ^ 63 := by
  have allocated := nativeWordOwns_valid allocations valid (nativeSetTableBuffer p.table entries.length) fields.tableOwned
  have extent := allocated.2.2
  change p.table + 8 * (2 * entries.length) < 2 ^ 64 at extent
  have inside : used < entries.length := Nat.lt_of_le_of_lt (by rw [countMatch]; exact metadata.1) metadata.2.1
  simp only [Nat.reducePow] at extent ⊢
  omega

end LNF.Reducible
