module

public import LNF.Reducible.SourceNativeIntegerProbeLookup

public section

/-! Actual pinned CPython3.9.25 add entries: no extra sentinel read and no
freeslot tracking. Same-type integer rich episodes use adding=true controls.
Only matched nonidentity paths need temporary-reference data. The older
freeslot variant is preserved elsewhere and is not a source implementation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerAddCurrentFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Prop where
  common : NativeIntegerProbeCommonFields allocations heap p
  capacity : entries.length = nativeIntegerProbeCapacity p
  tableOwned : NativeWordOwns allocations (nativeSetTableBuffer p.table entries.length)
  represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries
  richKeys : ∀ index, index < entries.length → ∀ value pointer hash,
    sourceSetProbeArray entries index = .active value pointer hash → hash = p.hash → pointer ≠ p.queryPointer → NativeIntegerProbeKeyFields allocations heap p pointer

theorem nativeIntegerAddCurrentFields_of_table (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries) :
    NativeIntegerAddCurrentFields allocations heap p entries :=
  ⟨fields.common, fields.capacity, fields.tableOwned, fields.represented, by intro index inside value pointer hash active matching different; exact fields.keys index inside value pointer hash active⟩

inductive NativePinnedIntegerAddEntryRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index : Nat) :
    PythonSetProbeEntry Int → Option Bool → Nat → List NativeAtomicByteEvent → Prop where
  | unused {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .unused none events →
      NativePinnedIntegerAddEntryRun allocations heap p index .empty (some false) 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | dummy {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .next none events →
      NativePinnedIntegerAddEntryRun allocations heap p index .dummy none 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | hashMiss (value : Int) (pointer : Nat) (cached : Int) {events : List NativeOwnedMemoryEvent} : cached ≠ p.hash →
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .next none events →
      NativePinnedIntegerAddEntryRun allocations heap p index (.active value pointer cached) none 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | identity (value : Int) {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .inspect (some p.queryPointer) events →
      NativePinnedIntegerAddEntryRun allocations heap p index (.active value p.queryPointer p.hash) (some true) 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | rich (pointer : Nat) {prefixEvents returnEvents : List NativeOwnedMemoryEvent} {richEvents : List NativeAtomicByteEvent} : pointer ≠ p.queryPointer →
      NativeIntegerProbeKeyFields allocations heap p pointer →
      NativeIntegerProbeCommonFields allocations heap p →
      NativeSetProbeEntryPrefixRun allocations (nativeAlignedByteWordHeap heap) p.object p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) p.queryPointer p.dummy p.unicodeType (p.counts pointer)
        .comparePending (some pointer) (nativeAlignedByteWordHeap (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1))) prefixEvents →
      NativeThreadLongRichCompareBoolRun allocations (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1)) p.layout p.tstate p.interpreter pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags p.trueObject p.falseObject p.boolType p.notImplemented p.depth p.limit
        (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)
        (nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)))
        (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1)) richEvents →
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1))) p.object p.table (nativeIntegerProbeCapacity p) index pointer (p.counts pointer + 1) true
        (nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) : Int)
        (nativeAlignedByteWordHeap heap)
        (nativeSetCompareContinuation true (nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) : Int) p.table p.table pointer pointer) returnEvents →
      NativeAtomicByteRun allocations heap
        ((prefixEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))))) allocations heap →
      NativePinnedIntegerAddEntryRun allocations heap p index (.active (nativeLongDecodedValue heap pointer) pointer p.hash)
        (if nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) = 1 then some true else none) 1
        ((prefixEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))))

theorem nativePinnedIntegerAddEntryRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index : Nat)
    {entry : PythonSetProbeEntry Int} {result : Option Bool} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddEntryRun allocations heap p index entry result comparisons events) :
    (result, comparisons) = pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry := by
  cases run with
  | unused | dummy => rfl
  | hashMiss value pointer cached different => simp [pythonSetProbeTest, different]
  | identity value => simp [pythonSetProbeTest]
  | rich pointer different keyData common prefixRun richRun returned memory =>
    have keyFields := keyData.integerFields
    have queryFields := common.queryFields
    have decodedKey := nativeLongDecodedValue_fields allocations heap pointer _ _ keyFields
    have decodedQuery := nativeLongDecodedValue_fields allocations heap p.queryPointer _ _ queryFields
    have equality := pythonLongCompare_zero (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer) keyFields.representation queryFields.representation
    by_cases zero : pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer) = 0
    · have same : nativeLongDecodedValue heap pointer = nativeLongDecodedValue heap p.queryPointer := by rw [decodedKey, decodedQuery]; exact equality.mp zero
      simp [pythonSetProbeTest, different, nativeLongEqualityCode, zero, same]
    · have differentValue : nativeLongDecodedValue heap pointer ≠ nativeLongDecodedValue heap p.queryPointer := by
        intro same; rw [decodedKey, decodedQuery] at same; exact zero (equality.mpr same)
      simp [pythonSetProbeTest, different, nativeLongEqualityCode, zero, differentValue]

theorem nativePinnedIntegerAddEntryRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (index : Nat) {entry : PythonSetProbeEntry Int} {result : Option Bool} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddEntryRun allocations heap p index entry result comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ nativeIntegerProbeEntryWeight p entry := by
  cases run with
  | unused gate | dummy gate | hashMiss value pointer cached different gate | identity value gate =>
    have work := nativeSetProbeEntryGateRun_memory allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) gate
    exact ⟨nativeSetProbeEntryGateRun_atomic allocations valid heap p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) gate,
      by simp only [List.length_map, nativeIntegerProbeEntryWeight]; omega⟩
  | rich pointer different keyData common prefixRun richRun returned memory =>
    have prefixWork := nativeIntegerProbePrefix_eight allocations valid heap p index pointer keyData common prefixRun
    have richWork := nativeThreadLongRichCompareBoolRun_memory allocations _ p.layout p.tstate p.interpreter pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags p.trueObject p.falseObject p.boolType p.notImplemented p.depth p.limit _ _ _ _ richRun
    have returnWork := nativeSetCompareReturnRun_memory allocations _ p.object p.table (nativeIntegerProbeCapacity p) index pointer (p.counts pointer + 1) true _ returned
    refine ⟨memory, ?_⟩
    simp only [List.length_append, List.length_map, nativeIntegerProbeEntryWeight]
    omega

theorem nativeIntegerAddEntryCurrent_build (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (index pointer cached : Nat)
    (entry : PythonSetProbeEntry Int) (common : NativeIntegerProbeCommonFields allocations heap p)
    (keyRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index) pointer)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) cached)
    (decoded : nativeSetEntryDecode p.dummy (nativeLongDecodedValue heap) pointer cached = some entry)
    (keyFamily : ∀ value keyPointer keyHash, entry = .active value keyPointer keyHash → keyHash = p.hash → keyPointer ≠ p.queryPointer → NativeIntegerProbeKeyFields allocations heap p keyPointer) :
    ∃ result comparisons events, NativePinnedIntegerAddEntryRun allocations heap p index entry result comparisons events := by
  have wordValid := nativeAlignedByteWordHeap_valid heap heapValid
  have pointerBound := nativeOwnedWordRead_value allocations (nativeAlignedByteWordHeap heap) wordValid _ _ _ keyRead
  have cacheBound := nativeOwnedWordRead_value allocations (nativeAlignedByteWordHeap heap) wordValid _ _ _ hashRead
  have entryValid := nativeSetEntryDecode_valid p.dummy (nativeLongDecodedValue heap) pointer cached pointerBound cacheBound entry decoded
  have words := nativeSetEntryDecode_reencode p.dummy pointer cached (nativeLongDecodedValue heap) entry cacheBound decoded
  have pointerSame := congrArg Prod.fst words
  have cacheSame := congrArg Prod.snd words
  cases entry with
  | empty =>
    simp only [nativeSetEntryWords] at pointerSame cacheSame
    rw [← pointerSame] at keyRead; rw [← cacheSame] at hashRead
    exact ⟨some false, 0, _, .unused (.unused hashRead keyRead)⟩
  | dummy =>
    simp only [nativeSetEntryWords] at pointerSame cacheSame
    rw [← cacheSame] at hashRead
    have queryDifferent := nativeIntegerProbeHashWord_not_dummy allocations heap p common
    exact ⟨none, 0, _, .dummy (.missNonzero (2 ^ 64 - 1) (by decide) (Ne.symm queryDifferent) hashRead)⟩
  | active value keyPointer keyHash =>
    simp only [nativeSetEntryWords] at pointerSame cacheSame
    rw [← pointerSame] at keyRead; rw [← cacheSame] at hashRead
    have keyNonzero : keyPointer ≠ 0 := Nat.ne_of_gt entryValid.1
    have nonempty : ¬ (nativeSigned64Encode keyHash = 0 ∧ keyPointer = 0) := by intro empty; exact keyNonzero empty.2
    obtain ⟨tests, gate⟩ := nativeSetProbeEntryGateRun_exists allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index
      (nativeIntegerProbeHashWord p) (nativeSigned64Encode keyHash) keyPointer hashRead keyRead
    by_cases matching : keyHash = p.hash
    · rw [matching] at hashRead
      have inspect : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index
          (nativeIntegerProbeHashWord p) .inspect (some keyPointer) tests := by
        simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, matching, keyNonzero, nativeIntegerProbeHashWord] using gate
      by_cases identity : keyPointer = p.queryPointer
      · rw [identity] at inspect
        exact ⟨some true, 0, _, by simpa only [matching, identity] using NativePinnedIntegerAddEntryRun.identity (p := p) value inspect⟩
      · have keyData := keyFamily value keyPointer keyHash rfl matching identity
        have controls : NativeSetCompareControlFields allocations (nativeAlignedByteWordHeap heap) p.object p.table (nativeIntegerProbeCapacity p) index keyPointer p.table keyPointer (nativeIntegerProbeMask p) :=
          ⟨common.tableRead, (fun _ => keyRead), (fun _ _ => common.maskRead)⟩
        obtain ⟨prefixEvents, richEvents, returnEvents, prefixRun, richRun, returned, memory, cost, equality⟩ :=
          nativeSetEntryThreadRich_initial_exists allocations valid heap heapValid p.layout p.tstate p.interpreter p.object keyPointer p.queryPointer p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeMask p)
            (nativeIntegerProbeHashWord p) p.dummy p.unicodeType (p.counts keyPointer) p.intType p.longRichCompareSymbol p.flags p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount p.depth p.limit
            (p.sizes keyPointer) (p.sizes p.queryPointer) (p.digits keyPointer) (p.digits p.queryPointer) true
            identity common.queryNonzero entryValid.2.2.1 common.nonUnicode keyData.headerOwned keyData.countRead keyData.positive keyData.bounded hashRead controls common.threadFields common.room common.limitBound
            keyData.dispatchFields keyData.integerFields common.queryFields common.boolFields keyData.geometry keyData.protectedRanges keyData.currentSeparate keyData.interpreterSeparate
        have actual := NativePinnedIntegerAddEntryRun.rich keyPointer identity keyData common prefixRun richRun returned memory
        rw [entryValid.2.2.2.1] at actual
        exact ⟨_, 1, _, by simpa only [matching] using actual⟩
    · have cacheDifferent : nativeSigned64Encode keyHash ≠ nativeIntegerProbeHashWord p := by
        intro same
        exact matching ((nativeSigned64Encode_injective keyHash p.hash entryValid.2.2.2.2.1 common.hashValid).mp same)
      have next : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index
          (nativeIntegerProbeHashWord p) .next none tests := by
        simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, nonempty, cacheDifferent] using gate
      exact ⟨none, 0, _, .hashMiss value keyPointer keyHash matching next⟩

theorem nativeIntegerAddEntryCurrent_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (index pointer cached : Nat)
    (entry : PythonSetProbeEntry Int) (common : NativeIntegerProbeCommonFields allocations heap p)
    (keyRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index) pointer)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) cached)
    (decoded : nativeSetEntryDecode p.dummy (nativeLongDecodedValue heap) pointer cached = some entry)
    (keyFamily : ∀ value keyPointer keyHash, entry = .active value keyPointer keyHash → keyHash = p.hash → keyPointer ≠ p.queryPointer → NativeIntegerProbeKeyFields allocations heap p keyPointer) :
    ∃ events, NativePinnedIntegerAddEntryRun allocations heap p index entry
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).1
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).2 events := by
  obtain ⟨result, comparisons, events, actual⟩ := nativeIntegerAddEntryCurrent_build allocations valid heap heapValid p index pointer cached entry common keyRead hashRead decoded keyFamily
  have same := nativePinnedIntegerAddEntryRun_spec allocations heap p index actual
  have resultSame : result = (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).1 := congrArg Prod.fst same
  have comparisonSame : comparisons = (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).2 := congrArg Prod.snd same
  rw [resultSame, comparisonSame] at actual
  exact ⟨events, actual⟩
theorem nativeIntegerAddCurrentFields_entry_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries) (index : Nat) (inside : index < entries.length) :
    ∃ events, NativePinnedIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index)
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 events := by
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned index inside
  rw [fields.capacity] at keyRead hashRead
  exact nativeIntegerAddEntryCurrent_exists allocations valid heap heapValid p index pointer cached _ fields.common keyRead hashRead decoded (fields.richKeys index inside)


end LNF.Reducible
