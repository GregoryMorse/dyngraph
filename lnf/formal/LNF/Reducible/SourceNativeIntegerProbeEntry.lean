module

public import LNF.NativeLongValueDecode
public import LNF.Reducible.SourceNativeSetEntryThreadRich

public section

/-! Ordinary integer probe profile and actual single-entry effects. The
abstract key is decoded from bytes, not supplied by objectValue/equality.
Empty, dummy/hash miss and identity paths retain their literal owned reads;
matched non-identity executes SAME thread-aware integer packet. Query hash,
global/code/ABI/atomic/GIL bindings and non-integer/error paths stay separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerProbeParameters where
  object : Nat
  table : Nat
  tableBits : Nat
  dummy : Nat
  unicodeType : Nat
  intType : Nat
  longRichCompareSymbol : Nat
  flags : Nat
  trueObject : Nat
  falseObject : Nat
  boolType : Nat
  notImplemented : Nat
  trueCount : Nat
  falseCount : Nat
  layout : NativeThreadRuntimeLayout
  tstate : Nat
  interpreter : Nat
  depth : Nat
  limit : Nat
  queryPointer : Nat
  hash : Int
  sizes : Nat → Int
  digits : Nat → Nat → Nat
  counts : Nat → Nat

@[expose] def nativeIntegerProbeCapacity (p : NativeIntegerProbeParameters) : Nat := 2 ^ p.tableBits

@[expose] def nativeIntegerProbeMask (p : NativeIntegerProbeParameters) : Nat := nativeIntegerProbeCapacity p - 1

@[expose] def nativeIntegerProbeHashWord (p : NativeIntegerProbeParameters) : Nat := nativeSigned64Encode p.hash

structure NativeIntegerProbeCommonFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) : Prop where
  hashValid : NativeSigned64Valid p.hash
  hashNotDummy : p.hash ≠ -1
  queryNonzero : p.queryPointer ≠ 0
  nonUnicode : p.intType ≠ p.unicodeType
  tableRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table
  maskRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 4 (nativeIntegerProbeMask p)
  threadFields : NativeThreadRecursionFields allocations heap p.layout p.tstate p.interpreter p.depth p.limit
  room : p.depth + 1 ≤ p.limit
  limitBound : p.limit < 2 ^ 31
  queryFields : NativeLongFields allocations heap p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer)
  boolFields : NativeBooleanSingletonFields allocations heap p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount

structure NativeIntegerProbeKeyFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (pointer : Nat) : Prop where
  headerOwned : NativeWordOwns allocations (nativeObjectHeaderBuffer pointer)
  countRead : nativeAlignedByteWordHeap heap pointer = some (p.counts pointer)
  positive : 0 < p.counts pointer
  bounded : p.counts pointer + 1 < 2 ^ 63
  integerFields : NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer)
  dispatchFields : NativeLongDispatchFields allocations heap pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags
  geometry : NativeLongRichCompareGeometry pointer p.queryPointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes pointer) (p.sizes p.queryPointer)
  protectedRanges : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers p.queryPointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes p.queryPointer) → NativeByteBuffersDisjoint ⟨pointer, 8⟩ buffer
  currentSeparate : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeRuntimeCurrentAddress p.layout, 8⟩
  interpreterSeparate : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeThreadInterpreterAddress p.tstate, 8⟩

theorem nativeSigned64Encode_injective (left right : Int) (leftValid : NativeSigned64Valid left) (rightValid : NativeSigned64Valid right) :
    nativeSigned64Encode left = nativeSigned64Encode right ↔ left = right := by
  constructor
  · intro same
    have decoded := congrArg nativeSigned64Decode same
    simpa only [nativeSigned64Decode_encode left leftValid, nativeSigned64Decode_encode right rightValid] using decoded
  · intro same; rw [same]

theorem nativeSetEntryDecode_reencode (dummy pointer cached : Nat) (objectValue : Nat → Int) (entry : PythonSetProbeEntry Int)
    (cacheBound : cached < 2 ^ 64) (decoded : nativeSetEntryDecode dummy objectValue pointer cached = some entry) :
    nativeSetEntryWords dummy entry = (pointer, cached) := by
  unfold nativeSetEntryDecode at decoded
  split at decoded
  · rename_i zero
    split at decoded
    · rename_i cacheZero; cases decoded; simp [nativeSetEntryWords, zero, cacheZero]
    · cases decoded
  · split at decoded
    · rename_i isDummy
      split at decoded
      · rename_i sentinel; cases decoded; simp [nativeSetEntryWords, isDummy, sentinel]
      · cases decoded
    · split at decoded
      · cases decoded
      · cases decoded
        simp only [nativeSetEntryWords, nativeSigned64Encode_decode cached cacheBound]

theorem nativeSetProbeEntryGateRun_atomic (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (table slots index queryHash : Nat) {gate : NativeSetProbeEntryGate} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) table slots index queryHash gate pointer events) :
    NativeAtomicByteRun allocations heap (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations heap := by
  cases run with
  | unused hashRead keyRead =>
    have hash := nativeOwnedWordRead_byte allocations valid heap _ _ _ hashRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    exact .next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read key)))) (.done allocations heap))
  | missNonzero cached nonzero different hashRead =>
    have hash := nativeOwnedWordRead_byte allocations valid heap _ _ _ hashRead
    exact .next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read hash)))) (.done allocations heap))
  | missZero pointer nonzero different hashRead keyRead =>
    have hash := nativeOwnedWordRead_byte allocations valid heap _ _ _ hashRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    exact .next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read key))))
      (.next (.lifetime (.memory (.scalar (.read hash)))) (.done allocations heap)))
  | matchNonzero pointer nonzero hashRead keyRead =>
    have hash := nativeOwnedWordRead_byte allocations valid heap _ _ _ hashRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    exact .next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read hash))))
      (.next (.lifetime (.memory (.scalar (.read key)))) (.done allocations heap)))
  | matchZero pointer nonzero zero hashRead keyRead =>
    have hash := nativeOwnedWordRead_byte allocations valid heap _ _ _ hashRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    exact .next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read key))))
      (.next (.lifetime (.memory (.scalar (.read hash)))) (.next (.lifetime (.memory (.scalar (.read key)))) (.done allocations heap))))

@[expose] def nativeIntegerProbeEntryWeight (p : NativeIntegerProbeParameters) : PythonSetProbeEntry Int → Nat
  | .active _ pointer _ => 37 + 2 * (p.sizes pointer).natAbs
  | _ => 37

inductive NativeIntegerProbeEntryRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index : Nat) :
    PythonSetProbeEntry Int → Option Bool → Nat → List NativeAtomicByteEvent → Prop where
  | unused {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .unused none events →
      NativeIntegerProbeEntryRun allocations heap p index .empty (some false) 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | dummy {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .next none events →
      NativeIntegerProbeEntryRun allocations heap p index .dummy none 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | hashMiss (value : Int) (pointer : Nat) (cached : Int) {events : List NativeOwnedMemoryEvent} : cached ≠ p.hash →
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .next none events →
      NativeIntegerProbeEntryRun allocations heap p index (.active value pointer cached) none 0
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))
  | identity (value : Int) {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) .inspect (some p.queryPointer) events →
      NativeIntegerProbeEntryRun allocations heap p index (.active value p.queryPointer p.hash) (some true) 0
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
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1))) p.object p.table (nativeIntegerProbeCapacity p) index pointer (p.counts pointer + 1) false
        (nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) : Int)
        (nativeAlignedByteWordHeap heap)
        (nativeSetCompareContinuation false (nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) : Int) p.table p.table pointer pointer) returnEvents →
      NativeAtomicByteRun allocations heap
        ((prefixEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))))) allocations heap →
      NativeIntegerProbeEntryRun allocations heap p index (.active (nativeLongDecodedValue heap pointer) pointer p.hash)
        (if nativeLongEqualityCode (pythonLongCompare (p.sizes pointer) (p.sizes p.queryPointer) (p.digits pointer) (p.digits p.queryPointer)) = 1 then some true else none) 1
        ((prefixEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event))))))

theorem nativeIntegerProbeEntryRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index : Nat)
    {entry : PythonSetProbeEntry Int} {result : Option Bool} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeEntryRun allocations heap p index entry result comparisons events) :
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

theorem nativeIntegerProbePrefix_eight (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index pointer : Nat)
    (keyData : NativeIntegerProbeKeyFields allocations heap p pointer) (common : NativeIntegerProbeCommonFields allocations heap p)
    {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations (nativeAlignedByteWordHeap heap) p.object p.table (nativeIntegerProbeCapacity p) index
      (nativeIntegerProbeHashWord p) p.queryPointer p.dummy p.unicodeType (p.counts pointer) .comparePending (some pointer)
      (nativeAlignedByteWordHeap (nativeByteStoreLE heap pointer 8 (p.counts pointer + 1))) events) : events.length ≤ 8 := by
  cases run with
  | nonUnicode different notDummy other gate typeRead acquire =>
    have first := nativeSetProbeEntryGateRun_memory allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) gate
    have last := nativeSetCompareAcquireRun_memory allocations (nativeAlignedByteWordHeap heap) p.object pointer p.table (p.counts pointer) acquire
    simp only [List.length_append, List.length_cons]
    omega
  | queryOther different notDummy other gate typeRead queryRead acquire =>
    have byteType := nativeOwnedWordRead_byte allocations valid heap _ _ _ typeRead
    have unicodeObserved : nativeByteLoadLE heap (pointer + 8) 8 = some p.unicodeType := by
      simpa only [nativeWordAddress, nativeObjectHeaderBuffer, Nat.mul_one] using byteType.observed
    have same := Option.some.inj (keyData.dispatchFields.leftType.observed.symm.trans unicodeObserved)
    exact (common.nonUnicode same).elim

theorem nativeIntegerProbeEntryRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (index : Nat) {entry : PythonSetProbeEntry Int} {result : Option Bool} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeEntryRun allocations heap p index entry result comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ nativeIntegerProbeEntryWeight p entry := by
  cases run with
  | unused gate | dummy gate | hashMiss value pointer cached different gate | identity value gate =>
    have work := nativeSetProbeEntryGateRun_memory allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) gate
    exact ⟨nativeSetProbeEntryGateRun_atomic allocations valid heap p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeHashWord p) gate,
      by simp only [List.length_map, nativeIntegerProbeEntryWeight]; omega⟩
  | rich pointer different keyData common prefixRun richRun returned memory =>
    have prefixWork := nativeIntegerProbePrefix_eight allocations valid heap p index pointer keyData common prefixRun
    have richWork := nativeThreadLongRichCompareBoolRun_memory allocations _ p.layout p.tstate p.interpreter pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags p.trueObject p.falseObject p.boolType p.notImplemented p.depth p.limit _ _ _ _ richRun
    have returnWork := nativeSetCompareReturnRun_memory allocations _ p.object p.table (nativeIntegerProbeCapacity p) index pointer (p.counts pointer + 1) false _ returned
    refine ⟨memory, ?_⟩
    simp only [List.length_append, List.length_map, nativeIntegerProbeEntryWeight]
    omega

theorem nativeIntegerProbeHashWord_not_dummy (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (common : NativeIntegerProbeCommonFields allocations heap p) : nativeIntegerProbeHashWord p ≠ 2 ^ 64 - 1 := by
  intro same
  have encoded : nativeSigned64Encode p.hash = nativeSigned64Encode (-1) := same.trans nativeSigned64Encode_minus_one.symm
  exact common.hashNotDummy ((nativeSigned64Encode_injective p.hash (-1) common.hashValid (by unfold NativeSigned64Valid; decide)).mp encoded)

theorem nativeIntegerProbeEntryRun_build (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (index pointer cached : Nat)
    (entry : PythonSetProbeEntry Int) (common : NativeIntegerProbeCommonFields allocations heap p)
    (keyRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index) pointer)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) cached)
    (decoded : nativeSetEntryDecode p.dummy (nativeLongDecodedValue heap) pointer cached = some entry)
    (keyFamily : ∀ value keyPointer keyHash, entry = .active value keyPointer keyHash → NativeIntegerProbeKeyFields allocations heap p keyPointer) :
    ∃ result comparisons events, NativeIntegerProbeEntryRun allocations heap p index entry result comparisons events := by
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
    have keyData := keyFamily value keyPointer keyHash rfl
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
        exact ⟨some true, 0, _, by simpa only [matching, identity] using NativeIntegerProbeEntryRun.identity (p := p) value inspect⟩
      · have controls : NativeSetCompareControlFields allocations (nativeAlignedByteWordHeap heap) p.object p.table (nativeIntegerProbeCapacity p) index keyPointer p.table keyPointer (nativeIntegerProbeMask p) :=
          ⟨common.tableRead, (fun _ => keyRead), (fun _ _ => common.maskRead)⟩
        obtain ⟨prefixEvents, richEvents, returnEvents, prefixRun, richRun, returned, memory, cost, equality⟩ :=
          nativeSetEntryThreadRich_initial_exists allocations valid heap heapValid p.layout p.tstate p.interpreter p.object keyPointer p.queryPointer p.table (nativeIntegerProbeCapacity p) index (nativeIntegerProbeMask p)
            (nativeIntegerProbeHashWord p) p.dummy p.unicodeType (p.counts keyPointer) p.intType p.longRichCompareSymbol p.flags p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount p.depth p.limit
            (p.sizes keyPointer) (p.sizes p.queryPointer) (p.digits keyPointer) (p.digits p.queryPointer) false
            identity common.queryNonzero entryValid.2.2.1 common.nonUnicode keyData.headerOwned keyData.countRead keyData.positive keyData.bounded hashRead controls common.threadFields common.room common.limitBound
            keyData.dispatchFields keyData.integerFields common.queryFields common.boolFields keyData.geometry keyData.protectedRanges keyData.currentSeparate keyData.interpreterSeparate
        have actual := NativeIntegerProbeEntryRun.rich keyPointer identity keyData common prefixRun richRun returned memory
        rw [entryValid.2.2.2.1] at actual
        exact ⟨_, 1, _, by simpa only [matching] using actual⟩
    · have cacheDifferent : nativeSigned64Encode keyHash ≠ nativeIntegerProbeHashWord p := by
        intro same
        exact matching ((nativeSigned64Encode_injective keyHash p.hash entryValid.2.2.2.2.1 common.hashValid).mp same)
      have next : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) p.table (nativeIntegerProbeCapacity p) index
          (nativeIntegerProbeHashWord p) .next none tests := by
        simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, nonempty, cacheDifferent] using gate
      exact ⟨none, 0, _, .hashMiss value keyPointer keyHash matching next⟩

theorem nativeIntegerProbeEntryRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (index pointer cached : Nat)
    (entry : PythonSetProbeEntry Int) (common : NativeIntegerProbeCommonFields allocations heap p)
    (keyRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index) pointer)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) cached)
    (decoded : nativeSetEntryDecode p.dummy (nativeLongDecodedValue heap) pointer cached = some entry)
    (keyFamily : ∀ value keyPointer keyHash, entry = .active value keyPointer keyHash → NativeIntegerProbeKeyFields allocations heap p keyPointer) :
    ∃ events, NativeIntegerProbeEntryRun allocations heap p index entry
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).1
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).2 events := by
  obtain ⟨result, comparisons, events, actual⟩ := nativeIntegerProbeEntryRun_build allocations valid heap heapValid p index pointer cached entry common keyRead hashRead decoded keyFamily
  have same := nativeIntegerProbeEntryRun_spec allocations heap p index actual
  have resultSame : result = (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).1 := congrArg Prod.fst same
  have comparisonSame : comparisons = (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash entry).2 := congrArg Prod.snd same
  rw [resultSame, comparisonSame] at actual
  exact ⟨events, actual⟩

end LNF.Reducible
