module

public import LNF.Reducible.SourceNativeSetThreadLongRich
public import LNF.Reducible.SourceNativeSetProbeEntryPrefix

public section

/-! Literal matched non-identity exact-integer entry prefix, SAME acquired
entry pointer, current-thread/interpreter-aware rich EQ and temporary return
controls. Ordinary initial hash/key/header/global fields construct the whole
packet; no completed prefix/callback/return or desired result is an input.
This is one matched integer entry, not full probe/restart or installed binding. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeSetProbeEntryGateRun_inspect_atomic (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (table slots index queryHash pointer : Nat) {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) table slots index queryHash .inspect (some pointer) events) :
    NativeAtomicByteRun allocations heap (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations heap := by
  cases run with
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

theorem nativeSetEntryThreadRich_initial_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter object key query table slots index mask queryHash dummy unicodeType count intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depth limit : Nat)
    (keySize querySize : Int) (keyDigits queryDigits : Nat → Nat) (adding : Bool)
    (different : key ≠ query) (queryNonzero : query ≠ 0) (notDummy : key ≠ dummy) (nonUnicode : intType ≠ unicodeType)
    (headerOwned : NativeWordOwns allocations (nativeObjectHeaderBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer table slots) (2 * index + 1) queryHash)
    (controls : NativeSetCompareControlFields allocations (nativeAlignedByteWordHeap heap) object table slots index key table key mask)
    (threadFields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    (room : depth + 1 ≤ limit) (limitBound : limit < 2 ^ 31)
    (dispatchFields : NativeLongDispatchFields allocations heap key query intType longRichCompareSymbol flags)
    (keyFields : NativeLongFields allocations heap key keySize keyDigits) (queryFields : NativeLongFields allocations heap query querySize queryDigits)
    (boolFields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount)
    (geometry : NativeLongRichCompareGeometry key query intType trueObject falseObject (nativeThreadRecursionDepthAddress tstate)
      (nativeInterpreterRecursionLimitAddress layout interpreter) keySize querySize)
    (protectedRanges : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers query intType trueObject falseObject
        (nativeThreadRecursionDepthAddress tstate) (nativeInterpreterRecursionLimitAddress layout interpreter) querySize → NativeByteBuffersDisjoint ⟨key, 8⟩ buffer)
    (currentSeparate : NativeByteBuffersDisjoint ⟨key, 8⟩ ⟨nativeRuntimeCurrentAddress layout, 8⟩)
    (interpreterSeparate : NativeByteBuffersDisjoint ⟨key, 8⟩ ⟨nativeThreadInterpreterAddress tstate, 8⟩) :
    let code := nativeLongEqualityCode (pythonLongCompare keySize querySize keyDigits queryDigits)
    let held := nativeByteStoreLE heap key 8 (count + 1)
    ∃ prefixEvents richEvents returnEvents,
      NativeSetProbeEntryPrefixRun allocations (nativeAlignedByteWordHeap heap) object table slots index queryHash query dummy unicodeType count
        .comparePending (some key) (nativeAlignedByteWordHeap held) prefixEvents ∧
      NativeThreadLongRichCompareBoolRun allocations held layout tstate interpreter key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit keySize querySize keyDigits queryDigits code held richEvents ∧
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap held) object table slots index key (count + 1) adding (code : Int)
        (nativeAlignedByteWordHeap heap) (nativeSetCompareContinuation adding (code : Int) table table key key) returnEvents ∧
      NativeAtomicByteRun allocations heap
        ((prefixEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))))) allocations heap ∧
      prefixEvents.length + richEvents.length + returnEvents.length ≤ 37 + 2 * keySize.natAbs ∧
      (code = 1 ↔ pythonLongValue keySize keyDigits = pythonLongValue querySize queryDigits) := by
  let held := nativeByteStoreLE heap key 8 (count + 1)
  let code := nativeLongEqualityCode (pythonLongCompare keySize querySize keyDigits queryDigits)
  have referenceSubview : NativeWordSubview (nativeReferenceCountBuffer key) (nativeObjectHeaderBuffer key) :=
    ⟨0, rfl, by change 0 + 1 ≤ 2; decide⟩
  have owned := nativeWordOwns_subview allocations _ _ headerOwned referenceSubview
  have headerValid := nativeWordOwns_valid allocations valid (nativeObjectHeaderBuffer key) headerOwned
  have keyNonzero : key ≠ 0 := by have lower := headerValid.1; change 0 < key at lower; omega
  have aligned : (key + 8) % 8 = 0 := by have baseAligned := headerValid.2.1; change key % 8 = 0 at baseAligned; omega
  have typeRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeObjectHeaderBuffer key) 1 intType :=
    ⟨headerOwned, by change 1 < 2; decide, by
      change nativeAlignedByteWordHeap heap (key + 8) = some intType
      rw [nativeAlignedByteWordHeap_at heap (key + 8) aligned]
      exact dispatchFields.leftType.observed⟩
  obtain ⟨tests, gate⟩ := nativeSetProbeEntryGateRun_exists allocations (nativeAlignedByteWordHeap heap) table slots index queryHash queryHash key hashRead (controls.keyRead rfl)
  have nonempty : ¬ (queryHash = 0 ∧ key = 0) := by intro empty; exact keyNonzero empty.2
  have inspect : NativeSetProbeEntryGateRun allocations (nativeAlignedByteWordHeap heap) table slots index queryHash .inspect (some key) tests := by
    simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, nonempty] using gate
  obtain ⟨richEvents, returnEvents, acquire, rich, returned, packet, cost, equality⟩ :=
    nativeSetThreadLongRich_initial_exists allocations valid heap heapValid layout tstate interpreter object key query table slots index mask count intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depth limit
      keySize querySize keyDigits queryDigits adding different queryNonzero owned observed positive bounded controls threadFields room limitBound dispatchFields keyFields queryFields boolFields geometry protectedRanges currentSeparate interpreterSeparate
  have prefixRun := NativeSetProbeEntryPrefixRun.nonUnicode different notDummy nonUnicode inspect typeRead acquire
  have gateAtomic := nativeSetProbeEntryGateRun_inspect_atomic allocations valid heap table slots index queryHash key inspect
  have byteType := nativeOwnedWordRead_byte allocations valid heap _ _ _ typeRead
  have typeAtomic : NativeAtomicByteRun allocations heap
      [NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes (.read (nativeObjectHeaderBuffer key) 1 intType)))] allocations heap :=
    .next (.lifetime (.memory (.scalar (.read byteType)))) (.done allocations heap)
  have complete := nativeAtomicByteRun_append (nativeAtomicByteRun_append gateAtomic typeAtomic) packet
  have gateMemory := nativeSetProbeEntryGateRun_memory allocations (nativeAlignedByteWordHeap heap) table slots index queryHash inspect
  refine ⟨_, richEvents, returnEvents, prefixRun, rich, returned, ?_, ?_, equality⟩
  · simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      nativeWordMemoryEventBytes, nativeAtomicScalarEvent, nativeReferenceCountBuffer, nativeWordAddress,
      Nat.mul_zero, Nat.add_zero] using complete
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end LNF.Reducible
