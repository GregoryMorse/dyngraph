module

public import LNF.NativeLongRichCompareBool
public import LNF.Reducible.SourceNativeSetLongCompareBody

public section

/-! SAME selected set acquisition, actual normal exact-integer rich EQ and
temporary DECREF/current controls. All phases and return fields are derived
from initial owned fields and range geometry. The callback's restored heap
is a proved effect of depth/Bool count writes, never a no-op hypothesis.
General comparison/error/restart/Unicode and installed bindings remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeSetLongRichProtectedBuffers (query intType trueObject falseObject depthAddress limitAddress : Nat) (querySize : Int) : List NativeByteBuffer :=
  [⟨query + 8, 8⟩, ⟨intType + 200, 8⟩, ⟨intType + 168, 8⟩,
    ⟨query + 16, 8 + 4 * querySize.natAbs⟩, ⟨trueObject, 16⟩, ⟨falseObject, 16⟩,
    ⟨depthAddress, 4⟩, ⟨limitAddress, 4⟩]

theorem nativeSetLongRichContinuation (adding : Bool) (difference : Int) (table key : Nat) :
    nativeSetCompareContinuation adding (nativeLongEqualityCode difference : Int) table table key key =
      (if difference = 0 then .found else .next) := by
  by_cases zero : difference = 0 <;> cases adding <;> simp [nativeSetCompareContinuation, nativeLongEqualityCode, zero]

theorem nativeSetCompareControlRun_read_only_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (object savedTable slots index startKey : Nat) (comparison : Int)
    {adding : Bool} {decision : NativeSetCompareContinuation} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareControlRun allocations (nativeAlignedByteWordHeap heap) object savedTable slots index startKey comparison adding decision events) :
    NativeByteLibraryLifetimeRun allocations heap
      (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations heap := by
  cases run with
  | addFound | error => exact .done allocations heap
  | tableChanged adding current allowed nonnegative different tableRead =>
    have table := nativeOwnedWordRead_byte allocations valid heap _ _ _ tableRead
    exact .next (.memory (.scalar (.read table))) (.done allocations heap)
  | keyChanged adding current allowed nonnegative different tableRead keyRead | lookupFound positive tableRead keyRead =>
    have table := nativeOwnedWordRead_byte allocations valid heap _ _ _ tableRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    exact .next (.memory (.scalar (.read table))) (.next (.memory (.scalar (.read key))) (.done allocations heap))
  | next adding mask zero tableRead keyRead maskRead =>
    have table := nativeOwnedWordRead_byte allocations valid heap _ _ _ tableRead
    have key := nativeOwnedWordRead_byte allocations valid heap _ _ _ keyRead
    have mask := nativeOwnedWordRead_byte allocations valid heap _ _ _ maskRead
    exact .next (.memory (.scalar (.read table))) (.next (.memory (.scalar (.read key)))
      (.next (.memory (.scalar (.read mask))) (.done allocations heap)))

theorem nativeSetCompareLongRich_initial_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (object key query table slots index mask count intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depthAddress limitAddress depth limit : Nat)
    (keySize querySize : Int) (keyDigits queryDigits : Nat → Nat) (adding : Bool)
    (different : key ≠ query) (queryNonzero : query ≠ 0)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (controls : NativeSetCompareControlFields allocations (nativeAlignedByteWordHeap heap) object table slots index key table key mask)
    (depthRead : NativeOwnedByteRead allocations heap depthAddress 4 depth) (limitRead : NativeOwnedByteRead allocations heap limitAddress 4 limit)
    (room : depth + 1 ≤ limit) (limitBound : limit < 2 ^ 31)
    (dispatchFields : NativeLongDispatchFields allocations heap key query intType longRichCompareSymbol flags)
    (keyFields : NativeLongFields allocations heap key keySize keyDigits) (queryFields : NativeLongFields allocations heap query querySize queryDigits)
    (boolFields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount)
    (geometry : NativeLongRichCompareGeometry key query intType trueObject falseObject depthAddress limitAddress keySize querySize)
    (protectedRanges : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers query intType trueObject falseObject depthAddress limitAddress querySize →
      NativeByteBuffersDisjoint ⟨key, 8⟩ buffer) :
    let code := nativeLongEqualityCode (pythonLongCompare keySize querySize keyDigits queryDigits)
    let held := nativeByteStoreLE heap key 8 (count + 1)
    ∃ richEvents returnEvents,
      NativeSetCompareAcquireRun allocations (nativeAlignedByteWordHeap heap) object key table count (nativeAlignedByteWordHeap held)
        [.read (nativeSetHeaderBuffer object) 5 table, .read (nativeReferenceCountBuffer key) 0 count,
          .write (.store (nativeReferenceCountBuffer key) 0 (count + 1))] ∧
      NativeLongRichCompareBoolRun allocations held key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit keySize querySize keyDigits queryDigits code held richEvents ∧
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap held) object table slots index key (count + 1) adding (code : Int)
        (nativeAlignedByteWordHeap heap) (nativeSetCompareContinuation adding (code : Int) table table key key) returnEvents ∧
      NativeByteLibraryLifetimeRun allocations heap
        (([NativeByteMemoryEvent.read (nativeWordAddress (nativeSetHeaderBuffer object) 5) 8 table, .read key 8 count, .store key 8 (count + 1)].map
          (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) ++
          ((richEvents.map (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) ++
            (returnEvents.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))))) allocations heap ∧
      richEvents.length + returnEvents.length + 3 ≤ 30 + 2 * keySize.natAbs ∧
      (code = 1 ↔ pythonLongValue keySize keyDigits = pythonLongValue querySize queryDigits) := by
  let held := nativeByteStoreLE heap key 8 (count + 1)
  let code := nativeLongEqualityCode (pythonLongCompare keySize querySize keyDigits queryDigits)
  have acquire := nativeSetCompareAcquireRun_concrete_byte allocations valid heap object key table count controls.tableRead owned observed positive bounded
  have counterValid := nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer key) owned
  have keyAligned : key % 8 = 0 := counterValid.2.1
  have keyNonzero : key ≠ 0 := by have nonzero := counterValid.1; change 0 < key at nonzero; omega
  have originalRead : NativeOwnedByteRead allocations heap key 8 count :=
    ⟨nativeByteOwns_word_view allocations _ owned, by rw [← nativeAlignedByteWordHeap_at heap key keyAligned]; exact observed⟩
  have keyTypeSeparate : NativeByteBuffersDisjoint ⟨key, 8⟩ ⟨key + 8, 8⟩ := Or.inl (Nat.le_refl _)
  have queryTypeSeparate := protectedRanges ⟨query + 8, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have slotSeparate := protectedRanges ⟨intType + 200, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have flagsSeparate := protectedRanges ⟨intType + 168, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have queryDigitsSeparate := protectedRanges ⟨query + 16, 8 + 4 * querySize.natAbs⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have trueSeparate := protectedRanges ⟨trueObject, 16⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have falseSeparate := protectedRanges ⟨falseObject, 16⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have depthSeparate := protectedRanges ⟨depthAddress, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have limitSeparate := protectedRanges ⟨limitAddress, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have heldDispatch := nativeLongDispatchFields_store_frame allocations heap key query intType longRichCompareSymbol flags dispatchFields key 8 (count + 1)
    keyTypeSeparate queryTypeSeparate slotSeparate flagsSeparate
  have heldKey := nativeLongFields_storeLE_frame allocations heap key keySize keyDigits keyFields key 8 (count + 1)
    (by change key + 8 ≤ key + 16 ∨ _; exact Or.inl (by omega))
  have heldQuery := nativeLongFields_storeLE_frame allocations heap query querySize queryDigits queryFields key 8 (count + 1) queryDigitsSeparate
  have heldBooleans := nativeBooleanSingletonFields_store_frame allocations heap trueObject falseObject boolType notImplemented trueCount falseCount boolFields key 8 (count + 1) trueSeparate falseSeparate
  have heldDepth := nativeOwnedByteRead_storeLE_frame allocations heap key 8 (count + 1) depthAddress 4 depth depthRead depthSeparate
  have heldLimit := nativeOwnedByteRead_storeLE_frame allocations heap key 8 (count + 1) limitAddress 4 limit limitRead limitSeparate
  have heldValid := nativeByteStoreLE_valid heap heapValid key 8 (count + 1)
  obtain ⟨richEvents, rich⟩ := nativeLongRichCompareBoolRun_exists allocations held heldValid key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depthAddress limitAddress depth limit keySize querySize keyDigits queryDigits
    different keyNonzero queryNonzero heldDepth heldLimit room limitBound heldDispatch heldKey heldQuery heldBooleans geometry
  have heldCount : NativeOwnedByteRead allocations held key 8 (count + 1) :=
    ⟨originalRead.owned, by rw [← nativeAlignedByteWordHeap_at held key keyAligned]; exact acquire.2.2⟩
  have decrement := NativeByteCountRun.decrease (count + 1) (Or.inr rfl) heldCount (by omega) bounded
  have restore : nativeByteStoreLE held key 8 count = heap := by
    rw [nativeByteStoreLE_overwrite heap key 8 (count + 1) count, nativeByteStoreLE_restores_count heap heapValid key 8 count (Or.inr rfl) originalRead.observed]
  have decrementMemory := nativeByteCountRun_memory allocations held key 8 decrement
  have reference := nativeByteCountRun_reference_word allocations held key decrement owned keyAligned (by omega)
  simp only [Nat.add_sub_cancel, nativeReferenceCountResult, Bool.false_eq_true, ↓reduceIte] at reference decrementMemory
  rw [restore] at reference decrementMemory
  have notLast : count + 1 ≠ 1 := by omega
  simp only [notLast, decide_false] at reference
  obtain ⟨controlEvents, control⟩ := nativeSetCompareControlRun_exists allocations (nativeAlignedByteWordHeap heap) object table slots index key table key mask controls adding (code : Int)
  have returned := NativeSetCompareReturnRun.resume reference control
  have referenceLifetime := nativeOwnedByteRun_library_lifetime allocations decrementMemory.1
  have controlLifetime := nativeSetCompareControlRun_read_only_lifetime allocations valid heap object table slots index key (code : Int) control
  have returnLifetime := nativeByteLibraryLifetimeRun_append referenceLifetime controlLifetime
  have acquireLifetime := nativeOwnedByteRun_library_lifetime allocations acquire.2.1
  have richLifetime := nativeLongRichCompareBoolRun_lifetime allocations held key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit keySize querySize keyDigits queryDigits rich
  have allLifetime := nativeByteLibraryLifetimeRun_append acquireLifetime (nativeByteLibraryLifetimeRun_append richLifetime returnLifetime)
  have richMemory := nativeLongRichCompareBoolRun_memory allocations held key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit keySize querySize keyDigits queryDigits rich
  have returnMemory := nativeSetCompareReturnRun_memory allocations (nativeAlignedByteWordHeap held) object table slots index key (count + 1) adding (code : Int) returned
  have result := nativeLongRichCompareBoolRun_result allocations held key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit keySize querySize keyDigits queryDigits keyFields.representation queryFields.representation rich
  refine ⟨richEvents, _, acquire.1, rich, returned, ?_, by omega, result.2⟩
  simpa only [List.map_append, List.map_cons, List.map_nil, nativeWordMemoryEventBytes,
    nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using allLifetime

end LNF.Reducible
