module

public import LNF.NativeThreadLongRichCompareBool
public import LNF.Reducible.SourceNativeSetLongRichCompare

public section

/-! SAME set selected acquisition, normal integer EQ including relaxed
global current-thread selection and interpreter-pointer walk, then temporary
DECREF/original controls. Initial field observations and geometry construct
all phases; conditional global/component offsets and atomic/GIL/compiler/ABI
binding remain explicit. The relaxed load stays in the whole ordered payload. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeSetCompareReturn_atomic_initial_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (object key table slots index mask count : Nat) (adding : Bool) (comparison : Int)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (controls : NativeSetCompareControlFields allocations (nativeAlignedByteWordHeap heap) object table slots index key table key mask) :
    ∃ events,
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap (nativeByteStoreLE heap key 8 (count + 1))) object table slots index key (count + 1) adding comparison
        (nativeAlignedByteWordHeap heap) (nativeSetCompareContinuation adding comparison table table key key) events ∧
      NativeAtomicByteRun allocations (nativeByteStoreLE heap key 8 (count + 1))
        (events.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations heap ∧ events.length ≤ 5 := by
  let held := nativeByteStoreLE heap key 8 (count + 1)
  have counterValid := nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer key) owned
  have aligned : key % 8 = 0 := counterValid.2.1
  have originalRead : NativeOwnedByteRead allocations heap key 8 count :=
    ⟨nativeByteOwns_word_view allocations _ owned, by rw [← nativeAlignedByteWordHeap_at heap key aligned]; exact observed⟩
  have wide : count + 1 < 2 ^ 64 := by simp only [Nat.reducePow] at bounded ⊢; omega
  have heldRead : NativeOwnedByteRead allocations held key 8 (count + 1) :=
    ⟨originalRead.owned, by rw [nativeByteStoreLE_load8 heap key (count + 1), Nat.mod_eq_of_lt wide]⟩
  have decrement := NativeByteCountRun.decrease (count + 1) (Or.inr rfl) heldRead (by omega) bounded
  have restored : nativeByteStoreLE held key 8 count = heap := by
    rw [nativeByteStoreLE_overwrite heap key 8 (count + 1) count,
      nativeByteStoreLE_restores_count heap heapValid key 8 count (Or.inr rfl) originalRead.observed]
  have memory := nativeByteCountRun_memory allocations held key 8 decrement
  have reference := nativeByteCountRun_reference_word allocations held key decrement owned aligned (by omega)
  simp only [Nat.add_sub_cancel, nativeReferenceCountResult, Bool.false_eq_true, ↓reduceIte] at memory reference
  rw [restored] at memory reference
  have notLast : count + 1 ≠ 1 := by omega
  simp only [notLast, decide_false] at reference
  obtain ⟨controlEvents, control⟩ := nativeSetCompareControlRun_exists allocations (nativeAlignedByteWordHeap heap) object table slots index key table key mask controls adding comparison
  have actual := NativeSetCompareReturnRun.resume reference control
  have first := nativeOwnedByteRun_library_lifetime allocations memory.1
  have second := nativeSetCompareControlRun_read_only_lifetime allocations valid heap object table slots index key comparison control
  have atomic := nativeByteLibraryLifetimeRun_atomic (nativeByteLibraryLifetimeRun_append first second)
  have facts := nativeSetCompareReturnRun_memory allocations (nativeAlignedByteWordHeap held) object table slots index key (count + 1) adding comparison actual
  refine ⟨_, actual, ?_, facts.2.2.1⟩
  simpa only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    nativeWordMemoryEventBytes, nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using atomic

theorem nativeSetThreadLongRich_initial_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter object key query table slots index mask count intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depth limit : Nat)
    (keySize querySize : Int) (keyDigits queryDigits : Nat → Nat) (adding : Bool)
    (different : key ≠ query) (queryNonzero : query ≠ 0)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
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
    ∃ richEvents returnEvents,
      NativeSetCompareAcquireRun allocations (nativeAlignedByteWordHeap heap) object key table count (nativeAlignedByteWordHeap held)
        [.read (nativeSetHeaderBuffer object) 5 table, .read (nativeReferenceCountBuffer key) 0 count,
          .write (.store (nativeReferenceCountBuffer key) 0 (count + 1))] ∧
      NativeThreadLongRichCompareBoolRun allocations held layout tstate interpreter key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit keySize querySize keyDigits queryDigits code held richEvents ∧
      NativeSetCompareReturnRun allocations (nativeAlignedByteWordHeap held) object table slots index key (count + 1) adding (code : Int)
        (nativeAlignedByteWordHeap heap) (nativeSetCompareContinuation adding (code : Int) table table key key) returnEvents ∧
      NativeAtomicByteRun allocations heap
        (([NativeByteMemoryEvent.read (nativeWordAddress (nativeSetHeaderBuffer object) 5) 8 table, .read key 8 count, .store key 8 (count + 1)].map nativeAtomicScalarEvent) ++
          (richEvents ++ (returnEvents.map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))))) allocations heap ∧
      richEvents.length + returnEvents.length + 3 ≤ 32 + 2 * keySize.natAbs ∧
      (code = 1 ↔ pythonLongValue keySize keyDigits = pythonLongValue querySize queryDigits) := by
  let held := nativeByteStoreLE heap key 8 (count + 1)
  let code := nativeLongEqualityCode (pythonLongCompare keySize querySize keyDigits queryDigits)
  obtain ⟨fieldEvents, ignoredReturnEvents, acquire, fieldRich, ignoredReturn, ignoredLifetime, ignoredCost, equality⟩ :=
    nativeSetCompareLongRich_initial_exists allocations valid heap heapValid object key query table slots index mask count intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount
      (nativeThreadRecursionDepthAddress tstate) (nativeInterpreterRecursionLimitAddress layout interpreter) depth limit keySize querySize keyDigits queryDigits adding
      different queryNonzero owned observed positive bounded controls threadFields.depthRead threadFields.limitRead room limitBound dispatchFields keyFields queryFields boolFields geometry protectedRanges
  have depthSeparate := protectedRanges ⟨nativeThreadRecursionDepthAddress tstate, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have limitSeparate := protectedRanges ⟨nativeInterpreterRecursionLimitAddress layout interpreter, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have heldThread := nativeThreadRecursionFields_store_frame allocations heap layout tstate interpreter depth limit threadFields key 8 (count + 1)
    currentSeparate interpreterSeparate depthSeparate limitSeparate
  obtain ⟨richEvents, rich⟩ := nativeThreadLongRichCompareBoolRun_of_field_run allocations held layout tstate interpreter key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit keySize querySize keyDigits queryDigits heldThread fieldRich
  obtain ⟨returnEvents, returned, returnAtomic, returnCost⟩ := nativeSetCompareReturn_atomic_initial_exists allocations valid heap heapValid object key table slots index mask count adding (code : Int) owned observed positive bounded controls
  have acquireByte := nativeSetCompareAcquireRun_concrete_byte allocations valid heap object key table count controls.tableRead owned observed positive bounded
  have first := nativeOwnedByteRun_atomic allocations acquireByte.2.1
  have middle := nativeThreadLongRichCompareBoolRun_memory allocations held layout tstate interpreter key query intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit keySize querySize keyDigits queryDigits rich
  exact ⟨richEvents, returnEvents, acquire, rich, returned, nativeAtomicByteRun_append first (nativeAtomicByteRun_append middle.1 returnAtomic), by omega, equality⟩

end LNF.Reducible
