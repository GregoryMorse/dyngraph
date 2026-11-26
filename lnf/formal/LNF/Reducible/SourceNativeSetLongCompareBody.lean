module

public import LNF.NativeLongCompare
public import LNF.Reducible.SourceNativeSetCompareControl

public section

/-! SAME saved-table/startkey acquisition followed by the actual integer
comparison BODY. The held byte heap is constructed from the initial counter
store; operand fields are framed internally, and the body preserves that
held count. This stops before rich dispatch/Boolean result/reference handling,
so its signed difference is never passed off as RichCompareBool's code. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeSetCompareAcquireRun_concrete_byte (allocations : List NativeWordBuffer)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (object key table count : Nat)
    (tableRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer object) 5 table)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    NativeSetCompareAcquireRun allocations (nativeAlignedByteWordHeap heap) object key table count
      (nativeAlignedByteWordHeap (nativeByteStoreLE heap key 8 (count + 1)))
      [.read (nativeSetHeaderBuffer object) 5 table, .read (nativeReferenceCountBuffer key) 0 count,
        .write (.store (nativeReferenceCountBuffer key) 0 (count + 1))] ∧
    NativeOwnedByteRun allocations
      [.read (nativeWordAddress (nativeSetHeaderBuffer object) 5) 8 table, .read key 8 count, .store key 8 (count + 1)]
      heap (nativeByteStoreLE heap key 8 (count + 1)) ∧
    nativeAlignedByteWordHeap (nativeByteStoreLE heap key 8 (count + 1)) key = some (count + 1) := by
  have counterRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer key) 0 count :=
    ⟨owned, by change 0 < 1; decide, by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using observed⟩
  have reference := NativeReferenceCountRun.incref count counterRead positive bounded
  have byteTable := nativeOwnedWordRead_byte allocations valid heap _ _ _ tableRead
  have byteCounter := nativeOwnedWordRead_byte allocations valid heap _ _ _ counterRead
  have store := nativeOwnedWordStore_byte allocations valid heap (nativeReferenceCountBuffer key) 0 (count + 1) owned (by change 0 < 1; decide)
  simp only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] at byteCounter store
  have acquired := NativeSetCompareAcquireRun.acquire tableRead reference
  rw [← store.2] at acquired
  refine ⟨acquired, .next (.read byteTable) (.next (.read byteCounter) (.next store.1 (.done _))), ?_⟩
  rw [store.2]
  simpa only [nativeReferenceCountResult, ↓reduceIte] using (nativeReferenceCountRun_result allocations (nativeAlignedByteWordHeap heap) key reference).1

theorem nativeSetCompareAcquireRun_long_body_exists (allocations : List NativeWordBuffer)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (object key query table count : Nat) (keySize querySize : Int) (keyDigits queryDigits : Nat → Nat)
    (tableRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer object) 5 table)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key))
    (observed : nativeAlignedByteWordHeap heap key = some count) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (keyFields : NativeLongFields allocations heap key keySize keyDigits)
    (queryFields : NativeLongFields allocations heap query querySize queryDigits)
    (querySeparate : NativeByteBuffersDisjoint ⟨key, 8⟩ ⟨query + 16, 8 + 4 * querySize.natAbs⟩) :
    ∃ pairs compareEvents,
      NativeSetCompareAcquireRun allocations (nativeAlignedByteWordHeap heap) object key table count
        (nativeAlignedByteWordHeap (nativeByteStoreLE heap key 8 (count + 1)))
        [.read (nativeSetHeaderBuffer object) 5 table, .read (nativeReferenceCountBuffer key) 0 count,
          .write (.store (nativeReferenceCountBuffer key) 0 (count + 1))] ∧
      NativeLongCompareRun allocations (nativeByteStoreLE heap key 8 (count + 1)) key query keySize querySize keyDigits queryDigits
        (pythonLongCompare keySize querySize keyDigits queryDigits) pairs compareEvents ∧
      NativeByteLibraryLifetimeRun allocations heap
        (([NativeByteMemoryEvent.read (nativeWordAddress (nativeSetHeaderBuffer object) 5) 8 table, .read key 8 count, .store key 8 (count + 1)] ++ compareEvents).map
          (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event)))
        allocations (nativeByteStoreLE heap key 8 (count + 1)) ∧
      nativeAlignedByteWordHeap (nativeByteStoreLE heap key 8 (count + 1)) key = some (count + 1) ∧
      NativeByteHeapValid (nativeByteStoreLE heap key 8 (count + 1)) ∧
      (pythonLongCompare keySize querySize keyDigits queryDigits = 0 ↔ pythonLongValue keySize keyDigits = pythonLongValue querySize queryDigits) ∧
      compareEvents.length + 3 ≤ 7 + 2 * keySize.natAbs := by
  have acquire := nativeSetCompareAcquireRun_concrete_byte allocations valid heap object key table count tableRead owned observed positive bounded
  have heldKeyFields := nativeLongFields_store_counter_frame allocations heap key keySize keyDigits keyFields key (count + 1)
    (by change key + 8 ≤ key + 16 ∨ _; exact Or.inl (by omega))
  have heldQueryFields := nativeLongFields_store_counter_frame allocations heap query querySize queryDigits queryFields key (count + 1) querySeparate
  obtain ⟨pairs, compareEvents, compare⟩ := nativeLongCompareRun_exists allocations _ key query keySize querySize keyDigits queryDigits heldKeyFields heldQueryFields
  have compareMemory := nativeLongCompareRun_memory allocations _ key query keySize querySize keyDigits queryDigits compare
  have acquireLifetime := nativeOwnedByteRun_library_lifetime allocations acquire.2.1
  have compareLifetime := nativeLongCompareRun_lifetime allocations _ key query keySize querySize keyDigits queryDigits compare
  refine ⟨pairs, compareEvents, acquire.1, compare, ?_, acquire.2.2, nativeByteStoreLE_valid heap heapValid key 8 (count + 1),
    pythonLongCompare_zero keySize querySize keyDigits queryDigits keyFields.representation queryFields.representation, ?_⟩
  · simpa only [List.map_append] using nativeByteLibraryLifetimeRun_append acquireLifetime compareLifetime
  · have expressions := compareMemory.2.1
    split at expressions <;> omega

end LNF.Reducible
