module

public import LNF.NativeLongRichPrelude

public section

/-! Distinct non-null exact-integer EQ, normal recursion room, ordinary build
without USE_STACKCHECK: normal recursion-field entry, same-type slot/long checks,
long_compare, Boolean INCREF, recursion exit, Bool check and result DECREF.
The whole return heap is derived from these effects. Error/subclass/Unicode
paths and installed thread/symbol/longRichCompareSymbol/ABI/binary binding remain separate. -/

set_option autoImplicit false
namespace LNF

theorem nativeByteBuffersDisjoint_symm (left right : NativeByteBuffer)
    (separate : NativeByteBuffersDisjoint left right) : NativeByteBuffersDisjoint right left := separate.symm

theorem nativeByteBuffersDisjoint_right_subrange (left owner view : NativeByteBuffer)
    (separate : NativeByteBuffersDisjoint left owner) (lower : owner.base ≤ view.base)
    (upper : view.base + view.bytes ≤ owner.base + owner.bytes) : NativeByteBuffersDisjoint left view := by
  unfold NativeByteBuffersDisjoint at separate ⊢
  omega

@[expose] def nativeLongEqualityPointer (difference : Int) (trueObject falseObject : Nat) : Nat :=
  if difference = 0 then trueObject else falseObject

@[expose] def nativeLongEqualityCode (difference : Int) : Nat := if difference = 0 then 1 else 0

theorem nativeLongEqualityPointer_code (difference : Int) (trueObject falseObject : Nat) (different : trueObject ≠ falseObject) :
    (if nativeLongEqualityPointer difference trueObject falseObject = trueObject then 1 else 0) = nativeLongEqualityCode difference := by
  by_cases zero : difference = 0 <;> simp [nativeLongEqualityPointer, nativeLongEqualityCode, zero, Ne.symm different]

structure NativeBooleanSingletonFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (trueObject falseObject boolType notImplemented trueCount falseCount : Nat) : Prop where
  trueRead : NativeOwnedByteRead allocations heap trueObject 8 trueCount
  falseRead : NativeOwnedByteRead allocations heap falseObject 8 falseCount
  trueType : NativeOwnedByteRead allocations heap (trueObject + 8) 8 boolType
  falseType : NativeOwnedByteRead allocations heap (falseObject + 8) 8 boolType
  truePositive : 0 < trueCount
  falsePositive : 0 < falseCount
  trueBound : trueCount + 1 < 2 ^ 63
  falseBound : falseCount + 1 < 2 ^ 63
  trueNonzero : trueObject ≠ 0
  falseNonzero : falseObject ≠ 0
  trueImplemented : trueObject ≠ notImplemented
  falseImplemented : falseObject ≠ notImplemented
  different : trueObject ≠ falseObject

theorem nativeBooleanSingletonFields_store_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (trueObject falseObject boolType notImplemented trueCount falseCount : Nat)
    (fields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount)
    (address width value : Nat)
    (trueSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨trueObject, 16⟩)
    (falseSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨falseObject, 16⟩) :
    NativeBooleanSingletonFields allocations (nativeByteStoreLE heap address width value) trueObject falseObject boolType notImplemented trueCount falseCount := by
  have trueCounter := nativeByteBuffersDisjoint_right_subrange ⟨address, width⟩ ⟨trueObject, 16⟩ ⟨trueObject, 8⟩ trueSeparate (Nat.le_refl _) (by change trueObject + 8 ≤ trueObject + 16; omega)
  have falseCounter := nativeByteBuffersDisjoint_right_subrange ⟨address, width⟩ ⟨falseObject, 16⟩ ⟨falseObject, 8⟩ falseSeparate (Nat.le_refl _) (by change falseObject + 8 ≤ falseObject + 16; omega)
  have trueType := nativeByteBuffersDisjoint_right_subrange ⟨address, width⟩ ⟨trueObject, 16⟩ ⟨trueObject + 8, 8⟩ trueSeparate (by change trueObject ≤ trueObject + 8; omega) (by change trueObject + 8 + 8 ≤ trueObject + 16; omega)
  have falseType := nativeByteBuffersDisjoint_right_subrange ⟨address, width⟩ ⟨falseObject, 16⟩ ⟨falseObject + 8, 8⟩ falseSeparate (by change falseObject ≤ falseObject + 8; omega) (by change falseObject + 8 + 8 ≤ falseObject + 16; omega)
  exact { fields with
    trueRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.trueRead trueCounter
    falseRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.falseRead falseCounter
    trueType := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.trueType trueType
    falseType := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.falseType falseType }

theorem nativeBooleanSingletonFields_selected (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (trueObject falseObject boolType notImplemented trueCount falseCount : Nat)
    (fields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount) (difference : Int) :
    let pointer := nativeLongEqualityPointer difference trueObject falseObject
    let count := if difference = 0 then trueCount else falseCount
    NativeOwnedByteRead allocations heap pointer 8 count ∧ NativeOwnedByteRead allocations heap (pointer + 8) 8 boolType ∧
      0 < count ∧ count + 1 < 2 ^ 63 ∧ pointer ≠ 0 ∧ pointer ≠ notImplemented := by
  by_cases zero : difference = 0
  · simpa only [nativeLongEqualityPointer, ite_eq_left zero] using
      And.intro fields.trueRead ⟨fields.trueType, fields.truePositive, fields.trueBound, fields.trueNonzero, fields.trueImplemented⟩
  · simpa only [nativeLongEqualityPointer, ite_eq_right zero] using
      And.intro fields.falseRead ⟨fields.falseType, fields.falsePositive, fields.falseBound, fields.falseNonzero, fields.falseImplemented⟩

structure NativeLongRichCompareGeometry (leftObject rightObject intType trueObject falseObject depthAddress limitAddress : Nat)
    (leftSize rightSize : Int) : Prop where
  limit : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨limitAddress, 4⟩
  leftType : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨leftObject + 8, 8⟩
  rightType : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨rightObject + 8, 8⟩
  richSlot : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨intType + 200, 8⟩
  typeFlags : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨intType + 168, 8⟩
  leftDigits : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨leftObject + 16, 8 + 4 * leftSize.natAbs⟩
  rightDigits : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨rightObject + 16, 8 + 4 * rightSize.natAbs⟩
  trueHeader : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨trueObject, 16⟩
  falseHeader : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨falseObject, 16⟩

theorem nativeByteCounts_interleaved_restore (heap : NativeByteHeap) (valid : NativeByteHeapValid heap)
    (depthAddress depth pointer count : Nat)
    (depthRead : nativeByteLoadLE heap depthAddress 4 = some depth) (countRead : nativeByteLoadLE heap pointer 8 = some count)
    (separate : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨pointer, 8⟩) :
    nativeByteStoreLE (nativeByteStoreLE (nativeByteStoreLE (nativeByteStoreLE heap depthAddress 4 (depth + 1)) pointer 8 (count + 1))
      depthAddress 4 depth) pointer 8 count = heap := by
  rw [nativeByteStoreLE_commute (nativeByteStoreLE heap depthAddress 4 (depth + 1)) pointer 8 (count + 1) depthAddress 4 depth
    (nativeByteBuffersDisjoint_symm _ _ separate)]
  rw [nativeByteStoreLE_overwrite heap depthAddress 4 (depth + 1) depth,
    nativeByteStoreLE_restores_count heap valid depthAddress 4 depth (Or.inl rfl) depthRead,
    nativeByteStoreLE_overwrite heap pointer 8 (count + 1) count,
    nativeByteStoreLE_restores_count heap valid pointer 8 count (Or.inr rfl) countRead]

inductive NativeLongRichCompareBoolRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) : Nat → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | normal (difference : Int) (pairs count : Nat) {entered returned leaving after : NativeByteHeap}
      {enterEvents dispatchEvents compareEvents returnEvents leaveEvents consumeEvents : List NativeByteMemoryEvent} :
      leftObject ≠ rightObject → leftObject ≠ 0 → rightObject ≠ 0 → trueObject ≠ falseObject →
      nativeLongEqualityPointer difference trueObject falseObject ≠ 0 → nativeLongEqualityPointer difference trueObject falseObject ≠ notImplemented → 0 < count →
      NativeRecursionEnterFastRun allocations heap depthAddress limitAddress depth limit entered enterEvents →
      NativeLongDispatchRun allocations entered leftObject rightObject intType longRichCompareSymbol flags dispatchEvents →
      NativeLongCompareRun allocations entered leftObject rightObject leftSize rightSize left right difference pairs compareEvents →
      NativeByteCountRun allocations entered (nativeLongEqualityPointer difference trueObject falseObject) 8 true count returned returnEvents →
      NativeByteCountRun allocations returned depthAddress 4 false (depth + 1) leaving leaveEvents →
      NativeOwnedByteRead allocations leaving (nativeLongEqualityPointer difference trueObject falseObject + 8) 8 boolType →
      NativeByteCountRun allocations leaving (nativeLongEqualityPointer difference trueObject falseObject) 8 false (count + 1) after consumeEvents →
      NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right
        (if nativeLongEqualityPointer difference trueObject falseObject = trueObject then 1 else 0) after
        (enterEvents ++ (dispatchEvents ++ (compareEvents ++ (returnEvents ++ (leaveEvents ++
          (.read (nativeLongEqualityPointer difference trueObject falseObject + 8) 8 boolType :: consumeEvents))))))

theorem nativeLongRichCompareBoolRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) {code : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right code after events) :
    NativeOwnedByteRun allocations events heap after ∧ events.length ≤ 22 + 2 * leftSize.natAbs := by
  cases run with
  | normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive enter dispatch compare acquire leave typeRead consume =>
    have first := nativeRecursionEnterFastRun_memory allocations heap depthAddress limitAddress depth limit enter
    have second := nativeLongDispatchRun_memory allocations _ leftObject rightObject intType longRichCompareSymbol flags dispatch
    have third := nativeLongCompareRun_memory allocations _ leftObject rightObject leftSize rightSize left right compare
    have fourth := nativeByteCountRun_memory allocations _ _ 8 acquire
    have fifth := nativeByteCountRun_memory allocations _ depthAddress 4 leave
    have sixth := nativeByteCountRun_memory allocations _ _ 8 consume
    refine ⟨nativeOwnedByteRun_append allocations first.1 (nativeOwnedByteRun_append allocations second.1
      (nativeOwnedByteRun_append allocations third.1 (nativeOwnedByteRun_append allocations fourth.1
      (nativeOwnedByteRun_append allocations fifth.1 (.next (.read typeRead) sixth.1))))), ?_⟩
    simp only [List.length_append, List.length_cons, first.2.1, second.2.1, fourth.2, fifth.2, sixth.2]
    have length := third.2.1
    split at length <;> omega

theorem nativeLongRichCompareBoolRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right)
    {code : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right code after events) :
    code ≤ 1 ∧ (code = 1 ↔ pythonLongValue leftSize left = pythonLongValue rightSize right) := by
  cases run with
  | normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive enter dispatch compare acquire leave typeRead consume =>
    rw [nativeLongEqualityPointer_code difference trueObject falseObject boolDifferent]
    have equality := nativeLongCompareRun_integer_equality allocations _ leftObject rightObject leftSize rightSize left right leftValid rightValid compare
    by_cases zero : difference = 0 <;> simp [nativeLongEqualityCode, zero, ← equality]

theorem nativeLongRichCompareBoolRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depthAddress limitAddress depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat)
    (different : leftObject ≠ rightObject) (leftNonzero : leftObject ≠ 0) (rightNonzero : rightObject ≠ 0)
    (depthRead : NativeOwnedByteRead allocations heap depthAddress 4 depth) (limitRead : NativeOwnedByteRead allocations heap limitAddress 4 limit)
    (room : depth + 1 ≤ limit) (limitBound : limit < 2 ^ 31)
    (dispatchFields : NativeLongDispatchFields allocations heap leftObject rightObject intType longRichCompareSymbol flags)
    (leftFields : NativeLongFields allocations heap leftObject leftSize left) (rightFields : NativeLongFields allocations heap rightObject rightSize right)
    (boolFields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount)
    (geometry : NativeLongRichCompareGeometry leftObject rightObject intType trueObject falseObject depthAddress limitAddress leftSize rightSize) :
    ∃ events, NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right
      (nativeLongEqualityCode (pythonLongCompare leftSize rightSize left right)) heap events := by
  let entered := nativeByteStoreLE heap depthAddress 4 (depth + 1)
  have enter := nativeRecursionEnterFastRun_exists allocations heap depthAddress limitAddress depth limit depthRead limitRead room limitBound geometry.limit
  have currentDispatch := nativeLongDispatchFields_store_frame allocations heap leftObject rightObject intType longRichCompareSymbol flags dispatchFields depthAddress 4 (depth + 1)
    geometry.leftType geometry.rightType geometry.richSlot geometry.typeFlags
  obtain ⟨dispatchEvents, dispatch⟩ := nativeLongDispatchRun_exists allocations entered leftObject rightObject intType longRichCompareSymbol flags currentDispatch
  have currentLeft := nativeLongFields_storeLE_frame allocations heap leftObject leftSize left leftFields depthAddress 4 (depth + 1) geometry.leftDigits
  have currentRight := nativeLongFields_storeLE_frame allocations heap rightObject rightSize right rightFields depthAddress 4 (depth + 1) geometry.rightDigits
  obtain ⟨pairs, compareEvents, compare⟩ := nativeLongCompareRun_exists allocations entered leftObject rightObject leftSize rightSize left right currentLeft currentRight
  let difference := pythonLongCompare leftSize rightSize left right
  let pointer := nativeLongEqualityPointer difference trueObject falseObject
  let count := if difference = 0 then trueCount else falseCount
  have selected := nativeBooleanSingletonFields_selected allocations heap trueObject falseObject boolType notImplemented trueCount falseCount boolFields difference
  have headerSeparate : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨pointer, 16⟩ := by
    by_cases zero : difference = 0
    · simpa only [pointer, nativeLongEqualityPointer, ite_eq_left zero] using geometry.trueHeader
    · simpa only [pointer, nativeLongEqualityPointer, ite_eq_right zero] using geometry.falseHeader
  have counterSeparate := nativeByteBuffersDisjoint_right_subrange ⟨depthAddress, 4⟩ ⟨pointer, 16⟩ ⟨pointer, 8⟩ headerSeparate (Nat.le_refl _) (by change pointer + 8 ≤ pointer + 16; omega)
  have typeSeparate := nativeByteBuffersDisjoint_right_subrange ⟨depthAddress, 4⟩ ⟨pointer, 16⟩ ⟨pointer + 8, 8⟩ headerSeparate (by change pointer ≤ pointer + 8; omega) (by change pointer + 8 + 8 ≤ pointer + 16; omega)
  have countEntered := nativeOwnedByteRead_storeLE_frame allocations heap depthAddress 4 (depth + 1) pointer 8 count selected.1 counterSeparate
  have typeEntered := nativeOwnedByteRead_storeLE_frame allocations heap depthAddress 4 (depth + 1) (pointer + 8) 8 boolType selected.2.1 typeSeparate
  have acquire := NativeByteCountRun.increase count (Or.inr rfl) countEntered selected.2.2.2.1
  let returned := nativeByteStoreLE entered pointer 8 (count + 1)
  have depthEntered : NativeOwnedByteRead allocations entered depthAddress 4 (depth + 1) :=
    ⟨depthRead.owned, (nativeRecursionEnterFastRun_memory allocations heap depthAddress limitAddress depth limit enter).2.2.1⟩
  have depthReturned := nativeOwnedByteRead_storeLE_frame allocations entered pointer 8 (count + 1) depthAddress 4 (depth + 1) depthEntered (nativeByteBuffersDisjoint_symm _ _ counterSeparate)
  have leave := NativeByteCountRun.decrease (depth + 1) (Or.inl rfl) depthReturned (by omega) (by change depth + 1 < 2 ^ 31; omega)
  let leaving := nativeByteStoreLE returned depthAddress 4 depth
  have counterReturned : NativeOwnedByteRead allocations returned pointer 8 (count + 1) :=
    ⟨countEntered.owned, by simpa only [nativeByteCountResult, ↓reduceIte] using (nativeByteCountRun_result allocations entered pointer 8 acquire).1⟩
  have counterLeaving := nativeOwnedByteRead_storeLE_frame allocations returned depthAddress 4 depth pointer 8 (count + 1) counterReturned counterSeparate
  have typeReturned := nativeOwnedByteRead_storeLE_frame allocations entered pointer 8 (count + 1) (pointer + 8) 8 boolType typeEntered
    (by change pointer + 8 ≤ pointer + 8 ∨ _; exact Or.inl (Nat.le_refl _))
  have typeLeaving := nativeOwnedByteRead_storeLE_frame allocations returned depthAddress 4 depth (pointer + 8) 8 boolType typeReturned typeSeparate
  have consume := NativeByteCountRun.decrease (count + 1) (Or.inr rfl) counterLeaving (by omega) selected.2.2.2.1
  have restored : nativeByteStoreLE leaving pointer 8 count = heap := nativeByteCounts_interleaved_restore heap heapValid depthAddress depth pointer count depthRead.observed selected.1.observed counterSeparate
  have actual := NativeLongRichCompareBoolRun.normal difference pairs count different leftNonzero rightNonzero boolFields.different
    selected.2.2.2.2.1 selected.2.2.2.2.2 selected.2.2.1 enter dispatch compare acquire leave typeLeaving consume
  simp only [Nat.add_sub_cancel] at actual
  rw [restored, nativeLongEqualityPointer_code difference trueObject falseObject boolFields.different] at actual
  exact ⟨_, actual⟩

theorem nativeLongRichCompareBoolRun_lifetime (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) {code : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right code after events) :
    NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) allocations after :=
  nativeOwnedByteRun_library_lifetime allocations (nativeLongRichCompareBoolRun_memory allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depthAddress limitAddress depth limit leftSize rightSize left right run).1

end LNF
