module

public import LNF.NativeThreadRecursionContext

public section

/-! SAME normal integer rich packet with actual relaxed current-thread and
post-depth-store interpreter-pointer reads retained in order. Recursion field
addresses derive from the loaded pointers and conditional layout. The prior
field packet is a proved projection; existence derives every phase internally.
Atomic backend/GIL/installed ABI, globals/code and error paths remain open. -/

set_option autoImplicit false
namespace LNF

theorem nativeThreadRecursionEnterRun_field_projection (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) {after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit after events) :
    ∃ fieldEvents, NativeRecursionEnterFastRun allocations heap (nativeThreadRecursionDepthAddress tstate)
      (nativeInterpreterRecursionLimitAddress layout interpreter) depth limit after fieldEvents := by
  cases run with
  | enter nonzero interpreterNonzero current increment interpreterRead limitRead room bounded => exact ⟨_, .enter increment limitRead room bounded⟩

inductive NativeThreadLongRichCompareBoolRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) : Nat → NativeByteHeap → List NativeAtomicByteEvent → Prop where
  | normal (difference : Int) (pairs count : Nat) {entered returned leaving after : NativeByteHeap}
      {enterEvents : List NativeAtomicByteEvent} {dispatchEvents compareEvents returnEvents leaveEvents consumeEvents : List NativeByteMemoryEvent} :
      leftObject ≠ rightObject → leftObject ≠ 0 → rightObject ≠ 0 → trueObject ≠ falseObject →
      nativeLongEqualityPointer difference trueObject falseObject ≠ 0 → nativeLongEqualityPointer difference trueObject falseObject ≠ notImplemented → 0 < count →
      NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit entered enterEvents →
      NativeLongDispatchRun allocations entered leftObject rightObject intType longRichCompareSymbol flags dispatchEvents →
      NativeLongCompareRun allocations entered leftObject rightObject leftSize rightSize left right difference pairs compareEvents →
      NativeByteCountRun allocations entered (nativeLongEqualityPointer difference trueObject falseObject) 8 true count returned returnEvents →
      NativeByteCountRun allocations returned (nativeThreadRecursionDepthAddress tstate) 4 false (depth + 1) leaving leaveEvents →
      NativeOwnedByteRead allocations leaving (nativeLongEqualityPointer difference trueObject falseObject + 8) 8 boolType →
      NativeByteCountRun allocations leaving (nativeLongEqualityPointer difference trueObject falseObject) 8 false (count + 1) after consumeEvents →
      NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right
        (if nativeLongEqualityPointer difference trueObject falseObject = trueObject then 1 else 0) after
        (enterEvents ++ ((dispatchEvents ++ (compareEvents ++ (returnEvents ++ (leaveEvents ++
          (.read (nativeLongEqualityPointer difference trueObject falseObject + 8) 8 boolType :: consumeEvents))))).map nativeAtomicScalarEvent))

theorem nativeThreadLongRichCompareBoolRun_of_field_run (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat)
    (fields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    {code : Nat} {after : NativeByteHeap} {fieldEvents : List NativeByteMemoryEvent}
    (run : NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented
      (nativeThreadRecursionDepthAddress tstate) (nativeInterpreterRecursionLimitAddress layout interpreter) depth limit leftSize rightSize left right code after fieldEvents) :
    ∃ events, NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right code after events := by
  cases run with
  | normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive enter dispatch compare acquire leave typeRead consume =>
    obtain ⟨enterEvents, threadEnter⟩ := nativeThreadRecursionEnterRun_of_field_enter allocations heap layout tstate interpreter depth limit fields enter
    exact ⟨_, .normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive threadEnter dispatch compare acquire leave typeRead consume⟩

theorem nativeThreadLongRichCompareBoolRun_field_projection (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) {code : Nat} {after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right code after events) :
    ∃ fieldEvents, NativeLongRichCompareBoolRun allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented
      (nativeThreadRecursionDepthAddress tstate) (nativeInterpreterRecursionLimitAddress layout interpreter) depth limit leftSize rightSize left right code after fieldEvents := by
  cases run with
  | normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive enter dispatch compare acquire leave typeRead consume =>
    obtain ⟨enterEvents, fast⟩ := nativeThreadRecursionEnterRun_field_projection allocations heap layout tstate interpreter depth limit enter
    exact ⟨_, .normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive fast dispatch compare acquire leave typeRead consume⟩

theorem nativeThreadLongRichCompareBoolRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat) {code : Nat} {after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right code after events) :
    NativeAtomicByteRun allocations heap events allocations after ∧ events.length ≤ 24 + 2 * leftSize.natAbs := by
  cases run with
  | normal difference pairs count different leftNonzero rightNonzero boolDifferent resultNonzero implemented positive enter dispatch compare acquire leave typeRead consume =>
    have first := nativeThreadRecursionEnterRun_memory allocations heap layout tstate interpreter depth limit enter
    have second := nativeLongDispatchRun_memory allocations _ leftObject rightObject intType longRichCompareSymbol flags dispatch
    have third := nativeLongCompareRun_memory allocations _ leftObject rightObject leftSize rightSize left right compare
    have fourth := nativeByteCountRun_memory allocations _ _ 8 acquire
    have fifth := nativeByteCountRun_memory allocations _ _ 4 leave
    have sixth := nativeByteCountRun_memory allocations _ _ 8 consume
    have rest := nativeOwnedByteRun_append allocations second.1 (nativeOwnedByteRun_append allocations third.1
      (nativeOwnedByteRun_append allocations fourth.1 (nativeOwnedByteRun_append allocations fifth.1 (.next (.read typeRead) sixth.1))))
    refine ⟨nativeAtomicByteRun_append first.1 (nativeOwnedByteRun_atomic allocations rest), ?_⟩
    simp only [List.length_append, List.length_map, List.length_cons, first.2.1, second.2.1, fourth.2, fifth.2, sixth.2]
    have length := third.2.1
    split at length <;> omega

theorem nativeThreadLongRichCompareBoolRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right)
    {code : Nat} {after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right code after events) :
    code ≤ 1 ∧ (code = 1 ↔ pythonLongValue leftSize left = pythonLongValue rightSize right) := by
  obtain ⟨fieldEvents, actual⟩ := nativeThreadLongRichCompareBoolRun_field_projection allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right run
  exact nativeLongRichCompareBoolRun_result allocations heap leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented _ _ depth limit leftSize rightSize left right leftValid rightValid actual

theorem nativeThreadLongRichCompareBoolRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount depth limit : Nat)
    (leftSize rightSize : Int) (left right : Nat → Nat)
    (threadFields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    (different : leftObject ≠ rightObject) (leftNonzero : leftObject ≠ 0) (rightNonzero : rightObject ≠ 0)
    (room : depth + 1 ≤ limit) (limitBound : limit < 2 ^ 31)
    (dispatchFields : NativeLongDispatchFields allocations heap leftObject rightObject intType longRichCompareSymbol flags)
    (leftFields : NativeLongFields allocations heap leftObject leftSize left) (rightFields : NativeLongFields allocations heap rightObject rightSize right)
    (boolFields : NativeBooleanSingletonFields allocations heap trueObject falseObject boolType notImplemented trueCount falseCount)
    (geometry : NativeLongRichCompareGeometry leftObject rightObject intType trueObject falseObject (nativeThreadRecursionDepthAddress tstate)
      (nativeInterpreterRecursionLimitAddress layout interpreter) leftSize rightSize) :
    ∃ events, NativeThreadLongRichCompareBoolRun allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right
      (nativeLongEqualityCode (pythonLongCompare leftSize rightSize left right)) heap events := by
  obtain ⟨fieldEvents, fieldRun⟩ := nativeLongRichCompareBoolRun_exists allocations heap heapValid leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented trueCount falseCount _ _ depth limit leftSize rightSize left right
    different leftNonzero rightNonzero threadFields.depthRead threadFields.limitRead room limitBound dispatchFields leftFields rightFields boolFields geometry
  exact nativeThreadLongRichCompareBoolRun_of_field_run allocations heap layout tstate interpreter leftObject rightObject intType longRichCompareSymbol flags trueObject falseObject boolType notImplemented depth limit leftSize rightSize left right threadFields fieldRun

end LNF
