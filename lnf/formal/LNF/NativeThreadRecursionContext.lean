module

public import LNF.NativeAtomicByteMemory
public import LNF.NativeLongRichCompareBool

public section

/-! Pinned _PyThreadState_GET relaxed global load, SAME selected tstate depth
and interpreter pointer, then loaded-interpreter ceval limit. Thread interp
and depth offsets are conditional pointer8/int4 header offsets 16/32; runtime
component/ceval offsets stay ABI inputs. Atomic backend/GIL/concurrency and
installed global/field/symbol/compiler/ABI binding are not certified here. -/

set_option autoImplicit false
namespace LNF

structure NativeThreadRuntimeLayout where
  runtime : Nat
  gilstateOffset : Nat
  currentOffset : Nat
  cevalOffset : Nat

@[expose] def nativeRuntimeCurrentAddress (layout : NativeThreadRuntimeLayout) : Nat := layout.runtime + layout.gilstateOffset + layout.currentOffset

@[expose] def nativeThreadInterpreterAddress (tstate : Nat) : Nat := tstate + 16

@[expose] def nativeThreadRecursionDepthAddress (tstate : Nat) : Nat := tstate + 32

@[expose] def nativeInterpreterRecursionLimitAddress (layout : NativeThreadRuntimeLayout) (interpreter : Nat) : Nat := interpreter + layout.cevalOffset

inductive NativeCurrentThreadRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout) : Nat → List NativeAtomicByteEvent → Prop where
  | lookup (tstate : Nat) : NativeOwnedByteRead allocations heap (nativeRuntimeCurrentAddress layout) 8 tstate →
      nativeRuntimeCurrentAddress layout % 8 = 0 →
      NativeCurrentThreadRun allocations heap layout tstate [.loadRelaxed (nativeRuntimeCurrentAddress layout) tstate]

theorem nativeCurrentThreadRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout) (tstate : Nat)
    (read : NativeOwnedByteRead allocations heap (nativeRuntimeCurrentAddress layout) 8 tstate) (aligned : nativeRuntimeCurrentAddress layout % 8 = 0) :
    ∃ events, NativeCurrentThreadRun allocations heap layout tstate events := ⟨_, .lookup tstate read aligned⟩

theorem nativeCurrentThreadRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    {tstate : Nat} {events : List NativeAtomicByteEvent} (run : NativeCurrentThreadRun allocations heap layout tstate events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length = 1 ∧
      nativeByteLoadLE heap (nativeRuntimeCurrentAddress layout) 8 = some tstate := by
  cases run with
  | lookup read aligned => exact ⟨.next (.loadRelaxed read aligned) (.done allocations heap), rfl, read.observed⟩

structure NativeThreadRecursionFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) : Prop where
  currentRead : NativeOwnedByteRead allocations heap (nativeRuntimeCurrentAddress layout) 8 tstate
  currentAligned : nativeRuntimeCurrentAddress layout % 8 = 0
  tstateNonzero : tstate ≠ 0
  interpreterRead : NativeOwnedByteRead allocations heap (nativeThreadInterpreterAddress tstate) 8 interpreter
  interpreterNonzero : interpreter ≠ 0
  depthRead : NativeOwnedByteRead allocations heap (nativeThreadRecursionDepthAddress tstate) 4 depth
  limitRead : NativeOwnedByteRead allocations heap (nativeInterpreterRecursionLimitAddress layout interpreter) 4 limit

theorem nativeThreadRecursionFields_store_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) (fields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    (address width value : Nat)
    (currentSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨nativeRuntimeCurrentAddress layout, 8⟩)
    (interpreterSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨nativeThreadInterpreterAddress tstate, 8⟩)
    (depthSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨nativeThreadRecursionDepthAddress tstate, 4⟩)
    (limitSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨nativeInterpreterRecursionLimitAddress layout interpreter, 4⟩) :
    NativeThreadRecursionFields allocations (nativeByteStoreLE heap address width value) layout tstate interpreter depth limit :=
  { fields with
    currentRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.currentRead currentSeparate
    interpreterRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.interpreterRead interpreterSeparate
    depthRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 4 _ fields.depthRead depthSeparate
    limitRead := nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 4 _ fields.limitRead limitSeparate }

inductive NativeThreadRecursionEnterRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) : NativeByteHeap → List NativeAtomicByteEvent → Prop where
  | enter {after : NativeByteHeap} {currentEvents : List NativeAtomicByteEvent} {countEvents : List NativeByteMemoryEvent} :
      tstate ≠ 0 → interpreter ≠ 0 → NativeCurrentThreadRun allocations heap layout tstate currentEvents →
      NativeByteCountRun allocations heap (nativeThreadRecursionDepthAddress tstate) 4 true depth after countEvents →
      NativeOwnedByteRead allocations after (nativeThreadInterpreterAddress tstate) 8 interpreter →
      NativeOwnedByteRead allocations after (nativeInterpreterRecursionLimitAddress layout interpreter) 4 limit →
      depth + 1 ≤ limit → limit < 2 ^ 31 →
      NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit after
        (currentEvents ++ (countEvents.map nativeAtomicScalarEvent ++
          [nativeAtomicScalarEvent (.read (nativeThreadInterpreterAddress tstate) 8 interpreter),
            nativeAtomicScalarEvent (.read (nativeInterpreterRecursionLimitAddress layout interpreter) 4 limit)]))

theorem nativeThreadRecursionEnterRun_of_field_enter (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) (fields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    {after : NativeByteHeap} {fieldEvents : List NativeByteMemoryEvent}
    (run : NativeRecursionEnterFastRun allocations heap (nativeThreadRecursionDepthAddress tstate)
      (nativeInterpreterRecursionLimitAddress layout interpreter) depth limit after fieldEvents) :
    ∃ events, NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit after events := by
  cases run with
  | enter increment limitRead room bounded =>
    have current := NativeCurrentThreadRun.lookup tstate fields.currentRead fields.currentAligned
    have interpreterRead : NativeOwnedByteRead allocations after (nativeThreadInterpreterAddress tstate) 8 interpreter := by
      cases increment
      exact nativeOwnedByteRead_storeLE_frame allocations heap (nativeThreadRecursionDepthAddress tstate) 4 (depth + 1)
        (nativeThreadInterpreterAddress tstate) 8 interpreter fields.interpreterRead
        (by change tstate + 32 + 4 ≤ tstate + 16 ∨ tstate + 16 + 8 ≤ tstate + 32; right; omega)
    exact ⟨_, .enter fields.tstateNonzero fields.interpreterNonzero current increment interpreterRead limitRead room bounded⟩

theorem nativeThreadRecursionEnterRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) (fields : NativeThreadRecursionFields allocations heap layout tstate interpreter depth limit)
    (room : depth + 1 ≤ limit) (bounded : limit < 2 ^ 31)
    (separate : NativeByteBuffersDisjoint ⟨nativeThreadRecursionDepthAddress tstate, 4⟩ ⟨nativeInterpreterRecursionLimitAddress layout interpreter, 4⟩) :
    ∃ events, NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit
      (nativeByteStoreLE heap (nativeThreadRecursionDepthAddress tstate) 4 (depth + 1)) events := by
  have fast := nativeRecursionEnterFastRun_exists allocations heap _ _ depth limit fields.depthRead fields.limitRead room bounded separate
  exact nativeThreadRecursionEnterRun_of_field_enter allocations heap layout tstate interpreter depth limit fields fast

theorem nativeThreadRecursionEnterRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (layout : NativeThreadRuntimeLayout)
    (tstate interpreter depth limit : Nat) {after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeThreadRecursionEnterRun allocations heap layout tstate interpreter depth limit after events) :
    NativeAtomicByteRun allocations heap events allocations after ∧ events.length = 5 ∧
      nativeByteLoadLE after (nativeThreadInterpreterAddress tstate) 8 = some interpreter ∧
      nativeByteLoadLE after (nativeInterpreterRecursionLimitAddress layout interpreter) 4 = some limit ∧
      nativeByteLoadLE after (nativeThreadRecursionDepthAddress tstate) 4 = some (depth + 1) ∧ depth + 1 ≤ limit := by
  cases run with
  | enter nonzero interpreterNonzero current increment interpreterRead limitRead room bounded =>
    have first := nativeCurrentThreadRun_memory allocations heap layout current
    have second := nativeByteCountRun_memory allocations heap _ 4 increment
    have count := nativeByteCountRun_result allocations heap _ 4 increment
    have rest : NativeOwnedByteRun allocations
        [.read (nativeThreadInterpreterAddress tstate) 8 interpreter, .read (nativeInterpreterRecursionLimitAddress layout interpreter) 4 limit] _ _ :=
      .next (.read interpreterRead) (.next (.read limitRead) (.done _))
    exact ⟨nativeAtomicByteRun_append first.1 (nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations second.1)
      (nativeOwnedByteRun_atomic allocations rest)), by simp only [List.length_append, List.length_map, first.2.1, second.2]; rfl,
      interpreterRead.observed, limitRead.observed, by simpa only [nativeByteCountResult, ↓reduceIte] using count.1, room⟩

end LNF
