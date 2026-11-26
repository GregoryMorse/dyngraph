module

public import LNF.NativeByteCountEffects
public import LNF.NativeLongCompare

public section

/-! Actual normal recursion-entry field effects (without USE_STACKCHECK),
and same-type non-null integer rich-slot dispatch/CHECK_BINOP reads. Physical
field addresses, symbols and function identity are a conditional upstream
profile. The loaded slot must equal the supplied pinned long_richcompare
code symbol; installed address-to-code, thread/TLS/interpreter-pointer and
ABI/source-binary binding remain open. -/

set_option autoImplicit false
namespace LNF

inductive NativeRecursionEnterFastRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (depthAddress limitAddress depth limit : Nat) : NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | enter {after : NativeByteHeap} {events : List NativeByteMemoryEvent} :
      NativeByteCountRun allocations heap depthAddress 4 true depth after events →
      NativeOwnedByteRead allocations after limitAddress 4 limit → depth + 1 ≤ limit → limit < 2 ^ 31 →
      NativeRecursionEnterFastRun allocations heap depthAddress limitAddress depth limit after
        (events ++ [.read limitAddress 4 limit])

theorem nativeRecursionEnterFastRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (depthAddress limitAddress depth limit : Nat)
    (depthRead : NativeOwnedByteRead allocations heap depthAddress 4 depth)
    (limitRead : NativeOwnedByteRead allocations heap limitAddress 4 limit)
    (room : depth + 1 ≤ limit) (bounded : limit < 2 ^ 31)
    (separate : NativeByteBuffersDisjoint ⟨depthAddress, 4⟩ ⟨limitAddress, 4⟩) :
    NativeRecursionEnterFastRun allocations heap depthAddress limitAddress depth limit
      (nativeByteStoreLE heap depthAddress 4 (depth + 1))
      [.read depthAddress 4 depth, .store depthAddress 4 (depth + 1), .read limitAddress 4 limit] := by
  have increment := NativeByteCountRun.increase depth (Or.inl rfl) depthRead (by change depth + 1 < 2 ^ 31; omega)
  have currentLimit := nativeOwnedByteRead_storeLE_frame allocations heap depthAddress 4 (depth + 1) limitAddress 4 limit limitRead separate
  exact .enter increment currentLimit room bounded

theorem nativeRecursionEnterFastRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (depthAddress limitAddress depth limit : Nat) {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeRecursionEnterFastRun allocations heap depthAddress limitAddress depth limit after events) :
    NativeOwnedByteRun allocations events heap after ∧ events.length = 3 ∧
      nativeByteLoadLE after depthAddress 4 = some (depth + 1) ∧ depth + 1 ≤ limit := by
  cases run with
  | enter increment limitRead room bounded =>
    have memory := nativeByteCountRun_memory allocations heap depthAddress 4 increment
    have result := nativeByteCountRun_result allocations heap depthAddress 4 increment
    exact ⟨nativeOwnedByteRun_append allocations memory.1 (.next (.read limitRead) (.done _)),
      by simp only [List.length_append, List.length_singleton, memory.2], by simpa only [nativeByteCountResult, ↓reduceIte] using result.1, room⟩

structure NativeLongDispatchFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags : Nat) : Prop where
  leftType : NativeOwnedByteRead allocations heap (leftObject + 8) 8 intType
  rightType : NativeOwnedByteRead allocations heap (rightObject + 8) 8 intType
  richSlot : NativeOwnedByteRead allocations heap (intType + 200) 8 longRichCompareSymbol
  typeFlags : NativeOwnedByteRead allocations heap (intType + 168) 8 flags
  typeNonzero : intType ≠ 0
  symbolNonzero : longRichCompareSymbol ≠ 0
  longSubclass : flags &&& (2 ^ 24) ≠ 0

inductive NativeLongDispatchRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags : Nat) : List NativeByteMemoryEvent → Prop where
  | dispatch : NativeLongDispatchFields allocations heap leftObject rightObject intType longRichCompareSymbol flags →
      NativeLongDispatchRun allocations heap leftObject rightObject intType longRichCompareSymbol flags
        [.read (rightObject + 8) 8 intType, .read (leftObject + 8) 8 intType,
          .read (leftObject + 8) 8 intType, .read (intType + 200) 8 longRichCompareSymbol,
          .read (leftObject + 8) 8 intType, .read (intType + 168) 8 flags,
          .read (rightObject + 8) 8 intType, .read (intType + 168) 8 flags]

theorem nativeLongDispatchRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags : Nat) (fields : NativeLongDispatchFields allocations heap leftObject rightObject intType longRichCompareSymbol flags) :
    ∃ events, NativeLongDispatchRun allocations heap leftObject rightObject intType longRichCompareSymbol flags events := ⟨_, .dispatch fields⟩

theorem nativeLongDispatchRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags : Nat) {events : List NativeByteMemoryEvent}
    (run : NativeLongDispatchRun allocations heap leftObject rightObject intType longRichCompareSymbol flags events) :
    NativeOwnedByteRun allocations events heap heap ∧ events.length = 8 ∧ longRichCompareSymbol ≠ 0 ∧ flags &&& (2 ^ 24) ≠ 0 := by
  cases run with
  | dispatch fields => exact ⟨.next (.read fields.rightType) (.next (.read fields.leftType)
      (.next (.read fields.leftType) (.next (.read fields.richSlot)
      (.next (.read fields.leftType) (.next (.read fields.typeFlags)
      (.next (.read fields.rightType) (.next (.read fields.typeFlags) (.done heap)))))))), rfl, fields.symbolNonzero, fields.longSubclass⟩

theorem nativeLongDispatchFields_store_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject intType longRichCompareSymbol flags : Nat) (fields : NativeLongDispatchFields allocations heap leftObject rightObject intType longRichCompareSymbol flags)
    (address width value : Nat)
    (leftSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨leftObject + 8, 8⟩)
    (rightSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨rightObject + 8, 8⟩)
    (slotSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨intType + 200, 8⟩)
    (flagsSeparate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨intType + 168, 8⟩) :
    NativeLongDispatchFields allocations (nativeByteStoreLE heap address width value) leftObject rightObject intType longRichCompareSymbol flags :=
  ⟨nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.leftType leftSeparate,
    nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.rightType rightSeparate,
    nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.richSlot slotSeparate,
    nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 8 _ fields.typeFlags flagsSeparate,
    fields.typeNonzero, fields.symbolNonzero, fields.longSubclass⟩

theorem nativeLongFields_storeLE_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits)
    (address width value : Nat) (separate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨object + 16, 8 + 4 * size.natAbs⟩) :
    NativeLongFields allocations (nativeByteStoreLE heap address width value) object size digits := by
  change address + width ≤ object + 16 ∨ object + 16 + (8 + 4 * size.natAbs) ≤ address at separate
  refine ⟨fields.representation, fields.sizeBound, nativeOwnedByteRead_storeLE_frame allocations heap address width value
    (object + 16) 8 _ fields.sizeRead ?_, ?_⟩
  · change address + width ≤ object + 16 ∨ object + 16 + 8 ≤ address; omega
  · intro i inside
    apply nativeOwnedByteRead_storeLE_frame allocations heap address width value _ 4 _ (fields.digitRead i inside)
    change address + width ≤ object + 24 + 4 * i ∨ object + 24 + 4 * i + 4 ≤ address
    omega

end LNF
