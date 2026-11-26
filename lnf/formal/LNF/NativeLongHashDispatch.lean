module

public import LNF.NativeLongHash

public section

/-! Non-null PyObject_Hash dispatch to the pinned integer hash body.
Under the conditional pointer8/header24 type layout, tp_hash is at type+120.
Both slot occurrences are retained. Supplied code-symbol identity is an
upstream profile input, not an installed address-to-code/ABI certificate. -/

set_option autoImplicit false
namespace LNF

structure NativeLongHashDispatchFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object intType longHashSymbol : Nat) : Prop where
  objectType : NativeOwnedByteRead allocations heap (object + 8) 8 intType
  hashSlot : NativeOwnedByteRead allocations heap (intType + 120) 8 longHashSymbol
  objectNonzero : object ≠ 0
  typeNonzero : intType ≠ 0
  symbolNonzero : longHashSymbol ≠ 0

inductive NativeLongHashDispatchRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object intType longHashSymbol : Nat) (size : Int) (digits : Nat → Nat) : Int → List NativeByteMemoryEvent → Prop where
  | dispatch {result : Int} {bodyEvents : List NativeByteMemoryEvent} :
      NativeLongHashDispatchFields allocations heap object intType longHashSymbol →
      NativeLongHashBodyRun allocations heap object size digits result bodyEvents →
      NativeLongHashDispatchRun allocations heap object intType longHashSymbol size digits result
        (.read (object + 8) 8 intType :: .read (intType + 120) 8 longHashSymbol :: .read (intType + 120) 8 longHashSymbol :: bodyEvents)

theorem nativeLongHashDispatchRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object intType longHashSymbol : Nat) (size : Int) (digits : Nat → Nat) {result : Int} {events : List NativeByteMemoryEvent}
    (run : NativeLongHashDispatchRun allocations heap object intType longHashSymbol size digits result events) :
    NativeOwnedByteRun allocations events heap heap ∧ events.length = 3 + pythonLongHashReadCount size digits ∧
      events.length ≤ 6 + size.natAbs ∧ longHashSymbol ≠ 0 := by
  cases run with
  | dispatch fields body =>
    have memory := nativeLongHashBodyRun_memory allocations heap object body
    exact ⟨.next (.read fields.objectType) (.next (.read fields.hashSlot) (.next (.read fields.hashSlot) memory.1)),
      by simp only [List.length_cons, memory.2.1]; omega, by simp only [List.length_cons]; omega, fields.symbolNonzero⟩

theorem nativeLongHashDispatchRun_value (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object intType longHashSymbol : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits)
    {result : Int} {events : List NativeByteMemoryEvent}
    (run : NativeLongHashDispatchRun allocations heap object intType longHashSymbol size digits result events) :
    result = pythonLongHash (nativeLongDecodedValue heap object) ∧ NativeSigned64Valid result ∧ result ≠ -1 := by
  cases run with
  | dispatch dispatch body => exact nativeLongHashBodyRun_value allocations heap object size digits fields body

theorem nativeLongHashDispatchRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object intType longHashSymbol : Nat) (size : Int) (digits : Nat → Nat)
    (dispatch : NativeLongHashDispatchFields allocations heap object intType longHashSymbol)
    (fields : NativeLongFields allocations heap object size digits) :
    ∃ events, NativeLongHashDispatchRun allocations heap object intType longHashSymbol size digits (pythonLongHash (nativeLongDecodedValue heap object)) events ∧
      NativeOwnedByteRun allocations events heap heap ∧ events.length = 3 + pythonLongHashReadCount size digits ∧ events.length ≤ 6 + size.natAbs := by
  obtain ⟨result, bodyEvents, body, same, bodyMemory, exactReads, readBound, signed, notError⟩ := nativeLongHashBodyRun_exists allocations heap object size digits fields
  subst result
  have run := NativeLongHashDispatchRun.dispatch dispatch body
  have memory := nativeLongHashDispatchRun_memory allocations heap object intType longHashSymbol size digits run
  exact ⟨_, run, memory.1, memory.2.1, memory.2.2.1⟩

end LNF
