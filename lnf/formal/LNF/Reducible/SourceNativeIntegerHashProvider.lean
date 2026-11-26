module

public import LNF.NativeLongHashDispatch
public import LNF.Reducible.SourceNativeIntegerGraphAdd

public section

/-! Exact non-Unicode set_add_key gate then non-null integer hash dispatch.
The query hash is derived from the current owned size/digit bytes. General
Unicode/type-ready/hash-error and installed code/type/layout binding remain. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerHashedParameters (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) : NativeIntegerProbeParameters :=
  {p with hash := pythonLongHash (nativeLongDecodedValue heap p.queryPointer)}

inductive NativeIntegerHashProviderRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (longHashSymbol : Nat) : Int → List NativeByteMemoryEvent → Prop where
  | hash {result : Int} {events : List NativeByteMemoryEvent} :
      NativeOwnedByteRead allocations heap (p.queryPointer + 8) 8 p.intType → p.intType ≠ p.unicodeType →
      NativeLongHashDispatchRun allocations heap p.queryPointer p.intType longHashSymbol (p.sizes p.queryPointer) (p.digits p.queryPointer) result events →
      result ≠ -1 → NativeIntegerHashProviderRun allocations heap p longHashSymbol result
        (.read (p.queryPointer + 8) 8 p.intType :: events)

theorem nativeIntegerHashProviderRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (longHashSymbol : Nat)
    (dispatch : NativeLongHashDispatchFields allocations heap p.queryPointer p.intType longHashSymbol)
    (nonUnicode : p.intType ≠ p.unicodeType)
    (fields : NativeLongFields allocations heap p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer)) :
    ∃ events, NativeIntegerHashProviderRun allocations heap p longHashSymbol (nativeIntegerHashedParameters heap p).hash events ∧
      NativeOwnedByteRun allocations events heap heap ∧ events.length = 4 + pythonLongHashReadCount (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      events.length ≤ 7 + (p.sizes p.queryPointer).natAbs ∧ NativeSigned64Valid (nativeIntegerHashedParameters heap p).hash ∧ (nativeIntegerHashedParameters heap p).hash ≠ -1 := by
  obtain ⟨events, run, memory, exactReads, bound⟩ := nativeLongHashDispatchRun_exists allocations heap p.queryPointer p.intType longHashSymbol
    (p.sizes p.queryPointer) (p.digits p.queryPointer) dispatch fields
  have value := pythonLongHash_signed64 (nativeLongDecodedValue heap p.queryPointer)
  exact ⟨_, .hash dispatch.objectType nonUnicode run value.2, .next (.read dispatch.objectType) memory,
    by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, value⟩

end LNF.Reducible
