module

public import LNF.NativeLongRichPrelude

public section

/-! Integer object ghost value derives from initialized size/digit BYTES,
without an arbitrary objectValue/equality oracle. Option decoding is total;
valid executed operands derive successful decoding. This ghost decoder is
not an additional C digit scan or a substitute for the actual comparison. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeLongMagnitudeFromBytes (heap : NativeByteHeap) (address : Nat) : Nat → Option Nat
  | 0 => some 0
  | count + 1 => (nativeByteLoadLE heap address 4).bind fun low =>
      (nativeLongMagnitudeFromBytes heap (address + 4) count).map fun high => low + pythonLongBase * high

@[expose] def nativeLongObjectValue (heap : NativeByteHeap) (object : Nat) : Option Int :=
  (nativeByteLoadLE heap (object + 16) 8).bind fun word =>
    let size := nativeSigned64Decode word
    (nativeLongMagnitudeFromBytes heap (object + 24) size.natAbs).map fun (magnitude : Nat) =>
      if size < 0 then -(magnitude : Int) else (magnitude : Int)

@[expose] def nativeLongDecodedValue (heap : NativeByteHeap) (object : Nat) : Int := (nativeLongObjectValue heap object).getD 0

theorem nativeLongMagnitudeFromBytes_fields (heap : NativeByteHeap) (address count : Nat) (digits : Nat → Nat)
    (reads : ∀ i, i < count → nativeByteLoadLE heap (address + 4 * i) 4 = some (digits i)) :
    nativeLongMagnitudeFromBytes heap address count = some (pythonLongMagnitude digits count) := by
  induction count generalizing address digits with
  | zero => rfl
  | succ count ih =>
    have low := reads 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at low
    have tail := ih (address + 4) (fun i => digits (i + 1)) (by
      intro i inside
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using reads (i + 1) (by omega))
    simp only [nativeLongMagnitudeFromBytes, low, Option.bind_some, tail, Option.map_some, pythonLongMagnitude]

theorem nativeLongObjectValue_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields allocations heap object size digits) : nativeLongObjectValue heap object = some (pythonLongValue size digits) := by
  have magnitude := nativeLongMagnitudeFromBytes_fields heap (object + 24) size.natAbs digits (by
    intro i inside; exact (fields.digitRead i inside).observed)
  simp only [nativeLongObjectValue, fields.sizeRead.observed, Option.bind_some,
    nativeSigned64Decode_encode size (pythonLongSize_signed64 size fields.sizeBound), magnitude, Option.map_some, pythonLongValue]

theorem nativeLongDecodedValue_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields allocations heap object size digits) : nativeLongDecodedValue heap object = pythonLongValue size digits := by
  rw [nativeLongDecodedValue, nativeLongObjectValue_fields allocations heap object size digits fields]
  rfl

theorem nativeLongDecodedValue_store_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields allocations heap object size digits) (address width value : Nat)
    (separate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨object + 16, 8 + 4 * size.natAbs⟩) :
    nativeLongObjectValue (nativeByteStoreLE heap address width value) object = nativeLongObjectValue heap object ∧
      nativeLongDecodedValue (nativeByteStoreLE heap address width value) object = nativeLongDecodedValue heap object := by
  have afterFields := nativeLongFields_storeLE_frame allocations heap object size digits fields address width value separate
  exact ⟨(nativeLongObjectValue_fields allocations _ object size digits afterFields).trans (nativeLongObjectValue_fields allocations heap object size digits fields).symm,
    (nativeLongDecodedValue_fields allocations _ object size digits afterFields).trans (nativeLongDecodedValue_fields allocations heap object size digits fields).symm⟩

theorem nativeLongCompareRun_decoded_equality (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (leftObject rightObject : Nat) (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftFields : NativeLongFields allocations heap leftObject leftSize left) (rightFields : NativeLongFields allocations heap rightObject rightSize right)
    {result : Int} {pairs : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongCompareRun allocations heap leftObject rightObject leftSize rightSize left right result pairs events) :
    result = 0 ↔ nativeLongDecodedValue heap leftObject = nativeLongDecodedValue heap rightObject := by
  rw [nativeLongDecodedValue_fields allocations heap leftObject leftSize left leftFields,
    nativeLongDecodedValue_fields allocations heap rightObject rightSize right rightFields]
  exact nativeLongCompareRun_integer_equality allocations heap leftObject rightObject leftSize rightSize left right leftFields.representation rightFields.representation run

end LNF
