module

import LNF.NativeWordOwnership
public import LNF.PythonSetProbe

public section

/-! Two native 64-bit words encode the pinned setentry key pointer and signed
cached hash. NULL/zero, dummy with hash -1 and active payloads are distinct. Stable object
value/type/hash inputs are ordinary physical representation, not lookup answers.
Native integer/protocol/refcount/vendor implementation remains separate. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u}

@[expose] def NativeSigned64Valid (value : Int) : Prop := -(2 ^ 63 : Int) ≤ value ∧ value < (2 ^ 63 : Int)

@[expose] def nativeSigned64Encode (value : Int) : Nat :=
  if value < 0 then ((2 ^ 64 : Int) + value).toNat else value.toNat

@[expose] def nativeSigned64Decode (word : Nat) : Int :=
  if word < 2 ^ 63 then (word : Int) else (word : Int) - (2 ^ 64 : Int)

theorem nativeSigned64Encode_bound (value : Int) (valid : NativeSigned64Valid value) : nativeSigned64Encode value < 2 ^ 64 := by
  change -9223372036854775808 ≤ value ∧ value < 9223372036854775808 at valid
  unfold nativeSigned64Encode
  split <;> simp only [Int.reducePow, Nat.reducePow] <;> omega

theorem nativeSigned64Decode_encode (value : Int) (valid : NativeSigned64Valid value) : nativeSigned64Decode (nativeSigned64Encode value) = value := by
  change -9223372036854775808 ≤ value ∧ value < 9223372036854775808 at valid
  unfold nativeSigned64Encode nativeSigned64Decode
  split <;> simp only [Int.reducePow, Nat.reducePow] <;> split <;> omega

theorem nativeSigned64Encode_minus_one : nativeSigned64Encode (-1) = 2 ^ 64 - 1 := by decide

theorem nativeSigned64Decode_valid (word : Nat) (bounded : word < 2 ^ 64) : NativeSigned64Valid (nativeSigned64Decode word) := by
  unfold NativeSigned64Valid nativeSigned64Decode
  simp only [Int.reducePow, Nat.reducePow] at bounded ⊢
  split <;> omega

theorem nativeSigned64Encode_decode (word : Nat) (bounded : word < 2 ^ 64) : nativeSigned64Encode (nativeSigned64Decode word) = word := by
  unfold nativeSigned64Decode nativeSigned64Encode
  simp only [Int.reducePow, Nat.reducePow] at bounded ⊢
  split <;> split <;> omega

@[expose] def nativeSetEntryWords (dummy : Nat) : PythonSetProbeEntry V → Nat × Nat
  | .empty => (0, 0)
  | .dummy => (dummy, 2 ^ 64 - 1)
  | .active _ pointer cached => (pointer, nativeSigned64Encode cached)

@[expose] def nativeSetEntryDecode (dummy : Nat) (objectValue : Nat → V) (pointer cached : Nat) : Option (PythonSetProbeEntry V) :=
  if pointer = 0 then if cached = 0 then some .empty else none
  else if pointer = dummy then if cached = 2 ^ 64 - 1 then some .dummy else none
  else if cached = 2 ^ 64 - 1 then none else some (.active (objectValue pointer) pointer (nativeSigned64Decode cached))

@[expose] def NativeSetEntryValid (dummy : Nat) (objectValue : Nat → V) : PythonSetProbeEntry V → Prop
  | .empty | .dummy => True
  | .active key pointer cached =>
      0 < pointer ∧ pointer < 2 ^ 64 ∧ pointer ≠ dummy ∧ objectValue pointer = key ∧ NativeSigned64Valid cached ∧ cached ≠ -1

theorem nativeSetEntryWords_bound (dummy : Nat) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (entry : PythonSetProbeEntry V) (valid : NativeSetEntryValid dummy objectValue entry) :
    (nativeSetEntryWords dummy entry).1 < 2 ^ 64 ∧ (nativeSetEntryWords dummy entry).2 < 2 ^ 64 := by
  cases entry with
  | empty => exact ⟨by change 0 < 2 ^ 64; decide, by change 0 < 2 ^ 64; decide⟩
  | dummy => exact ⟨dummyBound, by change 2 ^ 64 - 1 < 2 ^ 64; decide⟩
  | active key pointer cached => exact ⟨valid.2.1, nativeSigned64Encode_bound cached valid.2.2.2.2.1⟩

theorem nativeSetEntryDecode_words (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V)
    (entry : PythonSetProbeEntry V) (valid : NativeSetEntryValid dummy objectValue entry) :
    nativeSetEntryDecode dummy objectValue (nativeSetEntryWords dummy entry).1 (nativeSetEntryWords dummy entry).2 = some entry := by
  cases entry with
  | empty => simp [nativeSetEntryDecode, nativeSetEntryWords]
  | dummy => simp [nativeSetEntryDecode, nativeSetEntryWords, Nat.ne_of_gt dummyPositive]
  | active key pointer cached =>
    have different : nativeSigned64Encode cached ≠ 2 ^ 64 - 1 := by
      intro same
      have decoded := nativeSigned64Decode_encode cached valid.2.2.2.2.1
      rw [same] at decoded
      have minusOne := nativeSigned64Decode_encode (-1) (by unfold NativeSigned64Valid; decide)
      rw [nativeSigned64Encode_minus_one] at minusOne
      exact valid.2.2.2.2.2 (decoded.symm.trans minusOne)
    simp only [nativeSetEntryWords, nativeSetEntryDecode, ite_eq_right (Nat.ne_of_gt valid.1), ite_eq_right valid.2.2.1,
      ite_eq_right different, nativeSigned64Decode_encode cached valid.2.2.2.2.1, valid.2.2.2.1]

theorem nativeSetEntryDecode_valid (dummy : Nat) (objectValue : Nat → V) (pointer cached : Nat)
    (pointerBound : pointer < 2 ^ 64) (cacheBound : cached < 2 ^ 64) (entry : PythonSetProbeEntry V)
    (decoded : nativeSetEntryDecode dummy objectValue pointer cached = some entry) : NativeSetEntryValid dummy objectValue entry := by
  unfold nativeSetEntryDecode at decoded
  split at decoded
  · split at decoded
    · cases decoded; trivial
    · cases decoded
  · rename_i nonzero
    split at decoded
    · split at decoded
      · cases decoded; trivial
      · cases decoded
    · rename_i notDummy
      split at decoded
      · cases decoded
      · rename_i notSentinel
        cases decoded
        refine ⟨by omega, pointerBound, notDummy, rfl, nativeSigned64Decode_valid cached cacheBound, ?_⟩
        intro minusOne
        have encoded := nativeSigned64Encode_decode cached cacheBound
        rw [minusOne, nativeSigned64Encode_minus_one] at encoded
        exact notSentinel encoded.symm

end LNF
