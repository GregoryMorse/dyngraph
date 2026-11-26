module

public import LNF.NativeByteMemory

public section

/-! Signed-safe nonnegative C int count operations use actual four-byte
little-endian initialized loads/stores. No signed overflow is silently wrapped;
generation birth/global count accounting and installed C ABI remain separate. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeSigned32Valid (value : Int) : Prop := -(2 ^ 31 : Int) ≤ value ∧ value < (2 ^ 31 : Int)

def nativeSigned32Encode (value : Int) : Nat :=
  if value < 0 then ((2 ^ 32 : Int) + value).toNat else value.toNat

@[expose] def nativeSigned32Decode (word : Nat) : Int :=
  if word < 2 ^ 31 then (word : Int) else (word : Int) - (2 ^ 32 : Int)

theorem nativeSigned32Encode_bound (value : Int) (valid : NativeSigned32Valid value) : nativeSigned32Encode value < 2 ^ 32 := by
  unfold NativeSigned32Valid at valid
  unfold nativeSigned32Encode
  split <;> simp only [Int.reducePow, Nat.reducePow] at * <;> omega

theorem nativeSigned32Decode_encode (value : Int) (valid : NativeSigned32Valid value) : nativeSigned32Decode (nativeSigned32Encode value) = value := by
  unfold NativeSigned32Valid at valid
  unfold nativeSigned32Encode nativeSigned32Decode
  split <;> simp only [Int.reducePow, Nat.reducePow] at * <;> split <;> omega

theorem nativeSigned32Decode_nonnegative (word : Nat) (bounded : word < 2 ^ 31) : nativeSigned32Decode word = (word : Int) := by
  simp [nativeSigned32Decode, bounded]

inductive NativeInt32IncrementRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat) :
    NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | increment : NativeOwnedByteRead allocations heap address 4 count → count + 1 < 2 ^ 31 →
      NativeInt32IncrementRun allocations heap address count (nativeByteStoreLE heap address 4 (count + 1))
        [.read address 4 count, .store address 4 (count + 1)]

theorem nativeInt32IncrementRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    (owned : NativeByteOwns allocations ⟨address, 4⟩) (observed : nativeByteLoadLE heap address 4 = some count) (bounded : count + 1 < 2 ^ 31) :
    NativeInt32IncrementRun allocations heap address count (nativeByteStoreLE heap address 4 (count + 1))
      [.read address 4 count, .store address 4 (count + 1)] := .increment ⟨owned, observed⟩ bounded

theorem nativeInt32IncrementRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    {after : NativeByteHeap} {events : List NativeByteMemoryEvent} (run : NativeInt32IncrementRun allocations heap address count after events) :
    NativeOwnedByteRun allocations events heap after ∧ events.length = 2 := by
  cases run with
  | increment read bounded => exact ⟨.next (.read read) (.next (.store heap address 4 (count + 1) read.owned) (.done _)), rfl⟩

theorem nativeInt32IncrementRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    {after : NativeByteHeap} {events : List NativeByteMemoryEvent} (run : NativeInt32IncrementRun allocations heap address count after events) :
    nativeByteLoadLE after address 4 = some (count + 1) ∧ nativeSigned32Decode (count + 1) = ((count + 1 : Nat) : Int) := by
  cases run with
  | increment read bounded =>
    have wide : count + 1 < 2 ^ 32 := by simp only [Nat.reducePow] at bounded ⊢; omega
    exact ⟨by simpa only [Nat.mod_eq_of_lt wide] using nativeByteStoreLE_load4 heap address (count + 1), nativeSigned32Decode_nonnegative _ bounded⟩

theorem nativeInt32IncrementRun_word_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    {after : NativeByteHeap} {events : List NativeByteMemoryEvent} (run : NativeInt32IncrementRun allocations heap address count after events)
    (kept : NativeWordBuffer) (separate : NativeByteBuffersDisjoint ⟨address, 4⟩ ⟨kept.base, 8 * kept.words⟩)
    (word : Nat) (member : NativeWordMember kept word) : nativeByteWordHeap after word = nativeByteWordHeap heap word := by
  cases run
  exact nativeByteStoreLE_word_frame heap address 4 (count + 1) kept separate word member

inductive NativeInt32PositiveDecrementRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address : Nat) :
    Nat → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | zero : NativeOwnedByteRead allocations heap address 4 0 →
      NativeInt32PositiveDecrementRun allocations heap address 0 heap [.read address 4 0]
  | positive (count : Nat) : NativeOwnedByteRead allocations heap address 4 count → 0 < count → count < 2 ^ 31 →
      NativeInt32PositiveDecrementRun allocations heap address count (nativeByteStoreLE heap address 4 (count - 1))
        [.read address 4 count, .read address 4 count, .store address 4 (count - 1)]

theorem nativeInt32PositiveDecrementRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    (read : NativeOwnedByteRead allocations heap address 4 count) (bounded : count < 2 ^ 31) :
    ∃ after events, NativeInt32PositiveDecrementRun allocations heap address count after events := by
  cases count with
  | zero => exact ⟨heap, _, .zero read⟩
  | succ count => exact ⟨_, _, .positive _ read (by omega) bounded⟩

theorem nativeInt32PositiveDecrementRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    {after : NativeByteHeap} {events : List NativeByteMemoryEvent} (run : NativeInt32PositiveDecrementRun allocations heap address count after events) :
    NativeOwnedByteRun allocations events heap after ∧ events.length = (if count = 0 then 1 else 3) := by
  cases run with
  | zero read => exact ⟨.next (.read read) (.done _), rfl⟩
  | positive count read positive bounded => exact ⟨.next (.read read) (.next (.read read) (.next (.store heap address 4 (count - 1) read.owned) (.done _))), by simp [Nat.ne_of_gt positive]⟩

theorem nativeInt32PositiveDecrementRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address count : Nat)
    {after : NativeByteHeap} {events : List NativeByteMemoryEvent} (run : NativeInt32PositiveDecrementRun allocations heap address count after events) :
    nativeByteLoadLE after address 4 = some (count - 1) := by
  cases run with
  | zero read => exact read.observed
  | positive count read positive bounded =>
    have wide : count - 1 < 2 ^ 32 := by simp only [Nat.reducePow] at bounded ⊢; omega
    simpa only [Nat.mod_eq_of_lt wide] using nativeByteStoreLE_load4 heap address (count - 1)

end LNF
