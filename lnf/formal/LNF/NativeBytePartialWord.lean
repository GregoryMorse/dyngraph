module

public import LNF.NativeByteWordBridge

public section

/-! Initialized little-endian words determine their component bytes.
Partial four-byte fields can therefore be framed through aligned word runs;
no final byte-field certificate is assumed. -/

set_option autoImplicit false
namespace LNF

theorem nativeByteLoadLE_initialized (heap : NativeByteHeap) (address width value : Nat)
    (observed : nativeByteLoadLE heap address width = some value) :
    ∀ offset, offset < width → ∃ byte, heap (address + offset) = some byte := by
  induction width generalizing address value with
  | zero => intro offset inside; omega
  | succ width ih =>
    cases first : heap address with
    | none => simp [nativeByteLoadLE, first] at observed
    | some low =>
      cases tail : nativeByteLoadLE heap (address + 1) width with
      | none => simp [nativeByteLoadLE, first, tail] at observed
      | some high =>
        intro offset inside
        cases offset with
        | zero => exact ⟨low, by simpa using first⟩
        | succ offset => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (address + 1) high tail offset (by omega)

theorem nativeByteLoadLE_exists (heap : NativeByteHeap) (address width : Nat)
    (initialized : ∀ offset, offset < width → ∃ byte, heap (address + offset) = some byte) :
    ∃ value, nativeByteLoadLE heap address width = some value := by
  induction width generalizing address with
  | zero => exact ⟨0, rfl⟩
  | succ width ih =>
    obtain ⟨low, first⟩ := initialized 0 (by omega)
    have rest : ∀ offset, offset < width → ∃ byte, heap (address + 1 + offset) = some byte := by
      intro offset inside
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using initialized (offset + 1) (by omega)
    obtain ⟨high, tail⟩ := ih (address + 1) rest
    have current : heap address = some low := by simpa using first
    exact ⟨low + 256 * high, by simp [nativeByteLoadLE, current, tail]⟩

theorem nativeByteStoreLE_preserves_initialized (heap : NativeByteHeap) (address width value other : Nat)
    (initialized : ∃ byte, heap other = some byte) : ∃ byte, nativeByteStoreLE heap address width value other = some byte := by
  induction width generalizing address value with
  | zero => exact initialized
  | succ width ih =>
    obtain ⟨byte, found⟩ := ih (address + 1) (value / 256)
    by_cases same : other = address
    · subst other; exact ⟨value % 256, by simp [nativeByteStoreLE, nativeByteStore]⟩
    · exact ⟨byte, (nativeByteStore_other _ address other value same).trans found⟩

theorem nativeByteStoreLE_load_initialized (heap : NativeByteHeap) (address width value start length oldValue : Nat)
    (observed : nativeByteLoadLE heap start length = some oldValue) :
    ∃ newValue, nativeByteLoadLE (nativeByteStoreLE heap address width value) start length = some newValue := by
  apply nativeByteLoadLE_exists
  intro offset inside
  exact nativeByteStoreLE_preserves_initialized heap address width value (start + offset) (nativeByteLoadLE_initialized heap start length oldValue observed offset inside)

theorem nativeByteLoadLE_same_bytes (before after : NativeByteHeap) (beforeValid : NativeByteHeapValid before) (afterValid : NativeByteHeapValid after)
    (address width value : Nat) (oldRead : nativeByteLoadLE before address width = some value) (newRead : nativeByteLoadLE after address width = some value) :
    ∀ offset, offset < width → after (address + offset) = before (address + offset) := by
  induction width generalizing address value with
  | zero => intro offset inside; omega
  | succ width ih =>
    cases oldFirst : before address with
    | none => simp [nativeByteLoadLE, oldFirst] at oldRead
    | some oldLow =>
      cases newFirst : after address with
      | none => simp [nativeByteLoadLE, newFirst] at newRead
      | some newLow =>
        cases oldTail : nativeByteLoadLE before (address + 1) width with
        | none => simp [nativeByteLoadLE, oldFirst, oldTail] at oldRead
        | some oldHigh =>
          cases newTail : nativeByteLoadLE after (address + 1) width with
          | none => simp [nativeByteLoadLE, newFirst, newTail] at newRead
          | some newHigh =>
            have oldBound := beforeValid address oldLow oldFirst
            have newBound := afterValid address newLow newFirst
            simp only [nativeByteLoadLE, oldFirst, oldTail, Option.bind_some, Option.map_some, Option.some.injEq] at oldRead
            simp only [nativeByteLoadLE, newFirst, newTail, Option.bind_some, Option.map_some, Option.some.injEq] at newRead
            have sameLow : newLow = oldLow := by omega
            have sameHigh : newHigh = oldHigh := by omega
            subst newLow
            subst newHigh
            intro offset inside
            cases offset with
            | zero => simpa using newFirst.trans oldFirst.symm
            | succ offset => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (address + 1) oldHigh oldTail newTail offset (by omega)

theorem nativeAlignedByteWordHeap_subread_frame (before after : NativeByteHeap) (beforeValid : NativeByteHeapValid before) (afterValid : NativeByteHeapValid after)
    (wordAddress word fieldAddress width : Nat) (aligned : wordAddress % 8 = 0)
    (oldWord : nativeByteLoadLE before wordAddress 8 = some word)
    (sameWord : nativeAlignedByteWordHeap after wordAddress = nativeAlignedByteWordHeap before wordAddress)
    (lower : wordAddress ≤ fieldAddress) (upper : fieldAddress + width ≤ wordAddress + 8) :
    nativeByteLoadLE after fieldAddress width = nativeByteLoadLE before fieldAddress width := by
  have newWord : nativeByteLoadLE after wordAddress 8 = some word := by
    rw [← nativeAlignedByteWordHeap_at after wordAddress aligned, sameWord, nativeAlignedByteWordHeap_at before wordAddress aligned]
    exact oldWord
  apply nativeByteLoadLE_frame
  intro address fieldLower fieldUpper
  have frame := nativeByteLoadLE_same_bytes before after beforeValid afterValid wordAddress 8 word oldWord newWord (address - wordAddress) (by omega)
  simpa only [Nat.add_sub_of_le (by omega : wordAddress ≤ address)] using frame

end LNF
