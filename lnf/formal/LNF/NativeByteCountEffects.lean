module

public import LNF.NativeBytePartialWord
public import LNF.NativeReferenceCount

public section

/-! Actual nonnegative signed-safe C int/Py_ssize_t counter read/store effects.
Four-byte recursion counters and eight-byte object counts retain their widths.
These arithmetic primitives do not execute a zero-reference deallocator. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeByteCountWidth (width : Nat) : Prop := width = 4 ∨ width = 8

@[expose] def nativeByteCountResult (adding : Bool) (count : Nat) : Nat := if adding then count + 1 else count - 1

theorem nativeByteStoreLE_count_load (heap : NativeByteHeap) (address width value : Nat) (allowed : NativeByteCountWidth width) :
    nativeByteLoadLE (nativeByteStoreLE heap address width value) address width = some (value % 2 ^ (8 * width)) := by
  rcases allowed with four | eight
  · subst width; exact nativeByteStoreLE_load4 heap address value
  · subst width; exact nativeByteStoreLE_load8 heap address value

theorem nativeByteCount_read_bound (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (address width count : Nat)
    (allowed : NativeByteCountWidth width) (observed : nativeByteLoadLE heap address width = some count) : count < 2 ^ (8 * width) := by
  have bound := nativeByteLoadLE_bound heap valid address width count observed
  rcases allowed with four | eight <;> subst width <;> simpa only [Nat.reducePow, Nat.reduceMul] using bound

inductive NativeByteCountRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width : Nat) :
    Bool → Nat → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | increase (count : Nat) : NativeByteCountWidth width → NativeOwnedByteRead allocations heap address width count →
      count + 1 < 2 ^ (8 * width - 1) →
      NativeByteCountRun allocations heap address width true count (nativeByteStoreLE heap address width (count + 1))
        [.read address width count, .store address width (count + 1)]
  | decrease (count : Nat) : NativeByteCountWidth width → NativeOwnedByteRead allocations heap address width count →
      0 < count → count < 2 ^ (8 * width - 1) →
      NativeByteCountRun allocations heap address width false count (nativeByteStoreLE heap address width (count - 1))
        [.read address width count, .store address width (count - 1)]

theorem nativeByteCountRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width : Nat)
    {adding : Bool} {count : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeByteCountRun allocations heap address width adding count after events) : NativeOwnedByteRun allocations events heap after ∧ events.length = 2 := by
  cases run with
  | increase count allowed read | decrease count allowed read => exact ⟨.next (.read read) (.next (.store heap address width _ read.owned) (.done _)), rfl⟩

theorem nativeByteCountRun_result (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width : Nat)
    {adding : Bool} {count : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeByteCountRun allocations heap address width adding count after events) :
    nativeByteLoadLE after address width = some (nativeByteCountResult adding count) ∧ nativeByteCountResult adding count < 2 ^ (8 * width - 1) := by
  cases run with
  | increase count allowed read bounded =>
    have wide : count + 1 < 2 ^ (8 * width) := by rcases allowed with four | eight <;> subst width <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at * <;> omega
    exact ⟨by simpa only [nativeByteCountResult, ↓reduceIte, Nat.mod_eq_of_lt wide] using nativeByteStoreLE_count_load heap address width (count + 1) allowed, bounded⟩
  | decrease count allowed read positive bounded =>
    have wide : count - 1 < 2 ^ (8 * width) := by rcases allowed with four | eight <;> subst width <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reducePow] at * <;> omega
    exact ⟨by simpa [nativeByteCountResult, Nat.mod_eq_of_lt wide] using nativeByteStoreLE_count_load heap address width (count - 1) allowed,
      by change count - 1 < 2 ^ (8 * width - 1); omega⟩

theorem nativeByteCountRun_outside (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width : Nat)
    {adding : Bool} {count : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeByteCountRun allocations heap address width adding count after events) (other : Nat)
    (outside : other < address ∨ address + width ≤ other) : after other = heap other := by
  cases run <;> exact nativeByteStoreLE_outside heap address width _ other outside

theorem nativeOwnedByteRead_frame (allocations : List NativeWordBuffer) (before after : NativeByteHeap) (address width value : Nat)
    (read : NativeOwnedByteRead allocations before address width value)
    (frame : ∀ other, address ≤ other → other < address + width → after other = before other) :
    NativeOwnedByteRead allocations after address width value :=
  ⟨read.owned, (nativeByteLoadLE_frame before after address width frame).trans read.observed⟩

theorem nativeByteStoreLE_restores_count (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (address width count : Nat)
    (allowed : NativeByteCountWidth width) (observed : nativeByteLoadLE heap address width = some count) :
    nativeByteStoreLE heap address width count = heap := by
  have bound := nativeByteCount_read_bound heap valid address width count allowed observed
  have newRead : nativeByteLoadLE (nativeByteStoreLE heap address width count) address width = some count := by
    rw [nativeByteStoreLE_count_load heap address width count allowed, Nat.mod_eq_of_lt bound]
  have newValid := nativeByteStoreLE_valid heap valid address width count
  funext other
  by_cases lower : address ≤ other
  · by_cases upper : other < address + width
    · have same := nativeByteLoadLE_same_bytes heap _ valid newValid address width count observed newRead (other - address) (by omega)
      simpa only [Nat.add_sub_of_le lower] using same
    · exact nativeByteStoreLE_outside heap address width count other (Or.inr (by omega))
  · exact nativeByteStoreLE_outside heap address width count other (Or.inl (by omega))

theorem nativeByteStoreLE_inside_independent (before after : NativeByteHeap) (address width value other : Nat)
    (lower : address ≤ other) (upper : other < address + width) :
    nativeByteStoreLE before address width value other = nativeByteStoreLE after address width value other := by
  induction width generalizing address value with
  | zero => omega
  | succ width ih =>
    by_cases same : other = address
    · subst other; simp only [nativeByteStoreLE, nativeByteStore, ↓reduceIte]
    · simp only [nativeByteStoreLE]
      rw [nativeByteStore_other _ address other _ same, nativeByteStore_other _ address other _ same]
      exact ih (address + 1) (value / 256) (by omega) (by omega)

theorem nativeByteStoreLE_overwrite (heap : NativeByteHeap) (address width first second : Nat) :
    nativeByteStoreLE (nativeByteStoreLE heap address width first) address width second = nativeByteStoreLE heap address width second := by
  funext other
  by_cases inside : address ≤ other ∧ other < address + width
  · exact nativeByteStoreLE_inside_independent _ heap address width second other inside.1 inside.2
  · have outside : other < address ∨ address + width ≤ other := by omega
    rw [nativeByteStoreLE_outside _ address width second other outside, nativeByteStoreLE_outside heap address width first other outside,
      nativeByteStoreLE_outside heap address width second other outside]

theorem nativeByteStoreLE_commute (heap : NativeByteHeap) (left leftWidth leftValue right rightWidth rightValue : Nat)
    (separate : NativeByteBuffersDisjoint ⟨left, leftWidth⟩ ⟨right, rightWidth⟩) :
    nativeByteStoreLE (nativeByteStoreLE heap left leftWidth leftValue) right rightWidth rightValue =
      nativeByteStoreLE (nativeByteStoreLE heap right rightWidth rightValue) left leftWidth leftValue := by
  change left + leftWidth ≤ right ∨ right + rightWidth ≤ left at separate
  funext other
  by_cases inLeft : left ≤ other ∧ other < left + leftWidth
  · have outsideRight : other < right ∨ right + rightWidth ≤ other := by omega
    rw [nativeByteStoreLE_outside _ right rightWidth rightValue other outsideRight]
    exact nativeByteStoreLE_inside_independent heap _ left leftWidth leftValue other inLeft.1 inLeft.2
  · have outsideLeft : other < left ∨ left + leftWidth ≤ other := by omega
    by_cases inRight : right ≤ other ∧ other < right + rightWidth
    · rw [nativeByteStoreLE_outside _ left leftWidth leftValue other outsideLeft]
      exact nativeByteStoreLE_inside_independent _ heap right rightWidth rightValue other inRight.1 inRight.2
    · have outsideRight : other < right ∨ right + rightWidth ≤ other := by omega
      rw [nativeByteStoreLE_outside _ right rightWidth rightValue other outsideRight, nativeByteStoreLE_outside heap left leftWidth leftValue other outsideLeft,
        nativeByteStoreLE_outside _ left leftWidth leftValue other outsideLeft, nativeByteStoreLE_outside heap right rightWidth rightValue other outsideRight]

theorem nativeByteCountRun_reference_word (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeByteCountRun allocations heap object 8 adding count after events)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer object)) (aligned : object % 8 = 0) (positive : 0 < count) :
    NativeReferenceCountRun allocations (nativeAlignedByteWordHeap heap) object adding count (nativeAlignedByteWordHeap after)
      (if adding then false else decide (count = 1))
      [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (nativeReferenceCountResult adding count))] := by
  cases run with
  | increase count allowed read bounded =>
    rw [nativeAlignedByteWordHeap_store heap object (count + 1) aligned]
    exact .incref count ⟨owned, by change 0 < 1; decide, by
      simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero, nativeAlignedByteWordHeap_at heap object aligned] using read.observed⟩ positive bounded
  | decrease count allowed read oldPositive bounded =>
    rw [nativeAlignedByteWordHeap_store heap object (count - 1) aligned]
    exact .decref count ⟨owned, by change 0 < 1; decide, by
      simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero, nativeAlignedByteWordHeap_at heap object aligned] using read.observed⟩ oldPositive bounded

end LNF
