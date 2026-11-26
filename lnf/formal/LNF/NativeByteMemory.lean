module

public import LNF.NativeWordAccess

public section

/-! Conditional little-endian byte effects, with initialized bytes represented
explicitly. Four-byte int operations update four bytes; arbitrary separate
eight-byte word clients are framed by actual byte ranges. This is a primitive
memory/encoding boundary, not a compiler/allocator/installed ABI certificate. -/

set_option autoImplicit false
namespace LNF

abbrev NativeByteHeap := Nat → Option Nat

structure NativeByteBuffer where
  base : Nat
  bytes : Nat

@[expose] def NativeByteBuffersDisjoint (left right : NativeByteBuffer) : Prop :=
  left.base + left.bytes ≤ right.base ∨ right.base + right.bytes ≤ left.base

@[expose] def NativeByteHeapValid (heap : NativeByteHeap) : Prop := ∀ address value, heap address = some value → value < 256

@[expose] def nativeByteStore (heap : NativeByteHeap) (address value : Nat) : NativeByteHeap :=
  fun other => if other = address then some (value % 256) else heap other

@[expose] def nativeByteStoreLE (heap : NativeByteHeap) (address : Nat) : Nat → Nat → NativeByteHeap
  | 0, _ => heap
  | width + 1, value => nativeByteStore (nativeByteStoreLE heap (address + 1) width (value / 256)) address value

@[expose] def nativeByteLoadLE (heap : NativeByteHeap) (address : Nat) : Nat → Option Nat
  | 0 => some 0
  | width + 1 => (heap address).bind fun low => (nativeByteLoadLE heap (address + 1) width).map fun high => low + 256 * high

theorem nativeByteStore_other (heap : NativeByteHeap) (address other value : Nat) (different : other ≠ address) :
    nativeByteStore heap address value other = heap other := by simp [nativeByteStore, different]

theorem nativeByteStore_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (address value : Nat) :
    NativeByteHeapValid (nativeByteStore heap address value) := by
  intro other current found
  unfold nativeByteStore at found
  split at found
  · cases found; exact Nat.mod_lt _ (by decide)
  · exact valid other current found

theorem nativeByteStoreLE_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (address width value : Nat) :
    NativeByteHeapValid (nativeByteStoreLE heap address width value) := by
  induction width generalizing address value with
  | zero => exact valid
  | succ width ih => exact nativeByteStore_valid _ (ih (address + 1) (value / 256)) address value

theorem nativeByteLoadLE_frame (before after : NativeByteHeap) (address width : Nat)
    (frame : ∀ other, address ≤ other → other < address + width → after other = before other) :
    nativeByteLoadLE after address width = nativeByteLoadLE before address width := by
  induction width generalizing address with
  | zero => rfl
  | succ width ih =>
    simp only [nativeByteLoadLE]
    rw [frame address (Nat.le_refl _) (by omega), ih (address + 1) (by intro other lower upper; exact frame other (by omega) (by omega))]

theorem nativeByteStoreLE_outside (heap : NativeByteHeap) (address width value other : Nat)
    (outside : other < address ∨ address + width ≤ other) : nativeByteStoreLE heap address width value other = heap other := by
  induction width generalizing address value with
  | zero => rfl
  | succ width ih =>
    simp only [nativeByteStoreLE]
    rw [nativeByteStore_other _ address other value (by omega)]
    exact ih (address + 1) (value / 256) (by omega)

theorem nativeByteLoadLE_bound (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (address width value : Nat)
    (observed : nativeByteLoadLE heap address width = some value) : value < 256 ^ width := by
  induction width generalizing address value with
  | zero => simp only [nativeByteLoadLE, Option.some.injEq] at observed; subst value; decide
  | succ width ih =>
    cases byte : heap address with
    | none => simp [nativeByteLoadLE, byte] at observed
    | some low =>
      cases upper : nativeByteLoadLE heap (address + 1) width with
      | none => simp [nativeByteLoadLE, byte, upper] at observed
      | some high =>
        simp only [nativeByteLoadLE, byte, Option.bind_some, upper, Option.map_some, Option.some.injEq] at observed
        have lowBound := valid address low byte
        have highBound := ih (address + 1) high upper
        rw [← observed, Nat.pow_succ]
        omega

theorem nativeByteStoreLE_load4 (heap : NativeByteHeap) (address value : Nat) :
    nativeByteLoadLE (nativeByteStoreLE heap address 4 value) address 4 = some (value % 2 ^ 32) := by
  have secondDifferent : address + 1 + 1 ≠ address := by omega
  have thirdDifferent : address + 1 + 1 + 1 ≠ address := by omega
  simp [nativeByteLoadLE, nativeByteStoreLE, nativeByteStore, secondDifferent, thirdDifferent]
  omega

@[expose] def nativeByteWordHeap (heap : NativeByteHeap) : NativeWordHeap := fun address => nativeByteLoadLE heap address 8

theorem nativeByteWordHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) : NativeWordHeapValid (nativeByteWordHeap heap) := by
  intro address value found
  have bounded := nativeByteLoadLE_bound heap valid address 8 value found
  exact bounded

theorem nativeByteStoreLE_word_frame (heap : NativeByteHeap) (address width value : Nat) (kept : NativeWordBuffer)
    (separate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨kept.base, 8 * kept.words⟩) (word : Nat) (member : NativeWordMember kept word) :
    nativeByteWordHeap (nativeByteStoreLE heap address width value) word = nativeByteWordHeap heap word := by
  obtain ⟨index, inside, atIndex⟩ := nativeWordMember_index kept word member
  apply nativeByteLoadLE_frame
  intro other lower upper
  apply nativeByteStoreLE_outside
  change address + width ≤ kept.base ∨ kept.base + 8 * kept.words ≤ address at separate
  simp only [nativeWordAddress] at atIndex
  rcases separate with before | after
  · right; omega
  · left; omega

@[expose] def NativeByteOwns (allocations : List NativeWordBuffer) (view : NativeByteBuffer) : Prop :=
  ∃ owner, owner ∈ allocations ∧ owner.base ≤ view.base ∧ view.base + view.bytes ≤ owner.base + 8 * owner.words

theorem nativeByteOwns_word_view (allocations : List NativeWordBuffer) (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) :
    NativeByteOwns allocations ⟨view.base, 8 * view.words⟩ := by
  obtain ⟨owner, live, subview⟩ := owned
  have bounds := nativeWordSubview_bounds view owner subview
  exact ⟨owner, live, bounds⟩

structure NativeOwnedByteRead (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width value : Nat) : Prop where
  owned : NativeByteOwns allocations ⟨address, width⟩
  observed : nativeByteLoadLE heap address width = some value

inductive NativeByteMemoryEvent where
  | read (address width value : Nat)
  | store (address width value : Nat)

theorem nativeOwnedByteRead_storeLE_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (address width value : Nat)
    (readAddress readWidth readValue : Nat) (read : NativeOwnedByteRead allocations heap readAddress readWidth readValue)
    (separate : NativeByteBuffersDisjoint ⟨address, width⟩ ⟨readAddress, readWidth⟩) :
    NativeOwnedByteRead allocations (nativeByteStoreLE heap address width value) readAddress readWidth readValue := by
  refine ⟨read.owned, ?_⟩
  rw [← read.observed]
  apply nativeByteLoadLE_frame
  intro other lower upper
  apply nativeByteStoreLE_outside
  change address + width ≤ readAddress ∨ readAddress + readWidth ≤ address at separate
  omega

inductive NativeOwnedByteStep (allocations : List NativeWordBuffer) : NativeByteMemoryEvent → NativeByteHeap → NativeByteHeap → Prop where
  | read {heap : NativeByteHeap} {address width value : Nat} : NativeOwnedByteRead allocations heap address width value →
      NativeOwnedByteStep allocations (.read address width value) heap heap
  | store (heap : NativeByteHeap) (address width value : Nat) : NativeByteOwns allocations ⟨address, width⟩ →
      NativeOwnedByteStep allocations (.store address width value) heap (nativeByteStoreLE heap address width value)

inductive NativeOwnedByteRun (allocations : List NativeWordBuffer) : List NativeByteMemoryEvent → NativeByteHeap → NativeByteHeap → Prop where
  | done (heap : NativeByteHeap) : NativeOwnedByteRun allocations [] heap heap
  | next {event : NativeByteMemoryEvent} {events : List NativeByteMemoryEvent} {heap middle after : NativeByteHeap} :
      NativeOwnedByteStep allocations event heap middle → NativeOwnedByteRun allocations events middle after →
      NativeOwnedByteRun allocations (event :: events) heap after

theorem nativeOwnedByteRun_append (allocations : List NativeWordBuffer)
    {first second : List NativeByteMemoryEvent} {heap middle after : NativeByteHeap}
    (left : NativeOwnedByteRun allocations first heap middle) (right : NativeOwnedByteRun allocations second middle after) :
    NativeOwnedByteRun allocations (first ++ second) heap after := by
  induction left with
  | done => exact right
  | next step tail ih => exact .next step (ih right)

theorem nativeOwnedByteRun_valid (allocations : List NativeWordBuffer) {events : List NativeByteMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteRun allocations events heap after) (valid : NativeByteHeapValid heap) : NativeByteHeapValid after := by
  induction run with
  | done => exact valid
  | next step tail ih =>
    apply ih
    cases step with
    | read => exact valid
    | store => exact nativeByteStoreLE_valid _ valid _ _ _

end LNF
