module

import LNF.PythonMemoryNew

public section

/-! Aligned eight-byte word projection of ordinary 64-bit C memory. Addresses
are byte addresses, and ownership is allocation-range provenance. Primitive
word store/memset/memcpy semantics are observed memory effects, not substituted
runtime loops or constant-time implementation claims. Byte/unaligned accesses,
allocator/refcount/GC/machine and installed ABI realization remain separate.
-/

set_option autoImplicit false
namespace LNF

abbrev NativeWordHeap := Nat → Option Nat

structure NativeWordBuffer where
  base : Nat
  words : Nat

@[expose] def nativeWordAddress (buffer : NativeWordBuffer) (index : Nat) : Nat := buffer.base + 8 * index

@[expose] def NativeWordMember (buffer : NativeWordBuffer) (address : Nat) : Prop :=
  buffer.base ≤ address ∧ address < buffer.base + 8 * buffer.words ∧ (address - buffer.base) % 8 = 0

instance nativeWordMemberDecidable (buffer : NativeWordBuffer) (address : Nat) : Decidable (NativeWordMember buffer address) :=
  inferInstanceAs (Decidable (buffer.base ≤ address ∧ address < buffer.base + 8 * buffer.words ∧ (address - buffer.base) % 8 = 0))

@[expose] def NativeWordBufferValid (buffer : NativeWordBuffer) : Prop :=
  0 < buffer.base ∧ buffer.base % 8 = 0 ∧ buffer.base + 8 * buffer.words < 2 ^ 64

@[expose] def NativeWordBuffersDisjoint (left right : NativeWordBuffer) : Prop :=
  left.base + 8 * left.words ≤ right.base ∨ right.base + 8 * right.words ≤ left.base

@[expose] def nativeWordStore (heap : NativeWordHeap) (address value : Nat) : NativeWordHeap :=
  fun other => if other = address then some (value % 2 ^ 64) else heap other

@[expose] def nativeWordMemset (heap : NativeWordHeap) (buffer : NativeWordBuffer) : NativeWordHeap :=
  fun address => if NativeWordMember buffer address then some 0 else heap address

@[expose] def nativeWordMemcpy (heap : NativeWordHeap) (source destination : NativeWordBuffer) : NativeWordHeap :=
  fun address => if NativeWordMember destination address then heap (source.base + (address - destination.base)) else heap address

theorem nativeWordAddress_member (buffer : NativeWordBuffer) (index : Nat) (inside : index < buffer.words) :
    NativeWordMember buffer (nativeWordAddress buffer index) := by
  unfold NativeWordMember nativeWordAddress
  refine ⟨by omega, by omega, ?_⟩
  simp

theorem nativeWordMember_index (buffer : NativeWordBuffer) (address : Nat) (member : NativeWordMember buffer address) :
    ∃ index, index < buffer.words ∧ address = nativeWordAddress buffer index := by
  have division := Nat.mod_add_div (address - buffer.base) 8
  rw [member.2.2] at division
  have lower := member.1
  have upper := member.2.1
  refine ⟨(address - buffer.base) / 8, by omega, ?_⟩
  unfold nativeWordAddress
  omega

theorem nativeWordAddress_injective (buffer : NativeWordBuffer) {left right : Nat}
    (same : nativeWordAddress buffer left = nativeWordAddress buffer right) : left = right := by
  unfold nativeWordAddress at same
  omega

theorem nativeWordAddress_range (buffer : NativeWordBuffer) (valid : NativeWordBufferValid buffer) (index : Nat) (inside : index < buffer.words) :
    0 < nativeWordAddress buffer index ∧ nativeWordAddress buffer index + 8 ≤ buffer.base + 8 * buffer.words ∧ nativeWordAddress buffer index + 8 < 2 ^ 64 := by
  rcases valid with ⟨positive, aligned, bounded⟩
  unfold nativeWordAddress
  omega

theorem nativeWordBuffersDisjoint_symm (left right : NativeWordBuffer) (disjoint : NativeWordBuffersDisjoint left right) : NativeWordBuffersDisjoint right left :=
  disjoint.symm

theorem nativeWordBuffersDisjoint_member (left right : NativeWordBuffer) (disjoint : NativeWordBuffersDisjoint left right)
    (address : Nat) (inLeft : NativeWordMember left address) : ¬ NativeWordMember right address := by
  intro inRight
  rcases inLeft with ⟨leftLower, leftUpper, leftAligned⟩
  rcases inRight with ⟨rightLower, rightUpper, rightAligned⟩
  rcases disjoint with before | after
  · omega
  · omega

theorem nativeWordStore_self (heap : NativeWordHeap) (address value : Nat) : nativeWordStore heap address value address = some (value % 2 ^ 64) := by
  simp [nativeWordStore]

theorem nativeWordStore_other (heap : NativeWordHeap) (address other value : Nat) (distinct : other ≠ address) :
    nativeWordStore heap address value other = heap other := by simp [nativeWordStore, distinct]

theorem nativeWordStore_frame (heap : NativeWordHeap) (destination kept : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint destination kept) (index : Nat) (inside : index < destination.words) (value : Nat)
    (address : Nat) (member : NativeWordMember kept address) :
    nativeWordStore heap (nativeWordAddress destination index) value address = heap address := by
  apply nativeWordStore_other
  intro same
  rw [same] at member
  exact nativeWordBuffersDisjoint_member destination kept disjoint _ (nativeWordAddress_member destination index inside) member

theorem nativeWordMemset_at (heap : NativeWordHeap) (buffer : NativeWordBuffer) (index : Nat) (inside : index < buffer.words) :
    nativeWordMemset heap buffer (nativeWordAddress buffer index) = some 0 := by
  simp [nativeWordMemset, nativeWordAddress_member buffer index inside]

theorem nativeWordMemset_other (heap : NativeWordHeap) (buffer : NativeWordBuffer) (address : Nat) (outside : ¬ NativeWordMember buffer address) :
    nativeWordMemset heap buffer address = heap address := by simp [nativeWordMemset, outside]

theorem nativeWordMemset_frame (heap : NativeWordHeap) (destination kept : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint destination kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeWordMemset heap destination address = heap address :=
  nativeWordMemset_other heap destination address
    (nativeWordBuffersDisjoint_member kept destination (nativeWordBuffersDisjoint_symm destination kept disjoint) address member)

theorem nativeWordMemcpy_at (heap : NativeWordHeap) (source destination : NativeWordBuffer)
    (index : Nat) (inside : index < destination.words) :
    nativeWordMemcpy heap source destination (nativeWordAddress destination index) = heap (nativeWordAddress source index) := by
  unfold nativeWordMemcpy
  rw [ite_eq_left (nativeWordAddress_member destination index inside)]
  simp [nativeWordAddress]

theorem nativeWordMemcpy_other (heap : NativeWordHeap) (source destination : NativeWordBuffer) (address : Nat)
    (outside : ¬ NativeWordMember destination address) : nativeWordMemcpy heap source destination address = heap address := by
  simp [nativeWordMemcpy, outside]

theorem nativeWordMemcpy_frame (heap : NativeWordHeap) (source destination kept : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint destination kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeWordMemcpy heap source destination address = heap address :=
  nativeWordMemcpy_other heap source destination address
    (nativeWordBuffersDisjoint_member kept destination (nativeWordBuffersDisjoint_symm destination kept disjoint) address member)

theorem nativeWordMemcpy_source_frame (heap : NativeWordHeap) (source destination : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint destination source) (index : Nat) (inside : index < source.words) :
    nativeWordMemcpy heap source destination (nativeWordAddress source index) = heap (nativeWordAddress source index) :=
  nativeWordMemcpy_frame heap source destination source disjoint _ (nativeWordAddress_member source index inside)

theorem nativeWordMemcpy_then_memset (heap : NativeWordHeap) (source scratch : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint source scratch) (sameSize : scratch.words = source.words) (index : Nat) (inside : index < source.words) :
    nativeWordMemset (nativeWordMemcpy heap source scratch) source (nativeWordAddress scratch index) = heap (nativeWordAddress source index) := by
  have scratchInside : index < scratch.words := by rw [sameSize]; exact inside
  rw [nativeWordMemset_frame _ source scratch disjoint _ (nativeWordAddress_member scratch index scratchInside),
    nativeWordMemcpy_at heap source scratch index scratchInside]

@[expose] def NativeWordHeapValid (heap : NativeWordHeap) : Prop := ∀ address value, heap address = some value → value < 2 ^ 64

theorem nativeWordStore_valid (heap : NativeWordHeap) (valid : NativeWordHeapValid heap) (address value : Nat) :
    NativeWordHeapValid (nativeWordStore heap address value) := by
  intro other result found
  by_cases same : other = address
  · subst other
    rw [nativeWordStore_self] at found
    cases found
    exact Nat.mod_lt _ (by decide)
  · rw [nativeWordStore_other heap address other value same] at found
    exact valid other result found

theorem nativeWordMemset_valid (heap : NativeWordHeap) (valid : NativeWordHeapValid heap) (buffer : NativeWordBuffer) :
    NativeWordHeapValid (nativeWordMemset heap buffer) := by
  intro address value found
  by_cases inside : NativeWordMember buffer address
  · simp only [nativeWordMemset, ite_eq_left inside] at found
    cases found
    decide
  · rw [nativeWordMemset_other heap buffer address inside] at found
    exact valid address value found

theorem nativeWordMemcpy_valid (heap : NativeWordHeap) (valid : NativeWordHeapValid heap) (source destination : NativeWordBuffer) :
    NativeWordHeapValid (nativeWordMemcpy heap source destination) := by
  intro address value found
  by_cases inside : NativeWordMember destination address
  · simp only [nativeWordMemcpy, ite_eq_left inside] at found
    exact valid _ value found
  · rw [nativeWordMemcpy_other heap source destination address inside] at found
    exact valid address value found

inductive NativeWordPrimitiveEvent where
  | store (buffer : NativeWordBuffer) (index value : Nat)
  | memset (buffer : NativeWordBuffer)
  | memcpy (source destination : NativeWordBuffer)

inductive NativeWordPrimitiveStep : NativeWordPrimitiveEvent → NativeWordHeap → NativeWordHeap → Prop where
  | store (heap : NativeWordHeap) (buffer : NativeWordBuffer) (index value : Nat) :
      NativeWordBufferValid buffer → index < buffer.words →
      NativeWordPrimitiveStep (.store buffer index value) heap (nativeWordStore heap (nativeWordAddress buffer index) value)
  | memset (heap : NativeWordHeap) (buffer : NativeWordBuffer) : NativeWordBufferValid buffer →
      NativeWordPrimitiveStep (.memset buffer) heap (nativeWordMemset heap buffer)
  | memcpy (heap : NativeWordHeap) (source destination : NativeWordBuffer) : NativeWordBufferValid source → NativeWordBufferValid destination →
      source.words = destination.words → NativeWordBuffersDisjoint source destination →
      NativeWordPrimitiveStep (.memcpy source destination) heap (nativeWordMemcpy heap source destination)

theorem nativeWordPrimitiveStep_valid {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap}
    (step : NativeWordPrimitiveStep event heap result) (valid : NativeWordHeapValid heap) : NativeWordHeapValid result := by
  cases step with
  | store => exact nativeWordStore_valid _ valid _ _
  | memset => exact nativeWordMemset_valid _ valid _
  | memcpy => exact nativeWordMemcpy_valid _ valid _ _

end LNF
