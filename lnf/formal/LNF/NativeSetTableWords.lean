module

public import LNF.NativeSetEntryCodec
public import LNF.Reducible.SourceSetProbeMutation
public import LNF.NativeWordMemory

public section

/-! Native setentry loads and the source key-then-hash stores at byte stride
16 under the ordinary eight-byte pointer/hash ABI. The heap is the aligned-word
projection of actual memory; arrays are ghost decoded views. Writes/memset/copy
derive the SAME array changes and other allocation frames. Byte/ABI/vendor and
allocator/refcount/dynamic object-value realization remain separate. -/

set_option autoImplicit false
namespace LNF
open LNF.Reducible
universe u
variable {V : Type u}

@[expose] def nativeSetTableBuffer (base slots : Nat) : NativeWordBuffer := ⟨base, 2 * slots⟩

@[expose] def nativeSetKeyAddress (base index : Nat) : Nat := base + 16 * index

@[expose] def nativeSetHashAddress (base index : Nat) : Nat := base + 16 * index + 8

@[expose] def nativeSetLoadEntry (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (base index : Nat) : Option (PythonSetProbeEntry V) :=
  (heap (nativeSetKeyAddress base index)).bind fun pointer =>
    (heap (nativeSetHashAddress base index)).bind fun cached => nativeSetEntryDecode dummy objectValue pointer cached

@[expose] def nativeSetStoreEntry (heap : NativeWordHeap) (dummy base index : Nat) (entry : PythonSetProbeEntry V) : NativeWordHeap :=
  nativeWordStore (nativeWordStore heap (nativeSetKeyAddress base index) (nativeSetEntryWords dummy entry).1)
    (nativeSetHashAddress base index) (nativeSetEntryWords dummy entry).2

@[expose] def NativeSetTableWords (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (base : Nat) (entries : List (PythonSetProbeEntry V)) : Prop :=
  ∀ index, index < entries.length → nativeSetLoadEntry heap dummy objectValue base index = some (sourceSetProbeArray entries index)

theorem nativeSetKeyAddress_word (base slots index : Nat) : nativeSetKeyAddress base index = nativeWordAddress (nativeSetTableBuffer base slots) (2 * index) := by
  change base + 16 * index = base + 8 * (2 * index)
  omega

theorem nativeSetHashAddress_word (base slots index : Nat) : nativeSetHashAddress base index = nativeWordAddress (nativeSetTableBuffer base slots) (2 * index + 1) := by
  change base + 16 * index + 8 = base + 8 * (2 * index + 1)
  omega

theorem nativeSetAddresses_inside (base slots index : Nat) (inside : index < slots) :
    NativeWordMember (nativeSetTableBuffer base slots) (nativeSetKeyAddress base index) ∧
    NativeWordMember (nativeSetTableBuffer base slots) (nativeSetHashAddress base index) := by
  rw [nativeSetKeyAddress_word base slots index, nativeSetHashAddress_word base slots index]
  exact ⟨nativeWordAddress_member _ _ (by change 2 * index < 2 * slots; omega),
    nativeWordAddress_member _ _ (by change 2 * index + 1 < 2 * slots; omega)⟩

theorem nativeSetAddresses_range (base slots index : Nat) (valid : NativeWordBufferValid (nativeSetTableBuffer base slots)) (inside : index < slots) :
    0 < nativeSetKeyAddress base index ∧ nativeSetHashAddress base index + 8 < 2 ^ 64 := by
  have keyRange := nativeWordAddress_range _ valid (2 * index) (by change 2 * index < 2 * slots; omega)
  have hashRange := nativeWordAddress_range _ valid (2 * index + 1) (by change 2 * index + 1 < 2 * slots; omega)
  exact ⟨by rw [nativeSetKeyAddress_word base slots index]; exact keyRange.1,
    by rw [nativeSetHashAddress_word base slots index]; exact hashRange.2.2⟩

theorem nativeSetStoreEntry_words (heap : NativeWordHeap) (dummy base index : Nat) (entry : PythonSetProbeEntry V)
    (bounded : (nativeSetEntryWords dummy entry).1 < 2 ^ 64 ∧ (nativeSetEntryWords dummy entry).2 < 2 ^ 64) :
    nativeSetStoreEntry heap dummy base index entry (nativeSetKeyAddress base index) = some (nativeSetEntryWords dummy entry).1 ∧
    nativeSetStoreEntry heap dummy base index entry (nativeSetHashAddress base index) = some (nativeSetEntryWords dummy entry).2 := by
  have distinct : nativeSetKeyAddress base index ≠ nativeSetHashAddress base index := by unfold nativeSetKeyAddress nativeSetHashAddress; omega
  unfold nativeSetStoreEntry
  rw [nativeWordStore_other _ _ _ _ distinct, nativeWordStore_self, nativeWordStore_self,
    Nat.mod_eq_of_lt bounded.1, Nat.mod_eq_of_lt bounded.2]
  exact ⟨rfl, rfl⟩

theorem nativeSetStoreEntry_load (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (base index : Nat) (entry : PythonSetProbeEntry V) (valid : NativeSetEntryValid dummy objectValue entry) :
    nativeSetLoadEntry (nativeSetStoreEntry heap dummy base index entry) dummy objectValue base index = some entry := by
  have words := nativeSetStoreEntry_words heap dummy base index entry (nativeSetEntryWords_bound dummy dummyBound objectValue entry valid)
  unfold nativeSetLoadEntry
  rw [words.1, words.2]
  exact nativeSetEntryDecode_words dummy dummyPositive objectValue entry valid

theorem nativeSetStoreEntry_other (heap : NativeWordHeap) (dummy base index : Nat) (entry : PythonSetProbeEntry V) (other : Nat)
    (different : other ≠ index) :
    nativeSetStoreEntry heap dummy base index entry (nativeSetKeyAddress base other) = heap (nativeSetKeyAddress base other) ∧
    nativeSetStoreEntry heap dummy base index entry (nativeSetHashAddress base other) = heap (nativeSetHashAddress base other) := by
  unfold nativeSetStoreEntry
  have kk : nativeSetKeyAddress base other ≠ nativeSetKeyAddress base index := by unfold nativeSetKeyAddress; omega
  have kh : nativeSetKeyAddress base other ≠ nativeSetHashAddress base index := by unfold nativeSetKeyAddress nativeSetHashAddress; omega
  have hk : nativeSetHashAddress base other ≠ nativeSetKeyAddress base index := by unfold nativeSetKeyAddress nativeSetHashAddress; omega
  have hh : nativeSetHashAddress base other ≠ nativeSetHashAddress base index := by unfold nativeSetHashAddress; omega
  rw [nativeWordStore_other _ _ _ _ kh, nativeWordStore_other _ _ _ _ kk,
    nativeWordStore_other _ _ _ _ hh, nativeWordStore_other _ _ _ _ hk]
  exact ⟨rfl, rfl⟩

theorem nativeSetStoreEntry_array (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (base : Nat) (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue base entries)
    (index : Nat) (inside : index < entries.length) (entry : PythonSetProbeEntry V) (valid : NativeSetEntryValid dummy objectValue entry) :
    NativeSetTableWords (nativeSetStoreEntry heap dummy base index entry) dummy objectValue base (sourceSetProbeWrite entries index entry) := by
  intro other otherInside
  by_cases same : other = index
  · subst other
    rw [sourceSetProbeWrite_self entries index entry inside]
    exact nativeSetStoreEntry_load heap dummy dummyPositive dummyBound objectValue base index entry valid
  · have words := nativeSetStoreEntry_other heap dummy base index entry other same
    have oldInside : other < entries.length := by rw [sourceSetProbeWrite_length] at otherInside; exact otherInside
    rw [sourceSetProbeWrite_other entries index other entry (Ne.symm same)]
    unfold nativeSetLoadEntry
    rw [words.1, words.2]
    exact represented other oldInside

theorem nativeSetStoreEntry_frame (heap : NativeWordHeap) (dummy base slots index : Nat) (entry : PythonSetProbeEntry V)
    (inside : index < slots) (kept : NativeWordBuffer) (disjoint : NativeWordBuffersDisjoint (nativeSetTableBuffer base slots) kept)
    (address : Nat) (member : NativeWordMember kept address) : nativeSetStoreEntry heap dummy base index entry address = heap address := by
  unfold nativeSetStoreEntry
  rw [nativeSetHashAddress_word base slots index, nativeSetKeyAddress_word base slots index,
    nativeWordStore_frame _ _ kept disjoint _ (by change 2 * index + 1 < 2 * slots; omega) _ address member,
    nativeWordStore_frame _ _ kept disjoint _ (by change 2 * index < 2 * slots; omega) _ address member]

theorem nativeSetTableWords_memset (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (base slots : Nat) :
    NativeSetTableWords (nativeWordMemset heap (nativeSetTableBuffer base slots)) dummy objectValue base (List.replicate slots .empty) := by
  intro index inside
  have indexInside : index < slots := by simpa using inside
  have member := nativeSetAddresses_inside base slots index indexInside
  have key : nativeWordMemset heap (nativeSetTableBuffer base slots) (nativeSetKeyAddress base index) = some 0 := by simp [nativeWordMemset, member.1]
  have hash : nativeWordMemset heap (nativeSetTableBuffer base slots) (nativeSetHashAddress base index) = some 0 := by simp [nativeWordMemset, member.2]
  unfold nativeSetLoadEntry
  rw [key, hash]
  simp [nativeSetEntryDecode, sourceSetProbeArray, List.getElem?_replicate, indexInside]

theorem nativeSetTableWords_copy (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (source destination : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue source entries) :
    NativeSetTableWords (nativeWordMemcpy heap (nativeSetTableBuffer source entries.length) (nativeSetTableBuffer destination entries.length)) dummy objectValue destination entries := by
  intro index inside
  have keyCopy : nativeWordMemcpy heap (nativeSetTableBuffer source entries.length) (nativeSetTableBuffer destination entries.length) (nativeSetKeyAddress destination index) = heap (nativeSetKeyAddress source index) := by
    rw [nativeSetKeyAddress_word destination entries.length index, nativeSetKeyAddress_word source entries.length index]
    exact nativeWordMemcpy_at _ _ _ _ (by change 2 * index < 2 * entries.length; omega)
  have hashCopy : nativeWordMemcpy heap (nativeSetTableBuffer source entries.length) (nativeSetTableBuffer destination entries.length) (nativeSetHashAddress destination index) = heap (nativeSetHashAddress source index) := by
    rw [nativeSetHashAddress_word destination entries.length index, nativeSetHashAddress_word source entries.length index]
    exact nativeWordMemcpy_at _ _ _ _ (by change 2 * index + 1 < 2 * entries.length; omega)
  unfold nativeSetLoadEntry
  rw [keyCopy, hashCopy]
  exact represented index inside

theorem nativeSetTableWords_frame (heap result : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (base : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue base entries)
    (frame : ∀ address, NativeWordMember (nativeSetTableBuffer base entries.length) address → result address = heap address) :
    NativeSetTableWords result dummy objectValue base entries := by
  intro index inside
  have addresses := nativeSetAddresses_inside base entries.length index inside
  unfold nativeSetLoadEntry
  rw [frame _ addresses.1, frame _ addresses.2]
  exact represented index inside

end LNF
