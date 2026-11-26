module

public import LNF.NativeSetTableWords
public import LNF.Reducible.SourceSetStoredFields
public import LNF.NativeWordOwnership

public section

/-! Pinned PySetObject/setentry layout under the ordinary non-trace 64-bit
eight-byte pointer/hash/ssize ABI: object 200 bytes, smalltable offset 64,
setentry stride 16. The host observation is finite ABI evidence, not universal
vendor/binary proof. Actual heap fields and borrowed inline storage bind to
the preceding SAME stored-field/array model. Refcount/GC/runtime remains open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetObjectBuffer (object : Nat) : NativeWordBuffer := ⟨object, 25⟩
@[expose] def nativeSetHeaderBuffer (object : Nat) : NativeWordBuffer := ⟨object, 8⟩
@[expose] def nativeSetSmallBuffer (object : Nat) : NativeWordBuffer := nativeSetTableBuffer (object + 64) 8
def nativeSetWeakrefBuffer (object : Nat) : NativeWordBuffer := ⟨object + 192, 1⟩

theorem nativeSetHeader_subview (object : Nat) : NativeWordSubview (nativeSetHeaderBuffer object) (nativeSetObjectBuffer object) :=
  ⟨0, by simp [nativeSetHeaderBuffer, nativeSetObjectBuffer], by change 0 + 8 ≤ 25; decide⟩

theorem nativeSetSmall_subview (object : Nat) : NativeWordSubview (nativeSetSmallBuffer object) (nativeSetObjectBuffer object) :=
  ⟨8, by simp [nativeSetSmallBuffer, nativeSetTableBuffer, nativeSetObjectBuffer], by change 8 + 16 ≤ 25; decide⟩

theorem nativeSetWeakref_subview (object : Nat) : NativeWordSubview (nativeSetWeakrefBuffer object) (nativeSetObjectBuffer object) :=
  ⟨24, by simp [nativeSetWeakrefBuffer, nativeSetObjectBuffer], by change 24 + 1 ≤ 25; decide⟩

theorem nativeSetSmall_header_disjoint (object : Nat) : NativeWordBuffersDisjoint (nativeSetSmallBuffer object) (nativeSetHeaderBuffer object) := by
  right
  change object + 8 * 8 ≤ object + 64
  omega

theorem nativeSetSmall_weakref_disjoint (object : Nat) : NativeWordBuffersDisjoint (nativeSetSmallBuffer object) (nativeSetWeakrefBuffer object) := by
  left
  change object + 64 + 8 * (2 * 8) ≤ object + 192
  omega

@[expose] def NativeSetStoredWords (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V) : Prop :=
  heap (object + 16) = some state.metadata.filled ∧ heap (object + 24) = some state.metadata.used ∧
    heap (object + 32) = some (state.metadata.capacity - 1) ∧ heap (object + 40) = some table ∧
    NativeSetTableWords heap dummy objectValue table state.array.entries ∧ state.array.embedded = decide (table = object + 64)

@[expose] def nativeSetResetMin8 (heap : NativeWordHeap) (object : Nat) : NativeWordHeap :=
  let cleared := nativeWordMemset heap (nativeSetSmallBuffer object)
  let fill := nativeWordStore cleared (object + 16) 0
  let used := nativeWordStore fill (object + 24) 0
  let mask := nativeWordStore used (object + 32) 7
  let table := nativeWordStore mask (object + 40) (object + 64)
  nativeWordStore table (object + 48) (2 ^ 64 - 1)

theorem nativeSetResetMin8_fields (heap : NativeWordHeap) (object : Nat) (valid : NativeWordBufferValid (nativeSetObjectBuffer object)) :
    nativeSetResetMin8 heap object (object + 16) = some 0 ∧ nativeSetResetMin8 heap object (object + 24) = some 0 ∧
    nativeSetResetMin8 heap object (object + 32) = some 7 ∧ nativeSetResetMin8 heap object (object + 40) = some (object + 64) ∧
    nativeSetResetMin8 heap object (object + 48) = some (2 ^ 64 - 1) := by
  have endBound := valid.2.2
  change object + 200 < 2 ^ 64 at endBound
  have pointerBound : object + 64 < 2 ^ 64 := by omega
  simp [nativeSetResetMin8, nativeWordStore, Nat.mod_eq_of_lt pointerBound]

theorem nativeSetResetMin8_table_frame (heap : NativeWordHeap) (object : Nat) (address : Nat)
    (member : NativeWordMember (nativeSetSmallBuffer object) address) :
    nativeSetResetMin8 heap object address = nativeWordMemset heap (nativeSetSmallBuffer object) address := by
  have lower := member.1
  change object + 64 ≤ address at lower
  unfold nativeSetResetMin8
  rw [nativeWordStore_other _ (object + 48) address _ (by omega),
    nativeWordStore_other _ (object + 40) address _ (by omega), nativeWordStore_other _ (object + 32) address _ (by omega),
    nativeWordStore_other _ (object + 24) address _ (by omega), nativeWordStore_other _ (object + 16) address _ (by omega)]

theorem nativeSetResetMin8_stored_birth (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object : Nat)
    (valid : NativeWordBufferValid (nativeSetObjectBuffer object)) :
    NativeSetStoredWords (nativeSetResetMin8 heap object) dummy objectValue object (object + 64) sourceSetStoredBirth := by
  have fields := nativeSetResetMin8_fields heap object valid
  refine ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, ?_, by simp [sourceSetStoredBirth, sourceSetArrayBirth]⟩
  apply nativeSetTableWords_frame (nativeWordMemset heap (nativeSetSmallBuffer object)) (nativeSetResetMin8 heap object) dummy objectValue (object + 64)
    (List.replicate 8 .empty) (nativeSetTableWords_memset heap dummy objectValue (object + 64) 8)
  intro address member
  exact nativeSetResetMin8_table_frame heap object address (by simpa [nativeSetSmallBuffer] using member)

theorem nativeSetResetMin8_extra_fields (heap : NativeWordHeap) (object : Nat) (index : Nat)
    (outside : index = 0 ∨ index = 1 ∨ index = 7 ∨ index = 24) : nativeSetResetMin8 heap object (object + 8 * index) = heap (object + 8 * index) := by
  rcases outside with rfl | rfl | rfl | rfl <;>
    simp [nativeSetResetMin8, nativeWordStore, nativeWordMemset, NativeWordMember, nativeSetSmallBuffer, nativeSetTableBuffer] <;> intro impossible <;> omega

theorem nativeSetResetMin8_frame (heap : NativeWordHeap) (object : Nat) (kept : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetResetMin8 heap object address = heap address := by
  have smallDisjoint := nativeWordSubview_disjoint (nativeSetSmallBuffer object) kept (nativeSetObjectBuffer object) kept
    (nativeSetSmall_subview object) (nativeWordSubview_refl kept) disjoint
  unfold nativeSetResetMin8
  rw [show object + 48 = nativeWordAddress (nativeSetObjectBuffer object) 6 from rfl,
    nativeWordStore_frame _ _ kept disjoint 6 (by change 6 < 25; decide) _ address member,
    show object + 40 = nativeWordAddress (nativeSetObjectBuffer object) 5 from rfl,
    nativeWordStore_frame _ _ kept disjoint 5 (by change 5 < 25; decide) _ address member,
    show object + 32 = nativeWordAddress (nativeSetObjectBuffer object) 4 from rfl,
    nativeWordStore_frame _ _ kept disjoint 4 (by change 4 < 25; decide) _ address member,
    show object + 24 = nativeWordAddress (nativeSetObjectBuffer object) 3 from rfl,
    nativeWordStore_frame _ _ kept disjoint 3 (by change 3 < 25; decide) _ address member,
    show object + 16 = nativeWordAddress (nativeSetObjectBuffer object) 2 from rfl,
    nativeWordStore_frame _ _ kept disjoint 2 (by change 2 < 25; decide) _ address member,
    nativeWordMemset_frame heap _ kept smallDisjoint address member]

@[expose] def nativeSetResetMin8_events (object : Nat) : List NativeWordPrimitiveEvent :=
  [.memset (nativeSetSmallBuffer object), .store (nativeSetObjectBuffer object) 2 0,
    .store (nativeSetObjectBuffer object) 3 0, .store (nativeSetObjectBuffer object) 4 7,
    .store (nativeSetObjectBuffer object) 5 (object + 64), .store (nativeSetObjectBuffer object) 6 (2 ^ 64 - 1)]

theorem nativeSetResetMin8_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    (owned : NativeWordOwns allocations (nativeSetObjectBuffer object)) :
    NativeOwnedWordRun allocations (nativeSetResetMin8_events object) heap (nativeSetResetMin8 heap object) := by
  have smallOwned := nativeWordOwns_subview allocations _ _ owned (nativeSetSmall_subview object)
  unfold nativeSetResetMin8_events nativeSetResetMin8
  refine .next (.memset _ _ smallOwned) ?_
  refine .next (.store _ _ 2 0 owned (by change 2 < 25; decide)) ?_
  refine .next (.store _ _ 3 0 owned (by change 3 < 25; decide)) ?_
  refine .next (.store _ _ 4 7 owned (by change 4 < 25; decide)) ?_
  refine .next (.store _ _ 5 (object + 64) owned (by change 5 < 25; decide)) ?_
  exact .next (.store _ _ 6 (2 ^ 64 - 1) owned (by change 6 < 25; decide)) (.done _)

theorem nativeSetResetMin8_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (object : Nat)
    (owned : NativeWordOwns allocations (nativeSetObjectBuffer object)) : NativeWordHeapValid (nativeSetResetMin8 heap object) :=
  nativeOwnedWordRun_heap_valid allocations valid (nativeSetResetMin8_owned allocations heap object owned) heapValid

end LNF.Reducible
