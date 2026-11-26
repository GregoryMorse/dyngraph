module

public import LNF.Reducible.SourceNativeSetLayout

public section

/-! Literal embedded-table resize staging: memcpy old eight entries to the
separate live stack scratch, clear smalltable, write mask/table and (on the
dummy-purge branch) fill=used. Used is NEVER reset here. The saved scratch
remains the old source while the aliased original table is cleared. These
native word/allocation/layout effects do not prove complete rehash/free/GC.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

def nativeSetResizeStartSmall (heap : NativeWordHeap) (object : Nat) : NativeWordHeap :=
  let cleared := nativeWordMemset heap (nativeSetSmallBuffer object)
  let mask := nativeWordStore cleared (object + 32) 7
  let table := nativeWordStore mask (object + 40) (object + 64)
  nativeWordStore table (object + 16) ((table (object + 24)).getD 0)

def nativeSetResizeSmallCopy (heap : NativeWordHeap) (object scratch : Nat) : NativeWordHeap :=
  nativeSetResizeStartSmall (nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8)) object

theorem nativeSetResizeStartSmall_used (heap : NativeWordHeap) (object : Nat) :
    nativeSetResizeStartSmall heap object (object + 24) = heap (object + 24) := by
  simp [nativeSetResizeStartSmall, nativeWordStore, nativeWordMemset, NativeWordMember, nativeSetSmallBuffer, nativeSetTableBuffer]

theorem nativeSetResizeStartSmall_fields (heap : NativeWordHeap) (object used : Nat)
    (usedField : heap (object + 24) = some used) (usedBound : used < 2 ^ 64)
    (valid : NativeWordBufferValid (nativeSetObjectBuffer object)) :
    nativeSetResizeStartSmall heap object (object + 16) = some used ∧ nativeSetResizeStartSmall heap object (object + 24) = some used ∧
    nativeSetResizeStartSmall heap object (object + 32) = some 7 ∧ nativeSetResizeStartSmall heap object (object + 40) = some (object + 64) := by
  have endBound := valid.2.2
  change object + 200 < 2 ^ 64 at endBound
  have pointerBound : object + 64 < 2 ^ 64 := by omega
  simp [nativeSetResizeStartSmall, nativeWordStore, nativeWordMemset, NativeWordMember, nativeSetSmallBuffer, nativeSetTableBuffer,
    usedField, Nat.mod_eq_of_lt usedBound, Nat.mod_eq_of_lt pointerBound]

theorem nativeSetResizeStartSmall_table_frame (heap : NativeWordHeap) (object : Nat) (address : Nat)
    (member : NativeWordMember (nativeSetSmallBuffer object) address) :
    nativeSetResizeStartSmall heap object address = nativeWordMemset heap (nativeSetSmallBuffer object) address := by
  have lower := member.1
  change object + 64 ≤ address at lower
  unfold nativeSetResizeStartSmall
  rw [nativeWordStore_other _ (object + 16) address _ (by omega), nativeWordStore_other _ (object + 40) address _ (by omega),
    nativeWordStore_other _ (object + 32) address _ (by omega)]

theorem nativeSetResizeStartSmall_blank (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object : Nat) :
    NativeSetTableWords (nativeSetResizeStartSmall heap object) dummy objectValue (object + 64) (List.replicate 8 .empty) := by
  apply nativeSetTableWords_frame (nativeWordMemset heap (nativeSetSmallBuffer object)) _ dummy objectValue (object + 64)
    (List.replicate 8 .empty) (nativeSetTableWords_memset heap dummy objectValue (object + 64) 8)
  intro address member
  exact nativeSetResizeStartSmall_table_frame heap object address (by simpa [nativeSetSmallBuffer] using member)

theorem nativeSetResizeStartSmall_frame (heap : NativeWordHeap) (object : Nat) (kept : NativeWordBuffer)
    (disjoint : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetResizeStartSmall heap object address = heap address := by
  have smallDisjoint := nativeWordSubview_disjoint (nativeSetSmallBuffer object) kept (nativeSetObjectBuffer object) kept
    (nativeSetSmall_subview object) (nativeWordSubview_refl kept) disjoint
  unfold nativeSetResizeStartSmall
  rw [show object + 16 = nativeWordAddress (nativeSetObjectBuffer object) 2 from rfl,
    nativeWordStore_frame _ _ kept disjoint 2 (by change 2 < 25; decide) _ address member,
    show object + 40 = nativeWordAddress (nativeSetObjectBuffer object) 5 from rfl,
    nativeWordStore_frame _ _ kept disjoint 5 (by change 5 < 25; decide) _ address member,
    show object + 32 = nativeWordAddress (nativeSetObjectBuffer object) 4 from rfl,
    nativeWordStore_frame _ _ kept disjoint 4 (by change 4 < 25; decide) _ address member,
    nativeWordMemset_frame heap _ kept smallDisjoint address member]

theorem nativeSetResizeSmallCopy_scratch (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat)
    (entries : List (PythonSetProbeEntry V)) (size : entries.length = 8)
    (represented : NativeSetTableWords heap dummy objectValue (object + 64) entries)
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeSetTableWords (nativeSetResizeSmallCopy heap object scratch) dummy objectValue scratch entries := by
  have copied := nativeSetTableWords_copy heap dummy objectValue (object + 64) scratch entries represented
  rw [size] at copied
  apply nativeSetTableWords_frame (nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8)) _ dummy objectValue scratch entries
    (by simpa [nativeSetSmallBuffer] using copied)
  intro address member
  rw [size] at member
  exact nativeSetResizeStartSmall_frame _ object _ separate address member

theorem nativeSetResizeSmallCopy_blank (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) :
    NativeSetTableWords (nativeSetResizeSmallCopy heap object scratch) dummy objectValue (object + 64) (List.replicate 8 .empty) :=
  nativeSetResizeStartSmall_blank _ dummy objectValue object

theorem nativeSetSmallCopy_disjoint (object scratch : Nat)
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeWordBuffersDisjoint (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8) :=
  nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) separate

def nativeSetResizeStartSmall_events (heap : NativeWordHeap) (object : Nat) : List NativeWordPrimitiveEvent :=
  let cleared := nativeWordMemset heap (nativeSetSmallBuffer object)
  let mask := nativeWordStore cleared (object + 32) 7
  let table := nativeWordStore mask (object + 40) (object + 64)
  [.memset (nativeSetSmallBuffer object), .store (nativeSetObjectBuffer object) 4 7,
    .store (nativeSetObjectBuffer object) 5 (object + 64), .store (nativeSetObjectBuffer object) 2 ((table (object + 24)).getD 0)]

theorem nativeSetResizeStartSmall_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    (owned : NativeWordOwns allocations (nativeSetObjectBuffer object)) :
    NativeOwnedWordRun allocations (nativeSetResizeStartSmall_events heap object) heap (nativeSetResizeStartSmall heap object) := by
  have smallOwned := nativeWordOwns_subview allocations _ _ owned (nativeSetSmall_subview object)
  unfold nativeSetResizeStartSmall_events nativeSetResizeStartSmall
  refine .next (.memset _ _ smallOwned) ?_
  refine .next (.store _ _ 4 7 owned (by change 4 < 25; decide)) ?_
  refine .next (.store _ _ 5 (object + 64) owned (by change 5 < 25; decide)) ?_
  exact .next (.store _ _ 2 _ owned (by change 2 < 25; decide)) (.done _)

def nativeSetResizeSmallCopy_events (heap : NativeWordHeap) (object scratch : Nat) : List NativeWordPrimitiveEvent :=
  .memcpy (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8) ::
    nativeSetResizeStartSmall_events (nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8)) object

theorem nativeSetResizeSmallCopy_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object scratch : Nat)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object))
    (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeOwnedWordRun allocations (nativeSetResizeSmallCopy_events heap object scratch) heap (nativeSetResizeSmallCopy heap object scratch) := by
  have smallOwned := nativeWordOwns_subview allocations _ _ objectOwned (nativeSetSmall_subview object)
  exact .next (.memcpy _ _ _ smallOwned scratchOwned rfl (nativeSetSmallCopy_disjoint object scratch separate))
    (nativeSetResizeStartSmall_owned allocations _ object objectOwned)

theorem nativeSetResizeSmallCopy_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (object scratch : Nat)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object))
    (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeWordHeapValid (nativeSetResizeSmallCopy heap object scratch) :=
  nativeOwnedWordRun_heap_valid allocations valid (nativeSetResizeSmallCopy_owned allocations heap object scratch objectOwned scratchOwned separate) heapValid

end LNF.Reducible
