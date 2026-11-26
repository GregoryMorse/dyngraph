module

public import LNF.Reducible.SourceNativeSetReceiverHistory

public section

/-! Explicit eight-byte iterator payload layout: two PyObject header words,
then si_set, si_used, si_pos and len. Literal client initialization and field
stores derive initialized owned words and frames. This conditional layout is
not an installed ABI, type/refcount/GC or allocator implementation theorem. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetIteratorBuffer (iterator : Nat) : NativeWordBuffer := ⟨iterator, 6⟩

structure NativeSetIteratorFields where
  setPointer : Nat
  used : Nat
  position : Nat
  lengthHint : Nat

@[expose] def NativeSetIteratorWords (heap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields) : Prop :=
  heap (iterator + 16) = some fields.setPointer ∧ heap (iterator + 24) = some fields.used ∧
    heap (iterator + 32) = some fields.position ∧ heap (iterator + 40) = some fields.lengthHint

@[expose] def nativeSetIteratorInitialFields (object used : Nat) : NativeSetIteratorFields := ⟨object, used, 0, used⟩

@[expose] def nativeSetIteratorInit (heap : NativeWordHeap) (iterator object used : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore (nativeWordStore (nativeWordStore heap (iterator + 16) object)
    (iterator + 24) used) (iterator + 32) 0) (iterator + 40) used

theorem nativeSetIteratorInit_words (heap : NativeWordHeap) (iterator object used : Nat)
    (objectBound : object < 2 ^ 64) (usedBound : used < 2 ^ 64) :
    NativeSetIteratorWords (nativeSetIteratorInit heap iterator object used) iterator (nativeSetIteratorInitialFields object used) := by
  simp [NativeSetIteratorWords, nativeSetIteratorInit, nativeSetIteratorInitialFields, nativeWordStore,
    Nat.mod_eq_of_lt objectBound, Nat.mod_eq_of_lt usedBound]

theorem nativeSetIteratorInit_frame (heap : NativeWordHeap) (iterator object used : Nat) (kept : NativeWordBuffer)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetIteratorInit heap iterator object used address = heap address := by
  unfold nativeSetIteratorInit
  rw [show iterator + 40 = nativeWordAddress (nativeSetIteratorBuffer iterator) 5 from rfl,
    nativeWordStore_frame _ _ kept separate 5 (by change 5 < 6; decide) _ address member,
    show iterator + 32 = nativeWordAddress (nativeSetIteratorBuffer iterator) 4 from rfl,
    nativeWordStore_frame _ _ kept separate 4 (by change 4 < 6; decide) _ address member,
    show iterator + 24 = nativeWordAddress (nativeSetIteratorBuffer iterator) 3 from rfl,
    nativeWordStore_frame _ _ kept separate 3 (by change 3 < 6; decide) _ address member,
    show iterator + 16 = nativeWordAddress (nativeSetIteratorBuffer iterator) 2 from rfl,
    nativeWordStore_frame _ _ kept separate 2 (by change 2 < 6; decide) _ address member]

theorem nativeSetIteratorWords_frame (heap after : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields)
    (frame : ∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → after address = heap address) :
    NativeSetIteratorWords after iterator fields :=
  ⟨(frame _ (nativeWordAddress_member _ 2 (by change 2 < 6; decide))).trans represented.1,
    (frame _ (nativeWordAddress_member _ 3 (by change 3 < 6; decide))).trans represented.2.1,
    (frame _ (nativeWordAddress_member _ 4 (by change 4 < 6; decide))).trans represented.2.2.1,
    (frame _ (nativeWordAddress_member _ 5 (by change 5 < 6; decide))).trans represented.2.2.2⟩

theorem nativeSetIteratorWords_store_position (heap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields) (position : Nat) (bounded : position < 2 ^ 64) :
    NativeSetIteratorWords (nativeWordStore heap (iterator + 32) position) iterator { fields with position := position } := by
  rcases represented with ⟨setWord, usedWord, positionWord, lengthWord⟩
  simp [NativeSetIteratorWords, nativeWordStore, setWord, usedWord, lengthWord, Nat.mod_eq_of_lt bounded]

theorem nativeSetIteratorWords_store_length (heap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields) (lengthHint : Nat) (bounded : lengthHint < 2 ^ 64) :
    NativeSetIteratorWords (nativeWordStore heap (iterator + 40) lengthHint) iterator { fields with lengthHint := lengthHint } := by
  rcases represented with ⟨setWord, usedWord, positionWord, lengthWord⟩
  simp [NativeSetIteratorWords, nativeWordStore, setWord, usedWord, positionWord, Nat.mod_eq_of_lt bounded]

theorem nativeSetIteratorWords_store_set (heap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields) (setPointer : Nat) (bounded : setPointer < 2 ^ 64) :
    NativeSetIteratorWords (nativeWordStore heap (iterator + 16) setPointer) iterator { fields with setPointer := setPointer } := by
  rcases represented with ⟨setWord, usedWord, positionWord, lengthWord⟩
  simp [NativeSetIteratorWords, nativeWordStore, usedWord, positionWord, lengthWord, Nat.mod_eq_of_lt bounded]

theorem nativeSetIteratorWords_store_used (heap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields) (used : Nat) (bounded : used < 2 ^ 64) :
    NativeSetIteratorWords (nativeWordStore heap (iterator + 24) used) iterator { fields with used := used } := by
  rcases represented with ⟨setWord, usedWord, positionWord, lengthWord⟩
  simp [NativeSetIteratorWords, nativeWordStore, setWord, positionWord, lengthWord, Nat.mod_eq_of_lt bounded]

theorem nativeSetIteratorWords_read (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (represented : NativeSetIteratorWords heap iterator fields) :
    NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 2 fields.setPointer ∧
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 3 fields.used ∧
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 4 fields.position ∧
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 5 fields.lengthHint :=
  ⟨⟨owned, by change 2 < 6; decide, represented.1⟩, ⟨owned, by change 3 < 6; decide, represented.2.1⟩,
    ⟨owned, by change 4 < 6; decide, represented.2.2.1⟩, ⟨owned, by change 5 < 6; decide, represented.2.2.2⟩⟩

@[expose] def nativeSetIteratorInit_events (iterator object used : Nat) : List NativeOwnedMemoryEvent :=
  [.write (.store (nativeSetIteratorBuffer iterator) 2 object), .read (nativeSetHeaderBuffer object) 3 used,
    .write (.store (nativeSetIteratorBuffer iterator) 3 used), .write (.store (nativeSetIteratorBuffer iterator) 4 0),
    .read (nativeSetHeaderBuffer object) 3 used, .write (.store (nativeSetIteratorBuffer iterator) 5 used)]

theorem nativeSetIteratorInit_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object used : Nat)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (readUsed : NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 3 used)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetHeaderBuffer object)) :
    NativeOwnedMemoryRun allocations (nativeSetIteratorInit_events iterator object used) heap (nativeSetIteratorInit heap iterator object used) := by
  have member := nativeWordAddress_member (nativeSetHeaderBuffer object) 3 (by change 3 < 8; decide)
  have firstRead : NativeOwnedWordRead allocations (nativeWordStore heap (iterator + 16) object) (nativeSetHeaderBuffer object) 3 used :=
    ⟨readUsed.owned, readUsed.inside, (nativeWordStore_frame heap _ _ separate 2 (by change 2 < 6; decide) object _ member).trans readUsed.observed⟩
  have lastRead : NativeOwnedWordRead allocations
      (nativeWordStore (nativeWordStore (nativeWordStore heap (iterator + 16) object) (iterator + 24) used) (iterator + 32) 0)
      (nativeSetHeaderBuffer object) 3 used := by
    refine ⟨readUsed.owned, readUsed.inside, ?_⟩
    exact (nativeWordStore_frame _ _ _ separate 4 (by change 4 < 6; decide) 0 _ member).trans
      ((nativeWordStore_frame _ _ _ separate 3 (by change 3 < 6; decide) used _ member).trans firstRead.observed)
  exact .next (.write (.store heap _ 2 object owned (by change 2 < 6; decide)))
    (.next (.read firstRead) (.next (.write (.store _ _ 3 used owned (by change 3 < 6; decide)))
      (.next (.write (.store _ _ 4 0 owned (by change 4 < 6; decide)))
        (.next (.read lastRead) (.next (.write (.store _ _ 5 used owned (by change 5 < 6; decide))) (.done _))))))

theorem nativeSetIteratorInit_heap_valid (heap : NativeWordHeap) (valid : NativeWordHeapValid heap) (iterator object used : Nat) :
    NativeWordHeapValid (nativeSetIteratorInit heap iterator object used) :=
  nativeWordStore_valid _ (nativeWordStore_valid _ (nativeWordStore_valid _ (nativeWordStore_valid _ valid _ _) _ _) _ _) _ _

end LNF.Reducible
