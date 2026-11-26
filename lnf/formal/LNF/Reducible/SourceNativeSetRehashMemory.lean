module

public import LNF.Reducible.SourceNativeSetRehashViews

public section

/-! Native memory-order old-slot rebuild. Each NULL/dummy is skipped after
its actual key read; an active slot supplies its existing pointer/cache, then
NULL-only clean probing and key/hash stores update the SAME new table. The
stored used counter is outside this table-only loop and is never regenerated.
Actual allocation/free/header staging and native GC/refcount are separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetRehashMemoryRun (allocations : List NativeWordBuffer) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat) :
    Nat → List (PythonSetProbeEntry V) → NativeWordHeap → NativeWordHeap → Nat → Nat → Nat → Prop where
  | done (offset : Nat) (heap : NativeWordHeap) : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset [] heap heap 0 0 0
  | empty {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat} :
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor source offset) (todo.length + 1)) 0 0 →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits (offset + 1) todo heap result scans slots rounds →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset (.empty :: todo) heap result (scans + 1) slots rounds
  | dummy {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat} :
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor source offset) (todo.length + 1)) 0 dummy →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits (offset + 1) todo heap result scans slots rounds →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset (.dummy :: todo) heap result (scans + 1) slots rounds
  | active {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {key : V} {identity : Nat} {cached : Int}
      {position : Nat} {positions : List Nat} {probeRounds scans slots rounds : Nat} :
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor source offset) (todo.length + 1)) 0 identity →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor source offset) (todo.length + 1)) 1 (nativeSigned64Encode cached) →
      NativeSetEntryValid dummy objectValue (.active key identity cached) → position < 2 ^ tableBits →
      PythonSetCleanRun (nativeSetCleanKeyTable heap destination) 64 tableBits
        (pythonSetProbeInitial tableBits (nativeSetHashWord64 cached)) position positions probeRounds →
      NativeOwnedMemoryRun allocations
        (nativeSetKeyReadEvents heap destination (2 ^ tableBits) positions ++ nativeSetStoreEntry_memoryEvents dummy destination (2 ^ tableBits) position (.active key identity cached))
        heap (nativeSetStoreEntry heap dummy destination position (.active key identity cached)) →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits (offset + 1) todo
        (nativeSetStoreEntry heap dummy destination position (.active key identity cached)) result scans slots rounds →
      NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset (.active key identity cached :: todo) heap result
        (scans + 1) (positions.length + slots) (probeRounds + rounds)

theorem nativeSetRehashMemoryRun_memory (allocations : List NativeWordBuffer) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat) {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap result scans slots rounds) :
    ∃ events, NativeOwnedMemoryRun allocations events heap result := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | empty read tail ih | dummy read tail ih =>
    obtain ⟨events, memory⟩ := ih
    exact ⟨_, .next (.read read) memory⟩
  | active keyRead hashRead valid inside clean writes tail ih =>
    obtain ⟨events, memory⟩ := ih
    exact ⟨_, .next (.read keyRead) (.next (.read hashRead) (nativeOwnedMemoryRun_append allocations writes memory))⟩

theorem nativeSetRehashMemoryRun_heap_valid (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (dummy : Nat) (objectValue : Nat → V) (source sourceSlots destination tableBits : Nat) {offset : Nat} {todo : List (PythonSetProbeEntry V)}
    {heap result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap result scans slots rounds)
    (heapValid : NativeWordHeapValid heap) : NativeWordHeapValid result := by
  obtain ⟨events, memory⟩ := nativeSetRehashMemoryRun_memory allocations dummy objectValue source sourceSlots destination tableBits run
  exact nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid

theorem nativeSetRehashMemoryRun_scans (allocations : List NativeWordBuffer) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat) {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap result scans slots rounds) : scans = todo.length := by
  induction run with
  | done => rfl
  | empty read tail ih | dummy read tail ih | active keyRead hashRead valid inside clean writes tail ih => exact congrArg (fun count => count + 1) ih

theorem nativeSetRehashMemoryRun_frame (allocations : List NativeWordBuffer) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat) {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap result scans slots rounds)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (2 ^ tableBits)) kept) (address : Nat) (member : NativeWordMember kept address) :
    result address = heap address := by
  induction run with
  | done => rfl
  | empty read tail ih | dummy read tail ih => exact ih
  | active keyRead hashRead valid inside clean writes tail ih =>
    exact ih.trans (nativeSetStoreEntry_frame _ dummy destination _ _ _ inside kept separate address member)

theorem nativeSetRehashRun_lift (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat)
    (sourceOwned : NativeWordOwns allocations (nativeSetTableBuffer source sourceSlots))
    (destinationOwned : NativeWordOwns allocations (nativeSetTableBuffer destination (2 ^ tableBits)))
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (2 ^ tableBits)) (nativeSetTableBuffer source sourceSlots))
    {todo entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetRehashRun tableBits nativeSetHashWord64 todo entries result scans slots rounds) :
    ∀ (heap : NativeWordHeap), NativeWordHeapValid heap → ∀ (offset : Nat), offset + todo.length ≤ sourceSlots →
      NativeSetTableWords heap dummy objectValue (nativeSetOldCursor source offset) todo →
      entries.length = 2 ^ tableBits → NativeSetTableWords heap dummy objectValue destination entries →
      ∃ finalHeap, NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap finalHeap scans slots rounds ∧
        NativeSetTableWords finalHeap dummy objectValue destination result := by
  induction run with
  | done entries => intro heap heapValid offset sourceInside oldWords capacity newWords; exact ⟨heap, .done offset heap, newWords⟩
  | @empty todo entries result scans slots rounds tail ih =>
    intro heap heapValid offset sourceInside oldWords capacity newWords
    have reads := nativeSetRehash_head_reads allocations heap heapValid dummy objectValue source sourceSlots offset .empty todo oldWords sourceOwned sourceInside
    have nextWords := nativeSetTableWords_tail heap dummy objectValue _ .empty todo oldWords
    rw [← nativeSetOldCursor_next] at nextWords
    obtain ⟨finalHeap, later, represented⟩ := ih heap heapValid (offset + 1) (by simp only [List.length_cons] at sourceInside; omega) nextWords capacity newWords
    exact ⟨finalHeap, .empty reads.1 later, represented⟩
  | @dummy todo entries result scans slots rounds tail ih =>
    intro heap heapValid offset sourceInside oldWords capacity newWords
    have reads := nativeSetRehash_head_reads allocations heap heapValid dummy objectValue source sourceSlots offset .dummy todo oldWords sourceOwned sourceInside
    have nextWords := nativeSetTableWords_tail heap dummy objectValue _ .dummy todo oldWords
    rw [← nativeSetOldCursor_next] at nextWords
    obtain ⟨finalHeap, later, represented⟩ := ih heap heapValid (offset + 1) (by simp only [List.length_cons] at sourceInside; omega) nextWords capacity newWords
    exact ⟨finalHeap, .dummy reads.1 later, represented⟩
  | @active todo entries result key identity cached position positions probeRounds scans slots rounds clean tail ih =>
    intro heap heapValid offset sourceInside oldWords capacity newWords
    have reads := nativeSetRehash_head_reads allocations heap heapValid dummy objectValue source sourceSlots offset (.active key identity cached) todo oldWords sourceOwned sourceInside
    have owned : NativeWordOwns allocations (nativeSetTableBuffer destination entries.length) := by rw [capacity]; exact destinationOwned
    have inside := sourceSetCleanRun_inside entries tableBits capacity (nativeSetHashWord64 cached) clean
    have lifted := nativeSetCleanInsert_lift allocations heap heapValid dummy dummyPositive dummyBound objectValue destination entries newWords owned tableBits capacity
      (nativeSetHashWord64 cached) key identity cached reads.2.2 clean
    have prefixMemory := lifted.2.1
    rw [capacity] at prefixMemory
    have newHeapValid := nativeOwnedMemoryRun_heap_valid allocations allocationsValid prefixMemory heapValid
    have oldAfter := nativeSetRehash_source_store_frame heap dummy objectValue source sourceSlots offset destination (2 ^ tableBits) position
      (.active key identity cached :: todo) oldWords sourceInside (by rwa [capacity] at inside) separate (.active key identity cached)
    have nextWords := nativeSetTableWords_tail _ dummy objectValue _ (.active key identity cached) todo oldAfter
    rw [← nativeSetOldCursor_next] at nextWords
    obtain ⟨finalHeap, later, represented⟩ := ih _ newHeapValid (offset + 1) (by simp only [List.length_cons] at sourceInside; omega) nextWords
      ((sourceSetProbeWrite_length _ _ _).trans capacity) lifted.2.2
    exact ⟨finalHeap, .active reads.1 reads.2.1 reads.2.2 (by rwa [capacity] at inside) lifted.1 prefixMemory later, represented⟩

end LNF.Reducible
