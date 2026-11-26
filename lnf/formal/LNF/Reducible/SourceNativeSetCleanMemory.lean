module

public import LNF.Reducible.SourceNativeSetEntryReads

public section

/-! Literal key-pointer-only clean scan over native words and the SAME
returned key/hash store. Cached words/equality are not consulted by clean
probing. Actual initialized key reads and stores form a chronological owned
memory run. This is callback-free array/word refinement, not installed-C/
allocator/refcount/GC/byte/compiler or full runtime completion. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetCleanKeyTable (heap : NativeWordHeap) (table index : Nat) : PythonSetProbeEntry Unit :=
  if heap (nativeSetKeyAddress table index) = some 0 then .empty else .dummy

theorem nativeSetCleanKeyTable_at (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy)
    (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries) (index : Nat) (inside : index < entries.length) :
    pythonSetCleanEntry (sourceSetProbeArray entries index) = nativeSetCleanKeyTable heap table index := by
  have words := nativeSetLoadEntry_exact_words heap heapValid dummy objectValue table index _ (represented index inside)
  have valid := nativeSetTableWords_entries_valid heap heapValid dummy objectValue table entries represented index inside
  unfold nativeSetCleanKeyTable
  rw [words.1]
  cases entry : sourceSetProbeArray entries index with
  | empty => simp [pythonSetCleanEntry, nativeSetEntryWords]
  | dummy => simp [pythonSetCleanEntry, nativeSetEntryWords, Nat.ne_of_gt dummyPositive]
  | active key pointer cached =>
    rw [entry] at valid
    simp [pythonSetCleanEntry, nativeSetEntryWords, Nat.ne_of_gt valid.1]

theorem nativeSetCleanRun_lift (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy)
    (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries) (tableBits : Nat) (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    PythonSetCleanRun (nativeSetCleanKeyTable heap table) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds := by
  have erased := pythonSetCleanRun_to_probe _ 64 tableBits run
  have same : ∀ index, index < 2 ^ tableBits → pythonSetCleanEntry (sourceSetProbeArray entries index) =
      pythonSetCleanEntry (nativeSetCleanKeyTable heap table index) := by
    intro index inside
    rw [nativeSetCleanKeyTable_at heap heapValid dummy dummyPositive objectValue table entries represented index (by rwa [capacity])]
    unfold nativeSetCleanKeyTable
    split <;> rfl
  have projected := nativeSetProbeRun_congr _ _ 64 tableBits () 0 0 same erased (pythonSetProbeInitial_inside tableBits hashWord)
  exact (pythonSetCleanRun_from_probe _ 64 tableBits projected).2.2

theorem nativeSetCleanRun_owned_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap)
    (dummy : Nat) (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) (tableBits : Nat) (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    NativeOwnedMemoryRun allocations (nativeSetKeyReadEvents heap table entries.length positions) heap heap := by
  apply nativeSetKeyReadEvents_run allocations heap table entries.length owned positions
  intro index present
  have inside := pythonSetCleanRun_indices _ 64 tableBits run (pythonSetProbeInitial_inside tableBits hashWord) index present
  have arrayInside : index < entries.length := by rwa [capacity]
  have words := nativeSetLoadEntry_exact_words heap heapValid dummy objectValue table index _ (represented index arrayInside)
  exact ⟨arrayInside, (nativeSetEntryWords dummy (sourceSetProbeArray entries index)).1, words.1⟩

theorem nativeSetCleanInsert_lift (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap)
    (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V) (table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) (tableBits : Nat) (capacity : entries.length = 2 ^ tableBits) (hashWord : Nat)
    (key : V) (identity : Nat) (cached : Int) (valid : NativeSetEntryValid dummy objectValue (.active key identity cached))
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds) :
    PythonSetCleanRun (nativeSetCleanKeyTable heap table) 64 tableBits (pythonSetProbeInitial tableBits hashWord) position positions rounds ∧
    NativeOwnedMemoryRun allocations
      (nativeSetKeyReadEvents heap table entries.length positions ++ nativeSetStoreEntry_memoryEvents dummy table entries.length position (.active key identity cached)) heap
      (nativeSetStoreEntry heap dummy table position (.active key identity cached)) ∧
    NativeSetTableWords (nativeSetStoreEntry heap dummy table position (.active key identity cached)) dummy objectValue table
      (sourceSetProbeWrite entries position (.active key identity cached)) := by
  have inside := sourceSetCleanRun_inside entries tableBits capacity hashWord run
  exact ⟨nativeSetCleanRun_lift heap heapValid dummy dummyPositive objectValue table entries represented tableBits capacity hashWord run,
    nativeOwnedMemoryRun_append allocations (nativeSetCleanRun_owned_reads allocations heap heapValid dummy objectValue table entries represented owned tableBits capacity hashWord run)
      (nativeSetStoreEntry_memoryRun allocations heap dummy table entries.length position _ owned inside),
    nativeSetStoreEntry_array heap dummy dummyPositive dummyBound objectValue table entries represented position inside _ valid⟩

theorem nativeSetCleanInsert_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap)
    (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V) (table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) (tableBits : Nat) (fits : tableBits ≤ 64)
    (capacity : entries.length = 2 ^ tableBits) (space : (sourceSetProbeMetadata entries).filled < entries.length)
    (key : V) (identity : Nat) (cached : Int) (valid : NativeSetEntryValid dummy objectValue (.active key identity cached)) :
    ∃ position positions rounds,
      PythonSetCleanRun (sourceSetProbeArray entries) 64 tableBits (pythonSetProbeInitial tableBits (nativeSetHashWord64 cached)) position positions rounds ∧
      PythonSetCleanRun (nativeSetCleanKeyTable heap table) 64 tableBits (pythonSetProbeInitial tableBits (nativeSetHashWord64 cached)) position positions rounds ∧
      NativeOwnedMemoryRun allocations
        (nativeSetKeyReadEvents heap table entries.length positions ++ nativeSetStoreEntry_memoryEvents dummy table entries.length position (.active key identity cached)) heap
        (nativeSetStoreEntry heap dummy table position (.active key identity cached)) ∧
      NativeSetTableWords (nativeSetStoreEntry heap dummy table position (.active key identity cached)) dummy objectValue table
        (sourceSetProbeWrite entries position (.active key identity cached)) ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) := by
  obtain ⟨position, positions, rounds, run, bound⟩ := sourceSetCleanRun_exists entries tableBits fits capacity space _ (nativeSetHashWord64_bound cached)
  have lifted := nativeSetCleanInsert_lift allocations heap heapValid dummy dummyPositive dummyBound objectValue table entries represented owned tableBits capacity
    (nativeSetHashWord64 cached) key identity cached valid run
  exact ⟨position, positions, rounds, run, lifted.1, lifted.2.1, lifted.2.2, bound⟩

end LNF.Reducible
