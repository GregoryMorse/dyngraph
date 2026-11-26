module

public import LNF.Reducible.SourceNativeSetCallPrefix

public section

/-! Recover actual pointer and cached-hash words from decoded entries.
NULL-only clean probing reads just key words; hash-word reads are reserved
for actual active old entries. Initialized owned read lists and key/hash
store runs retain source memory order. Native type/value/refcount/GC remains
the preceding explicit physical-interface obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeSetEntryDecode_inverse (dummy : Nat) (objectValue : Nat → V) (pointer cached : Nat)
    (cacheBound : cached < 2 ^ 64) (entry : PythonSetProbeEntry V)
    (decoded : nativeSetEntryDecode dummy objectValue pointer cached = some entry) : nativeSetEntryWords dummy entry = (pointer, cached) := by
  unfold nativeSetEntryDecode at decoded
  split at decoded
  · rename_i zero
    split at decoded
    · rename_i cacheZero
      cases decoded
      simp [nativeSetEntryWords, zero, cacheZero]
    · cases decoded
  · split at decoded
    · rename_i isDummy
      split at decoded
      · rename_i sentinel
        cases decoded
        simp [nativeSetEntryWords, isDummy, sentinel]
      · cases decoded
    · split at decoded
      · cases decoded
      · cases decoded
        simp only [nativeSetEntryWords, nativeSigned64Encode_decode cached cacheBound]

theorem nativeSetLoadEntry_exact_words (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat)
    (objectValue : Nat → V) (table index : Nat) (entry : PythonSetProbeEntry V)
    (loaded : nativeSetLoadEntry heap dummy objectValue table index = some entry) :
    heap (nativeSetKeyAddress table index) = some (nativeSetEntryWords dummy entry).1 ∧
    heap (nativeSetHashAddress table index) = some (nativeSetEntryWords dummy entry).2 := by
  obtain ⟨pointer, cached, key, cache, decoded⟩ := nativeSetLoadEntry_words heap dummy objectValue table index entry loaded
  rw [nativeSetEntryDecode_inverse dummy objectValue pointer cached (heapValid _ cached cache) entry decoded]
  exact ⟨key, cache⟩

@[expose] def nativeSetKeyReadEvents (heap : NativeWordHeap) (table slots : Nat) (positions : List Nat) : List NativeOwnedMemoryEvent :=
  positions.map fun index => .read (nativeSetTableBuffer table slots) (2 * index) ((heap (nativeSetKeyAddress table index)).getD 0)

theorem nativeSetKeyReadEvents_run (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (table slots : Nat)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table slots)) (positions : List Nat)
    (initialized : ∀ index, index ∈ positions → index < slots ∧ ∃ pointer, heap (nativeSetKeyAddress table index) = some pointer) :
    NativeOwnedMemoryRun allocations (nativeSetKeyReadEvents heap table slots positions) heap heap := by
  induction positions with
  | nil => exact .done heap
  | cons index rest ih =>
    obtain ⟨inside, pointer, observed⟩ := initialized index List.mem_cons_self
    refine .next (.read ⟨owned, by change 2 * index < 2 * slots; omega, ?_⟩)
      (ih (fun other present => initialized other (List.mem_cons_of_mem index present)))
    rw [← nativeSetKeyAddress_word table slots index]
    exact nativeSetInitialized_getD heap _ pointer observed

@[expose] def nativeSetStoreEntry_memoryEvents (dummy table slots index : Nat) (entry : PythonSetProbeEntry V) : List NativeOwnedMemoryEvent :=
  [.write (.store (nativeSetTableBuffer table slots) (2 * index) (nativeSetEntryWords dummy entry).1),
    .write (.store (nativeSetTableBuffer table slots) (2 * index + 1) (nativeSetEntryWords dummy entry).2)]

theorem nativeSetStoreEntry_memoryRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots index : Nat)
    (entry : PythonSetProbeEntry V) (owned : NativeWordOwns allocations (nativeSetTableBuffer table slots)) (inside : index < slots) :
    NativeOwnedMemoryRun allocations (nativeSetStoreEntry_memoryEvents dummy table slots index entry) heap (nativeSetStoreEntry heap dummy table index entry) := by
  unfold nativeSetStoreEntry_memoryEvents nativeSetStoreEntry
  rw [nativeSetKeyAddress_word table slots index, nativeSetHashAddress_word table slots index]
  refine .next (.write (.store _ _ (2 * index) _ owned (by change 2 * index < 2 * slots; omega))) ?_
  exact .next (.write (.store _ _ (2 * index + 1) _ owned (by change 2 * index + 1 < 2 * slots; omega))) (.done _)

end LNF.Reducible
