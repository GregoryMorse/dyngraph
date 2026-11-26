module

public import LNF.Reducible.SourceNativeSetMutationOwned

public section

/-! SAME frozen-key probe control over native loaded entries. The ghost
decoder is total outside initialized in-range storage; actual executed
indices are proved inside and their owned initialized key/hash reads exist.
Logical stable-key equality/type/hash remains the preceding API boundary,
not a claim that native callback/refcount or machine cost is verified. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetProbeArray (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table index : Nat) : PythonSetProbeEntry V :=
  (nativeSetLoadEntry heap dummy objectValue table index).getD .empty

theorem nativeSetProbeArray_at (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (index : Nat) (inside : index < entries.length) : nativeSetProbeArray heap dummy objectValue table index = sourceSetProbeArray entries index := by
  unfold nativeSetProbeArray
  rw [represented index inside]
  rfl

theorem nativeSetProbeScan_congr (left right : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) (window : List Nat)
    (same : ∀ index, index ∈ window → left index = right index) :
    pythonSetProbeScan left query identity hash window = pythonSetProbeScan right query identity hash window := by
  induction window with
  | nil => rfl
  | cons index rest ih =>
    have atIndex := same index (List.mem_cons_self)
    have tail := ih (fun other present => same other (List.mem_cons_of_mem index present))
    simp only [pythonSetProbeScan, atIndex, tail]

theorem nativeSetProbeRun_congr (left right : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat) (query : V) (identity : Nat) (hash : Int)
    (same : ∀ index, index < 2 ^ tableBits → left index = right index)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun left wordBits tableBits query identity hash state answer positions rounds comparisons)
    (inside : state.index < 2 ^ tableBits) : PythonSetProbeRun right wordBits tableBits query identity hash state answer positions rounds comparisons := by
  induction run with
  | @found state answer found =>
    have scan := nativeSetProbeScan_congr left right query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)
      (fun index present => same index (pythonSetProbeWindow_indices _ _ inside index present))
    rw [scan] at found ⊢
    exact .found found
  | @next state answer positions rounds comparisons missing rest ih =>
    have scan := nativeSetProbeScan_congr left right query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)
      (fun index present => same index (pythonSetProbeWindow_indices _ _ inside index present))
    rw [scan] at missing ⊢
    exact .next missing (ih (pythonSetProbeAdvance_inside wordBits tableBits state))

theorem nativeSetProbeRun_lift (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (tableBits : Nat) (capacity : entries.length = 2 ^ tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) :
    PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 tableBits query identity hash
      (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons :=
  nativeSetProbeRun_congr _ _ 64 tableBits query identity hash
    (fun index inside => (nativeSetProbeArray_at heap dummy objectValue table entries represented index (by rwa [capacity])).symm)
    run (pythonSetProbeInitial_inside tableBits hashWord)

theorem nativeSetProbeRun_owned_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) (tableBits : Nat) (capacity : entries.length = 2 ^ tableBits)
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 tableBits query identity hash (pythonSetProbeInitial tableBits hashWord) answer positions rounds comparisons) :
    ∀ index, index ∈ positions → ∃ pointer cached,
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * index) pointer ∧
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * index + 1) cached ∧
      nativeSetEntryDecode dummy objectValue pointer cached = some (sourceSetProbeArray entries index) := by
  intro index present
  have inside := pythonSetProbeRun_indices _ 64 tableBits query identity hash run (pythonSetProbeInitial_inside tableBits hashWord) index present
  exact nativeSetTableWords_read_entry allocations heap dummy objectValue table entries represented owned index (by rwa [capacity])

theorem nativeSetProbeRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries))
    (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (word : hashWord < 2 ^ 64) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity hash
        (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity hash
        (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ index, index ∈ positions → nativeSetLoadEntry heap dummy objectValue table index = some (sourceSetProbeArray state.array.entries index) := by
  have signed := sourceSetArrayAllocationValid_bits elementBytes pointerBytes state.array allocation
  obtain ⟨answer, positions, rounds, comparisons, run, bound⟩ := sourceSetProbeArray_lookup_exists state.array.entries state.array.tableBits
    (by omega) allocation.1 metadata.2.1 query identity hash hashWord word
  refine ⟨answer, positions, rounds, comparisons, run, nativeSetProbeRun_lift heap dummy objectValue table state.array.entries represented.2.2.2.2.1
    state.array.tableBits allocation.1 query identity hash hashWord run, bound.1, bound.2.1, bound.2.2.1, ?_⟩
  intro index present
  exact represented.2.2.2.2.1 index (bound.2.2.2 index present).1

end LNF.Reducible
