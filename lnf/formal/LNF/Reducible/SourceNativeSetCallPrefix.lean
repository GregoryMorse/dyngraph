module

public import LNF.Reducible.SourceNativeSetProbe

public section

/-! Derive the native memory prefix of EVERY preceding stored-call branch
from the SAME actual lookup. Native loaded-table control has the same returned
index and costs, with all executed reads initialized/owned. Normal existing/
missing branches have no table/counter writes; unused add preserves its prefix
even when resize later fails. Full native resize/rehash/free and refcount/callback
completion are deliberately not supplied or inferred from a decoded call. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetCallPrefixHeap (heap : NativeWordHeap) (dummy object table : Nat) (query : V) (identity : Nat) (hash : Int)
    (adding : Bool) (answer : Nat × Bool) : NativeWordHeap :=
  if adding then if answer.2 then heap else nativeSetAddPrefix heap dummy object table answer.1 query identity hash
  else if answer.2 then nativeSetDiscardPrefix (V := V) heap dummy object table answer.1 else heap

@[expose] def nativeSetCallPrefixState (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int)
    (adding : Bool) (answer : Nat × Bool) : SourceSetStoredState V :=
  if adding then if answer.2 then state else sourceSetStoredAdded state query identity hash answer.1
  else if answer.2 then sourceSetStoredDiscarded state answer.1 else state

@[expose] def nativeSetCallPrefixEvents (heap : NativeWordHeap) (dummy object table slots identity : Nat) (hash : Int)
    (adding : Bool) (answer : Nat × Bool) : List NativeOwnedMemoryEvent :=
  if adding then if answer.2 then [] else nativeSetAddPrefix_events heap object table slots answer.1 identity hash
  else if answer.2 then nativeSetDiscardPrefix_events (V := V) heap dummy object table slots answer.1 else []

theorem sourceNativeSetLookupPrefix_project (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    (entryValid : NativeSetEntryValid dummy objectValue (.active query identity hash)) (adding : Bool)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (lookup : PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity hash
      (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons) :
    PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity hash
      (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons ∧
    NativeOwnedMemoryRun allocations (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash adding answer) heap
      (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) ∧
    NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) dummy objectValue object table
      (nativeSetCallPrefixState state query identity hash adding answer) := by
  have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity hash hashWord lookup
  have bounds := nativeSetStored_counter_bounds elementBytes pointerBytes state countMatch allocation metadata
  have wider : 2 ^ 63 < 2 ^ 64 := by decide
  have usedBound : state.metadata.used + 1 < 2 ^ 64 := by omega
  have fillBound : state.metadata.filled + 1 < 2 ^ 64 := by omega
  refine ⟨nativeSetProbeRun_lift heap dummy objectValue table state.array.entries represented.2.2.2.2.1 state.array.tableBits allocation.1 query identity hash hashWord lookup, ?_⟩
  rcases answer with ⟨index, found⟩
  cases adding <;> cases found
  · exact ⟨.done heap, represented⟩
  · exact ⟨nativeSetDiscardPrefix_owned allocations heap dummy objectValue object table state represented storage index inside,
      nativeSetDiscardPrefix_stored heap dummy dummyPositive dummyBound objectValue object table state represented storage.2.2 index inside (by omega)⟩
  · exact ⟨nativeSetAddPrefix_owned allocations heap dummy objectValue object table state represented storage index inside query identity hash,
      nativeSetAddPrefix_stored heap dummy dummyPositive dummyBound objectValue object table state represented storage.2.2 index inside query identity hash entryValid fillBound usedBound⟩
  · exact ⟨.done heap, represented⟩

theorem sourceNativeSetLookupPrefix_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat)
    (word : hashWord < 2 ^ 64) (entryValid : NativeSetEntryValid dummy objectValue (.active query identity hash)) (adding : Bool) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity hash
        (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity hash
        (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons ∧
      NativeOwnedMemoryRun allocations (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash adding answer) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) ∧
      NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) dummy objectValue object table
        (nativeSetCallPrefixState state query identity hash adding answer) ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length := by
  obtain ⟨answer, positions, rounds, comparisons, lookup, native, bounds⟩ := nativeSetProbeRun_exists elementBytes pointerBytes allocations heap dummy
    objectValue object table state represented storage allocation metadata query identity hash hashWord word
  have projected := sourceNativeSetLookupPrefix_project elementBytes pointerBytes allocations heap dummy dummyPositive dummyBound objectValue object table state
    represented storage countMatch allocation metadata query identity hash hashWord entryValid adding lookup
  exact ⟨answer, positions, rounds, comparisons, lookup, projected.1, projected.2.1, projected.2.2, bounds.1, bounds.2.1, bounds.2.2.1⟩

theorem sourceNativeSetStoredCall_prefix (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (entryValid : NativeSetEntryValid dummy objectValue (.active query identity (hash query)))
    {adding : Bool} {outcome : Option PythonSetMutationBranch} {result : SourceSetStoredState V} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost) :
    ∃ answer,
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
      NativeOwnedMemoryRun allocations (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity (hash query) adding answer) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity (hash query) adding answer) ∧
      NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity (hash query) adding answer) dummy objectValue object table
        (nativeSetCallPrefixState state query identity (hash query) adding answer) := by
  have lift := sourceNativeSetLookupPrefix_project elementBytes pointerBytes allocations heap dummy dummyPositive dummyBound objectValue object table state
    represented storage countMatch allocation metadata query identity (hash query) (hashWord (hash query)) entryValid
  cases run with
  | @addExisting state position positions rounds comparisons lookup => exact ⟨(position, true), lookup, lift true lookup⟩
  | @addStay state position positions rounds comparisons lookup stay => exact ⟨(position, false), lookup, lift true lookup⟩
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize => exact ⟨(position, false), lookup, lift true lookup⟩
  | @addMemoryError state position positions rounds comparisons lookup grow large failed => exact ⟨(position, false), lookup, lift true lookup⟩
  | @discardMissing state position positions rounds comparisons lookup => exact ⟨(position, false), lookup, lift false lookup⟩
  | @discardFound state position positions rounds comparisons lookup => exact ⟨(position, true), lookup, lift false lookup⟩

theorem sourceNativeSetStoredCall_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (hash : V → Int) (hashWord : Int → Nat)
    (word : ∀ cached, hashWord cached < 2 ^ 64) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    (entryValid : NativeSetEntryValid dummy objectValue (.active query identity (hash query))) (adding : Bool) :
    ∃ outcome result cost answer,
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
      NativeOwnedMemoryRun allocations (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity (hash query) adding answer) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity (hash query) adding answer) ∧
      NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity (hash query) adding answer) dummy objectValue object table
        (nativeSetCallPrefixState state query identity (hash query) adding answer) := by
  obtain ⟨outcome, result, cost, run⟩ := sourceSetStoredCallRun_exists elementBytes pointerBytes hash hashWord word malloc query identity adding state countMatch allocation metadata
  obtain ⟨answer, lookup, native, memory, representedAfter⟩ := sourceNativeSetStoredCall_prefix elementBytes pointerBytes allocations heap dummy dummyPositive dummyBound
    objectValue object table state represented storage countMatch allocation metadata hash hashWord malloc query identity entryValid run
  exact ⟨outcome, result, cost, answer, run, native, memory, representedAfter⟩

theorem nativeSetReadAddGuard_reject_projection (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity index : Nat) (hash : Int)
    (represented : NativeSetStoredWords heap dummy objectValue object table (sourceSetStoredAdded state query identity hash index)) :
    nativeSetReadAddGuard heap object = some false ↔ ¬ SourceSetStoredGuard state := by
  unfold nativeSetReadAddGuard
  rw [represented.1, represented.2.2.1]
  simp [sourceSetStoredAdded, SourceSetStoredGuard]

theorem sourceNativeSetDiscardPrefix_positive (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (query : V) (identity : Nat)
    (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries))
    {position : Nat} {positions : List Nat} {rounds comparisons : Nat}
    (lookup : PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
      (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons) :
    0 < state.metadata.used ∧ nativeSigned64Decode (state.metadata.used - 1) = (state.metadata.used : Int) - 1 := by
  have positive := sourceSetStoredDiscard_positive hash hashWord query identity state countMatch lookup
  have bounds := nativeSetStored_counter_bounds elementBytes pointerBytes state countMatch allocation metadata
  refine ⟨positive, ?_⟩
  rw [nativeSetSigned64Decode_nonnegative _ (by omega)]
  omega

theorem nativeSetCallPrefix_length (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool) :
    (nativeSetCallPrefixState state query identity hash adding answer).array.entries.length = state.array.entries.length := by
  rcases answer with ⟨index, found⟩
  cases adding <;> cases found <;>
    simp [nativeSetCallPrefixState, sourceSetStoredAdded, sourceSetStoredDiscarded, sourceSetCallAdded, sourceSetCallDiscarded,
      sourceSetArrayWriteState, sourceSetProbeWrite_length]

theorem nativeSetCallPrefix_storage (allocations : List NativeWordBuffer) (object table : Nat) (state : SourceSetStoredState V)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool) :
    NativeSetStorage allocations object table (nativeSetCallPrefixState state query identity hash adding answer).array.entries.length := by
  rw [nativeSetCallPrefix_length]
  exact storage

theorem sourceNativeSetLookupPrefix_matches (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state)
    (capacity : state.array.entries.length = 2 ^ state.array.tableBits) (query : V) (identity : Nat) (hash : Int) (hashWord : Nat) (adding : Bool)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (lookup : PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity hash
      (pythonSetProbeInitial state.array.tableBits hashWord) answer positions rounds comparisons) :
    SourceSetStoredMatches (nativeSetCallPrefixState state query identity hash adding answer) := by
  have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits capacity query identity hash hashWord lookup
  rcases answer with ⟨index, found⟩
  cases adding <;> cases found
  · exact countMatch
  · obtain ⟨key, pointer, active, matched⟩ := sourceSetProbeRun_active state.array.entries state.array.tableBits query identity hash hashWord lookup rfl
    have counts := sourceSetProbeWrite_discard_counts state.array.entries index inside key pointer hash active
    change { state.metadata with used := state.metadata.used - 1 } = _
    rw [countMatch]
    exact counts.symm
  · have empty := sourceSetProbeRun_unused state.array.entries state.array.tableBits query identity hash hashWord lookup rfl
    have counts := sourceSetProbeWrite_add_counts state.array.entries index inside empty query identity hash
    change (⟨state.metadata.capacity, state.metadata.used + 1, state.metadata.filled + 1⟩ : PythonSetMetadata) = _
    rw [countMatch]
    exact counts.symm
  · exact countMatch

@[expose] def nativeSetHashWord64 (cached : Int) : Nat := nativeSigned64Encode cached % 2 ^ 64

theorem nativeSetHashWord64_bound (cached : Int) : nativeSetHashWord64 cached < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem nativeSetHashWord64_valid (cached : Int) (valid : NativeSigned64Valid cached) : nativeSetHashWord64 cached = nativeSigned64Encode cached :=
  Nat.mod_eq_of_lt (nativeSigned64Encode_bound cached valid)

theorem sourceNativeSetLookupPrefix_word_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes) (allocations : List NativeWordBuffer)
    (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (query : V) (identity : Nat) (hash : Int)
    (entryValid : NativeSetEntryValid dummy objectValue (.active query identity hash)) (adding : Bool) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity hash
        (pythonSetProbeInitial state.array.tableBits (nativeSetHashWord64 hash)) answer positions rounds comparisons ∧
      NativeOwnedMemoryRun allocations (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash adding answer) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) ∧
      NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) dummy objectValue object table
        (nativeSetCallPrefixState state query identity hash adding answer) ∧
      SourceSetStoredMatches (nativeSetCallPrefixState state query identity hash adding answer) ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length := by
  obtain ⟨answer, positions, rounds, comparisons, lookup, native, memory, afterWords, bounds⟩ := sourceNativeSetLookupPrefix_exists elementBytes pointerBytes
    allocations heap dummy dummyPositive dummyBound objectValue object table state represented storage countMatch allocation metadata query identity hash
    (nativeSetHashWord64 hash) (nativeSetHashWord64_bound hash) entryValid adding
  exact ⟨answer, positions, rounds, comparisons, native, memory, afterWords,
    sourceNativeSetLookupPrefix_matches state countMatch allocation.1 query identity hash _ adding lookup, bounds⟩

end LNF.Reducible
