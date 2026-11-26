module

public import LNF.Reducible.SourceNativeSetResizeDriver

public section

/-! Ordinary-input stored set calls compose the SAME native lookup, counter/
entry writes, actual post-write guard/minimum, and selected resize client path.
All normal and allocation-error results are constructed with native fields,
current storage, counts and decoded call matching. Refcount, callbacks, exception
objects, allocator implementation and installed byte/machine code remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeSetCallPrefix_allocation (elementBytes : Nat) (state : SourceSetStoredState V)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array) (query : V) (identity : Nat) (hash : Int)
    (adding : Bool) (answer : Nat × Bool) :
    SourceSetArrayAllocationValid elementBytes (nativeSetCallPrefixState state query identity hash adding answer).array := by
  rcases answer with ⟨index, found⟩
  cases adding <;> cases found
  · exact allocation
  · exact sourceSetArrayAllocationValid_write elementBytes state.array allocation _ (sourceSetProbeWrite_length _ _ _)
  · exact sourceSetArrayAllocationValid_write elementBytes state.array allocation _ (sourceSetProbeWrite_length _ _ _)
  · exact allocation

@[expose] def nativeSetCallPrefixResult (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool) : NativeSetResizeDriverResult V :=
  ⟨table, nativeSetCallPrefixState state query identity hash adding answer, allocations,
    nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer, 0, 0, 0⟩

inductive NativeSetStoredCallClientPath (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (malloc : Nat → Option Nat) :
    Bool → Nat × Bool → Option NativeSetResizeChoice → NativeSetResizeDriverResult V → Prop where
  | prefixOnly (adding : Bool) (answer : Nat × Bool)
      (quiet : adding = false ∨ answer.2 = true ∨
        nativeSetReadAddGuard (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) object = some true)
      (memory : NativeOwnedMemoryRun allocations
        (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash adding answer) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer)) :
      NativeSetStoredCallClientPath allocations heap dummy object table state query identity hash malloc adding answer none
        (nativeSetCallPrefixResult allocations heap dummy object table state query identity hash adding answer)
  | resize (position : Nat) (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult V)
      (memory : NativeOwnedMemoryRun allocations
        (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash true (position, false)) heap
        (nativeSetCallPrefixHeap heap dummy object table query identity hash true (position, false)))
      (guard : nativeSetReadAddGuard (nativeSetCallPrefixHeap heap dummy object table query identity hash true (position, false)) object = some false)
      (minimum : nativeSetReadAddMinimum (nativeSetCallPrefixHeap heap dummy object table query identity hash true (position, false)) object = some (sourceSetStoredMinimum state))
      (selected : nativeSetResizeChoice (nativeSetCallPrefixHeap heap dummy object table query identity hash true (position, false)) object (sourceSetStoredMinimum state) malloc = some choice)
      (resize : NativeSetResizeClientPath object table state.array.entries.length (sourceSetStoredMinimum state) malloc choice allocations
        (nativeSetCallPrefixHeap heap dummy object table query identity hash true (position, false)) result.allocations result.heap) :
      NativeSetStoredCallClientPath allocations heap dummy object table state query identity hash malloc true (position, false) (some choice) result

@[expose] def NativeSetStoredCallClientPost (dummy : Nat) (objectValue : Nat → V) (object : Nat) (result : NativeSetResizeDriverResult V) : Prop :=
  NativeWordAllocationsValid result.allocations ∧ NativeWordHeapValid result.heap ∧
    NativeSetStoredWords result.heap dummy objectValue object result.destination result.state ∧
    NativeSetStorage result.allocations object result.destination result.state.array.entries.length ∧
    SourceSetStoredMatches result.state ∧ SourceSetArrayAllocationValid 16 result.state.array

theorem nativeSetCallPrefixResult_post (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (storage : NativeSetStorage allocations object table state.array.entries.length)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool)
    (memory : NativeOwnedMemoryRun allocations
      (nativeSetCallPrefixEvents (V := V) heap dummy object table state.array.entries.length identity hash adding answer) heap
      (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer))
    (represented : NativeSetStoredWords (nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer) dummy objectValue object table
      (nativeSetCallPrefixState state query identity hash adding answer))
    (countMatch : SourceSetStoredMatches (nativeSetCallPrefixState state query identity hash adding answer)) :
    NativeSetStoredCallClientPost dummy objectValue object (nativeSetCallPrefixResult allocations heap dummy object table state query identity hash adding answer) :=
  ⟨allocationsValid, nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid, represented,
    nativeSetCallPrefix_storage allocations object table state storage query identity hash adding answer, countMatch,
    nativeSetCallPrefix_allocation 16 state allocation query identity hash adding answer⟩

theorem nativeSetStoredCallClient_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object table scratch : Nat) (hash : V → Int) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (countMatch : SourceSetStoredMatches state) (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries))
    (owner : table ≠ object + 64 → nativeSetTableBuffer table state.array.entries.length ∈ allocations)
    (oldSeparate : table ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) (nativeSetObjectBuffer object))
    (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (scratchSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8))
    (query : V) (identity : Nat) (entryValid : NativeSetEntryValid dummy objectValue (.active query identity (hash query))) (adding : Bool) :
    ∃ outcome choice result cost answer,
      SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state outcome result.state cost ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (nativeSetHashWord64 (hash query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
      NativeSetStoredCallClientPath allocations heap dummy object table state query identity (hash query) malloc adding answer choice result ∧
      NativeSetStoredCallClientPost dummy objectValue object result ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans = result.scans ∧ cost.resizeSlots = result.slots ∧ cost.resizeRounds = result.rounds := by
  obtain ⟨answer, positions, rounds, comparisons, lookup, native, memory, afterWords, bounds⟩ := sourceNativeSetLookupPrefix_exists 16 (by decide)
    allocations heap dummy dummyPositive dummyBound objectValue object table state represented storage countMatch allocation metadata query identity (hash query)
    (nativeSetHashWord64 (hash query)) (nativeSetHashWord64_bound _) entryValid adding
  have afterMatches := sourceNativeSetLookupPrefix_matches state countMatch allocation.1 query identity (hash query) _ adding lookup
  have prefixPost := nativeSetCallPrefixResult_post allocations allocationsValid heap heapValid dummy objectValue object table state storage allocation
    query identity (hash query) adding answer memory afterWords afterMatches
  rcases answer with ⟨position, found⟩
  cases adding with
  | false =>
    cases found with
    | false =>
      exact ⟨some .discardMissing, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
        .discardMissing lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | true =>
      exact ⟨some .discardFound, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .discardFound lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
  | true =>
    cases found with
    | true =>
      exact ⟨some .addExisting, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .addExisting lookup, native, .prefixOnly true _ (Or.inr (Or.inl rfl)) memory, prefixPost, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | false =>
      by_cases stay : SourceSetStoredGuard state
      · have guard := (nativeSetReadAddGuard_projection _ dummy objectValue object table state query identity position (hash query) afterWords).mpr stay
        exact ⟨some .addUnused, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
          .addStay lookup stay, native, .prefixOnly true _ (Or.inr (Or.inr guard)) memory, prefixPost,
          bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
      · have guard := (nativeSetReadAddGuard_reject_projection _ dummy objectValue object table state query identity position (hash query) afterWords).mpr stay
        have minimum := nativeSetReadAddMinimum_projection _ dummy objectValue object table state query identity position (hash query) afterWords
        have signed : sourceSetStoredMinimum state < 2 ^ 63 := by
          rw [sourceSetStoredMatches_minimum state countMatch]
          exact sourceSetArrayAllocationValid_add_minimum 16 (by decide) state.array allocation metadata
        have request : (sourceSetStoredAdded state query identity (hash query) position).metadata.used ≤ sourceSetStoredMinimum state :=
          (pythonSetAddMinimum_bounds _).1
        have afterAllocation := nativeSetCallPrefix_allocation 16 state allocation query identity (hash query) true (position, false)
        have afterStorage := nativeSetCallPrefix_storage allocations object table state storage query identity (hash query) true (position, false)
        have afterValid := nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid
        have length := nativeSetCallPrefix_length state query identity (hash query) true (position, false)
        have afterOwner : table ≠ object + 64 → nativeSetTableBuffer table (nativeSetCallPrefixState state query identity (hash query) true (position, false)).array.entries.length ∈ allocations := by
          simpa only [length] using owner
        have afterSeparate : table ≠ object + 64 → NativeWordBuffersDisjoint
            (nativeSetTableBuffer table (nativeSetCallPrefixState state query identity (hash query) true (position, false)).array.entries.length) (nativeSetObjectBuffer object) := by
          simpa only [length] using oldSeparate
        obtain ⟨resizeChoice, result, selected, path, post⟩ := nativeSetResizeDriver_exists allocations allocationsValid _ afterValid dummy dummyPositive dummyBound
          objectValue object table scratch (sourceSetStoredMinimum state) signed malloc provenance _ afterWords afterStorage afterAllocation afterMatches request
          afterOwner afterSeparate scratchOwned scratchSeparate
        have client : NativeSetStoredCallClientPath allocations heap dummy object table state query identity (hash query) malloc true (position, false) (some resizeChoice) result := by
          apply NativeSetStoredCallClientPath.resize position resizeChoice result memory guard minimum selected
          simpa only [length] using path
        rcases post with ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, keys, kernel, normalized, failed, costBounds⟩
        by_cases error : resizeChoice = .memoryError
        · have failure := failed error
          have stored : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity true state none result.state
              ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩ := by
            rw [failure.2.2.2.2.2.1, failure.2.2.2.2.2.2.1, failure.2.2.2.2.2.2.2.1, failure.2.2.2.2.2.2.2.2]
            exact .addMemoryError lookup stay failure.1 failure.2.1
          have allocatedAfter : SourceSetArrayAllocationValid 16 result.state.array := by
            rw [failure.2.2.2.2.2.1]
            exact afterAllocation
          exact ⟨none, some resizeChoice, result, _, (position, false), stored, native, client,
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
        · have positive : 0 < (nativeSetCallPrefixState state query identity (hash query) true (position, false)).metadata.capacity := by
            rw [afterMatches]; change 0 < (nativeSetCallPrefixState state query identity (hash query) true (position, false)).array.entries.length
            rw [afterAllocation.1]; exact Nat.two_pow_pos _
          have returned := nativeSetResizeChoice_returned _ dummy objectValue object table (sourceSetStoredMinimum state) malloc _ afterWords positive resizeChoice selected error
          have stateAfter : result.state = sourceSetStoredResized state result.state.array.entries := normalized error
          have stored : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity true state (some .addUnused) result.state
              ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩ := by
            have source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity true state (some .addUnused)
                (sourceSetStoredResized state result.state.array.entries) ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩ :=
              .addResize lookup stay returned (kernel error)
            rw [← stateAfter] at source
            exact source
          have allocatedAfter := sourceSetMutationCallRun_allocation 16 (by decide) hash nativeSetHashWord64 malloc query identity
            (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 malloc query identity stored countMatch) allocation
          exact ⟨some .addUnused, some resizeChoice, result, _, (position, false), stored, native, client,
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩

theorem nativeSetStoredCallClient_lookup_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object table : Nat) (hash : V → Int) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetStoredState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state outcome result cost)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array) :
    ∀ index, index ∈ cost.lookupPositions → ∃ pointer cached,
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table state.array.entries.length) (2 * index) pointer ∧
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table state.array.entries.length) (2 * index + 1) cached ∧
      nativeSetEntryDecode dummy objectValue pointer cached = some (sourceSetProbeArray state.array.entries index) := by
  cases run
  all_goals
    first
    | assumption
    | apply nativeSetProbeRun_owned_reads allocations heap dummy objectValue table state.array.entries represented.2.2.2.2.1 storage.2.1
        state.array.tableBits allocation.1 query identity (hash query) (nativeSetHashWord64 (hash query))
      assumption

theorem nativeSetStoredCallClient_rehash_cost (hash : V → Int) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetStoredState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state outcome result cost)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) :
    cost.resizeScans ≤ state.array.entries.length ∧
      cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  cases run with
  | addExisting | addStay | addMemoryError | discardMissing | discardFound =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have usedEq : (sourceSetProbeMetadata state.array.entries).used = state.metadata.used := congrArg PythonSetMetadata.used countMatch.symm
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (nativeSetHashWord64 (hash query)) lookup
    have empty := sourceSetProbeRun_unused state.array.entries state.array.tableBits query identity (hash query) (nativeSetHashWord64 (hash query)) lookup rfl
    have counts := sourceSetProbeWrite_add_counts state.array.entries position inside empty query identity (hash query)
    have signed : sourceSetStoredMinimum state < 2 ^ 63 := by
      rw [sourceSetStoredMatches_minimum state countMatch]
      exact sourceSetArrayAllocationValid_add_minimum 16 (by decide) state.array allocation metadata
    have request : (sourceSetProbeMetadata (sourceSetProbeWrite state.array.entries position (.active query identity (hash query)))).used ≤ sourceSetStoredMinimum state := by
      rw [counts]
      change (sourceSetProbeMetadata state.array.entries).used + 1 ≤ sourceSetStoredMinimum state
      rw [usedEq]
      exact (pythonSetAddMinimum_bounds _).1
    have bounds := sourceSetResizeRun_cost _ signed state.array.embedded nativeSetHashWord64 nativeSetHashWord64_bound resize request
    simpa only [sourceSetProbeWrite_length, counts, usedEq] using bounds

theorem nativeSetStoredCallClient_normal_valid (hash : V → Int) (malloc : Nat → Option Nat) (query : V) (identity dummy : Nat) (objectValue : Nat → V)
    (entryValid : NativeSetEntryValid dummy objectValue (.active query identity (hash query)))
    {adding : Bool} {state result : SourceSetStoredState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state (some branch) result cost)
    (countMatch : SourceSetStoredMatches state) (valid : SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue state.array) :
    SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue result.array :=
  sourceSetMutationCallRun_valid 16 (by decide) hash nativeSetHashWord64 malloc query identity objectValue entryValid.2.2.2.1
    (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 malloc query identity run countMatch) valid

theorem nativeSetStoredCallClient_error_fields (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (hash : V → Int) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetStoredState V} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state none result cost)
    (represented : NativeSetStoredWords heap dummy objectValue object table result) :
    adding = true ∧ heap (object + 16) = some (state.metadata.filled + 1) ∧ heap (object + 24) = some (state.metadata.used + 1) ∧
      heap (object + 32) = some (state.metadata.capacity - 1) ∧ heap (object + 40) = some table ∧
      cost.resizeScans = 0 ∧ cost.resizeSlots = 0 ∧ cost.resizeRounds = 0 := by
  cases run with
  | addMemoryError => exact ⟨rfl, represented.1, represented.2.1, represented.2.2.1, represented.2.2.2.1, rfl, rfl, rfl⟩

end LNF.Reducible
