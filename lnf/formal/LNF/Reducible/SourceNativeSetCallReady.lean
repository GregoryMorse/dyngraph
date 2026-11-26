module

public import LNF.Reducible.SourceNativeSetResizeReady

public section

/-! All stored native client calls construct their own continuing physical
readiness: actual whole current table owner, object separation and retained
scratch lease. No final owner/frame/history certificate is a premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetCallPrefix_ready (allocations : List NativeWordBuffer) (object table scratch : Nat)
    (state : SourceSetStoredState V) (ready : NativeSetCallReady allocations object table state.array.entries.length scratch)
    (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool) :
    NativeSetCallReady allocations object table (nativeSetCallPrefixState state query identity hash adding answer).array.entries.length scratch := by
  rw [nativeSetCallPrefix_length]
  exact ready

theorem nativeSetStoredCallClient_ready_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object table scratch : Nat) (hash : V → Int) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (countMatch : SourceSetStoredMatches state) (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries))
    (ready : NativeSetCallReady allocations object table state.array.entries.length scratch)
    (query : V) (identity : Nat) (entryValid : NativeSetEntryValid dummy objectValue (.active query identity (hash query))) (adding : Bool) :
    ∃ outcome choice result cost answer,
      SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity adding state outcome result.state cost ∧
      PythonSetProbeRun (nativeSetProbeArray heap dummy objectValue table) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (nativeSetHashWord64 (hash query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
      NativeSetStoredCallClientPath allocations heap dummy object table state query identity (hash query) malloc adding answer choice result ∧
      NativeSetStoredCallClientPost dummy objectValue object result ∧
      NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans = result.scans ∧ cost.resizeSlots = result.slots ∧ cost.resizeRounds = result.rounds := by
  have scratchOwned := ready.2.1
  have scratchSeparate := ready.2.2.1
  obtain ⟨answer, positions, rounds, comparisons, lookup, native, memory, afterWords, bounds⟩ := sourceNativeSetLookupPrefix_exists 16 (by decide)
    allocations heap dummy dummyPositive dummyBound objectValue object table state represented storage countMatch allocation metadata query identity (hash query)
    (nativeSetHashWord64 (hash query)) (nativeSetHashWord64_bound _) entryValid adding
  have afterMatches := sourceNativeSetLookupPrefix_matches state countMatch allocation.1 query identity (hash query) _ adding lookup
  have prefixPost := nativeSetCallPrefixResult_post allocations allocationsValid heap heapValid dummy objectValue object table state storage allocation
    query identity (hash query) adding answer memory afterWords afterMatches
  have prefixReady := nativeSetCallPrefix_ready allocations object table scratch state ready query identity (hash query) adding answer
  rcases answer with ⟨position, found⟩
  cases adding with
  | false =>
    cases found with
    | false =>
      exact ⟨some .discardMissing, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
        .discardMissing lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, prefixReady, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | true =>
      exact ⟨some .discardFound, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .discardFound lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, prefixReady, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
  | true =>
    cases found with
    | true =>
      exact ⟨some .addExisting, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .addExisting lookup, native, .prefixOnly true _ (Or.inr (Or.inl rfl)) memory, prefixPost, prefixReady, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | false =>
      by_cases stay : SourceSetStoredGuard state
      · have guard := (nativeSetReadAddGuard_projection _ dummy objectValue object table state query identity position (hash query) afterWords).mpr stay
        exact ⟨some .addUnused, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
          .addStay lookup stay, native, .prefixOnly true _ (Or.inr (Or.inr guard)) memory, prefixPost, prefixReady,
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
        have afterReady := nativeSetCallPrefix_ready allocations object table scratch state ready query identity (hash query) true (position, false)
        obtain ⟨resizeChoice, result, selected, path, post, resizeReady⟩ := nativeSetResizeDriver_ready_exists allocations allocationsValid _ afterValid dummy dummyPositive dummyBound
          objectValue object table scratch (sourceSetStoredMinimum state) signed malloc provenance _ afterWords afterStorage afterAllocation afterMatches request
          afterReady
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
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, resizeReady, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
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
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, resizeReady, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩

end LNF.Reducible
