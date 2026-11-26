module

public import LNF.Reducible.SourceNativeSetResizeFrame

public section

/-! All six stored native client branches derive arbitrary protected
word/lease frames from SAME actual prefix writes and selected resize effects.
This client table/header/scratch scope excludes key refcount/callback/GC,
allocator metadata and installed byte/machine implementations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeSetCallPrefix_frame (heap : NativeWordHeap) (dummy object table : Nat) (state : SourceSetStoredState V)
    (query : V) (identity : Nat) (hash : Int) (adding : Bool) (answer : Nat × Bool) (inside : answer.1 < state.array.entries.length)
    (kept : NativeWordBuffer) (objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) kept)
    (address : Nat) (member : NativeWordMember kept address) :
    nativeSetCallPrefixHeap heap dummy object table query identity hash adding answer address = heap address := by
  have headerSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl _) objectSeparate
  rcases answer with ⟨index, found⟩
  cases adding <;> cases found
  · rfl
  · exact nativeSetDiscardPrefix_frame heap dummy object table state.array.entries.length index inside kept headerSeparate tableSeparate address member
  · exact nativeSetAddPrefix_frame heap dummy object table state.array.entries.length index query identity hash inside kept headerSeparate tableSeparate address member
  · rfl

theorem nativeSetStoredCallClient_frame_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      (∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address) ∧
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
  have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (nativeSetHashWord64 (hash query)) lookup
  have prefixFrames : ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
      NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
      NativeWordOwns allocations kept ∧ ∀ address, NativeWordMember kept address →
        nativeSetCallPrefixHeap heap dummy object table query identity (hash query) adding answer address = heap address := by
    intro kept owned positive objectFrame tableFrame scratchFrame
    exact ⟨owned, nativeSetCallPrefix_frame heap dummy object table state query identity (hash query) adding answer inside kept objectFrame tableFrame⟩
  rcases answer with ⟨position, found⟩
  cases adding with
  | false =>
    cases found with
    | false =>
      exact ⟨some .discardMissing, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
        .discardMissing lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, prefixReady, prefixFrames, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | true =>
      exact ⟨some .discardFound, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .discardFound lookup, native, .prefixOnly false _ (Or.inl rfl) memory, prefixPost, prefixReady, prefixFrames, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
  | true =>
    cases found with
    | true =>
      exact ⟨some .addExisting, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, true),
        .addExisting lookup, native, .prefixOnly true _ (Or.inr (Or.inl rfl)) memory, prefixPost, prefixReady, prefixFrames, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
    | false =>
      by_cases stay : SourceSetStoredGuard state
      · have guard := (nativeSetReadAddGuard_projection _ dummy objectValue object table state query identity position (hash query) afterWords).mpr stay
        exact ⟨some .addUnused, none, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (position, false),
          .addStay lookup stay, native, .prefixOnly true _ (Or.inr (Or.inr guard)) memory, prefixPost, prefixReady, prefixFrames,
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
        obtain ⟨resizeChoice, result, selected, path, post, resizeReady, resizeFrames⟩ := nativeSetResizeDriver_ready_frame_exists allocations allocationsValid _ afterValid dummy dummyPositive dummyBound
          objectValue object table scratch (sourceSetStoredMinimum state) signed malloc provenance _ afterWords afterStorage afterAllocation afterMatches request
          afterReady
        have client : NativeSetStoredCallClientPath allocations heap dummy object table state query identity (hash query) malloc true (position, false) (some resizeChoice) result := by
          apply NativeSetStoredCallClientPath.resize position resizeChoice result memory guard minimum selected
          simpa only [length] using path
        have frames : ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
            NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
            NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address := by
          intro kept owned positive objectFrame tableFrame scratchFrame
          have after := resizeFrames kept owned positive objectFrame (by simpa only [length] using tableFrame) scratchFrame
          have before := prefixFrames kept owned positive objectFrame tableFrame scratchFrame
          exact ⟨after.1, fun address member => (after.2 address member).trans (before.2 address member)⟩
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
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, resizeReady, frames, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩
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
            ⟨validAfter, heapAfter, wordsAfter, storageAfter, matchesAfter, allocatedAfter⟩, resizeReady, frames, bounds.1, bounds.2.1, bounds.2.2, rfl, rfl, rfl⟩

theorem nativeSetResizeClientPath_keeps_owner (object original oldSlots minimum : Nat) (malloc : Nat → Option Nat)
    {choice : NativeSetResizeChoice} {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (path : NativeSetResizeClientPath object original oldSlots minimum malloc choice allocations heap resultAllocations resultHeap)
    (owner : NativeWordBuffer) (live : owner ∈ allocations) (positive : 0 < owner.words)
    (separate : NativeWordBuffersDisjoint owner (nativeSetTableBuffer original oldSlots)) : owner ∈ resultAllocations := by
  cases path with
  | noop | memoryError => exact live
  | smallCopy memory exitStep | shrink memory exitStep => exact nativeSetResizeExitStep_keeps_owner object original oldSlots exitStep owner live positive separate
  | allocated allocated memory exitStep =>
    exact nativeSetResizeExitStep_keeps_owner object original oldSlots exitStep owner (nativeSetTableMallocStep_owner malloc _ allocated owner live) positive separate

omit [DecidableEq V] in
theorem nativeSetStoredCallClientPath_keeps_owner (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (malloc : Nat → Option Nat)
    {adding : Bool} {answer : Nat × Bool} {choice : Option NativeSetResizeChoice} {result : NativeSetResizeDriverResult V}
    (path : NativeSetStoredCallClientPath allocations heap dummy object table state query identity hash malloc adding answer choice result)
    (owner : NativeWordBuffer) (live : owner ∈ allocations) (positive : 0 < owner.words)
    (separate : NativeWordBuffersDisjoint owner (nativeSetTableBuffer table state.array.entries.length)) : owner ∈ result.allocations := by
  cases path with
  | prefixOnly => exact live
  | resize =>
    rename_i resizeTrace
    exact nativeSetResizeClientPath_keeps_owner object table _ (sourceSetStoredMinimum state) malloc resizeTrace owner live positive separate

end LNF.Reducible
