module

public import LNF.Reducible.SourceNativePinnedIntegerAddResize

public section

/-! SAME actual acquired-query/pinned integer probe and resize result project
to the preserved stored-call source and its exact positions/costs. Hash-provider
value agreement is an ordinary input at set_add_entry's hash argument boundary;
the provider's own execution and graph/type binding are separate jobs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativePinnedIntegerResizeOutcome : NativeSetResizeChoice → Option PythonSetMutationBranch
  | .memoryError => none
  | _ => some .addUnused

theorem nativePinnedIntegerResizeOutcome_error (choice : NativeSetResizeChoice) :
    nativePinnedIntegerResizeOutcome choice = none ↔ choice = .memoryError := by
  cases choice <;> simp [nativePinnedIntegerResizeOutcome]

theorem nativeIntegerProbeTableFields_tableBits (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (allocation : SourceSetArrayAllocationValid 16 state.array) : p.tableBits = state.array.tableBits := by
  have powers : 2 ^ p.tableBits = 2 ^ state.array.tableBits := fields.capacity.symm.trans allocation.1
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp powers

theorem nativeIntegerAddQueryProbeRun_stored_lookup (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count : Nat) (hash : Int → Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (queryHash : p.hash = hash (nativeLongDecodedValue heap p.queryPointer))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (probe : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer
      (hash (nativeLongDecodedValue heap p.queryPointer))
      (pythonSetProbeInitial state.array.tableBits (nativeSetHashWord64 (hash (nativeLongDecodedValue heap p.queryPointer)))) answer positions rounds comparisons := by
  rw [← nativeIntegerProbeTableFields_tableBits allocations heap p state fields allocation, ← queryHash,
    nativeSetHashWord64_valid p.hash fields.common.hashValid]
  exact nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields probe

theorem nativePinnedIntegerAddResizeCurrentPost_stored (allocations : List NativeWordBuffer) (heap prefixHeap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index scratch : Nat) (hash : Int → Int) (malloc : Nat → Option Nat)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult Int) (resizeEvents : List NativeByteLibraryLifetimeEvent)
    (post : NativePinnedIntegerAddResizeCurrentPost allocations heap prefixHeap after p state count index scratch malloc choice result resizeEvents)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (queryHash : p.hash = hash (nativeLongDecodedValue heap p.queryPointer)) (grow : ¬ SourceSetStoredGuard state)
    {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (probe : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count (index, false) positions rounds comparisons events)
    (prefixPost : NativeIntegerAddVirginCurrentPost allocations heap prefixHeap p state count index) :
    SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state
      (nativePinnedIntegerResizeOutcome choice) result.state ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩ := by
  have lookup := nativeIntegerAddQueryProbeRun_stored_lookup allocations heap p state count hash fields allocation queryHash probe
  by_cases error : choice = .memoryError
  · have failure := post.wordPost.2.2.2.2.2.2.2.2.1 error
    rw [(nativePinnedIntegerResizeOutcome_error choice).mpr error,
      failure.2.2.2.2.2.1, failure.2.2.2.2.2.2.1, failure.2.2.2.2.2.2.2.1, failure.2.2.2.2.2.2.2.2]
    rw [queryHash]
    exact .addMemoryError lookup grow failure.1 failure.2.1
  · have outcome : nativePinnedIntegerResizeOutcome choice = some .addUnused := by
      cases choice <;> simp_all [nativePinnedIntegerResizeOutcome]
    have writtenPositive : 0 < (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index).metadata.capacity := by
      rw [prefixPost.counts]
      change 0 < (sourceSetProbeWrite state.array.entries index (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)).length
      rw [sourceSetProbeWrite_length, allocation.1]
      exact Nat.two_pow_pos _
    have returned := nativeSetResizeChoice_returned (nativeAlignedByteWordHeap prefixHeap) p.dummy (nativeLongDecodedValue prefixHeap) p.object p.table
      (sourceSetStoredMinimum state) malloc _ prefixPost.represented writtenPositive choice post.selected error
    have kernel := post.wordPost.2.2.2.2.2.2.1 error
    have normalized := post.wordPost.2.2.2.2.2.2.2.1 error
    have stateAfter : result.state = sourceSetStoredResized state result.state.array.entries := normalized
    rw [queryHash] at kernel
    have source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state
        (some .addUnused) (sourceSetStoredResized state result.state.array.entries) ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩ :=
      .addResize lookup grow returned kernel
    rw [outcome]
    rw [← stateAfter] at source
    exact source

end LNF.Reducible
