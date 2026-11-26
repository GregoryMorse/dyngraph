module

public import LNF.Reducible.SourceNativeIntegerStoredAdd

public section

/-! Actual current table decoding supplies value agreement for the supported
stored-call invariant. Normal calls preserve allocation/metadata/placement/
uniqueness and exact add membership; allocation failure exposes its partial
inserted membership without declaring a ready successful lookup state. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeSetStoredWords_active_value (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → Int) (object table : Nat) (state : SourceSetStoredState Int)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length)
    (slot : Nat) (value : Int) (pointer : Nat) (hash : Int)
    (active : sourceSetProbeArray state.array.entries slot = .active value pointer hash) : objectValue pointer = value := by
  have inside := sourceSetProbeArray_active_inside state.array.entries slot value pointer hash active
  obtain ⟨rawPointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations heap dummy objectValue table state.array.entries
    represented.2.2.2.2.1 storage.2.1 slot inside
  rw [active] at decoded
  exact nativeIntegerEntryDecode_active_value dummy rawPointer cached objectValue value pointer hash decoded

theorem sourceSetArrayValid_current_words (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (oldValue currentValue : Nat → Int) (hash : Int → Int) (hashWord : Int → Nat) (object table : Nat) (state : SourceSetStoredState Int)
    (valid : SourceSetArrayValid 16 hash hashWord oldValue state.array)
    (represented : NativeSetStoredWords heap dummy currentValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    SourceSetArrayValid 16 hash hashWord currentValue state.array := by
  exact ⟨valid.1, valid.2.1, ⟨by
    intro slot key pointer cached active
    exact ⟨(valid.2.2.1 slot key pointer cached active).1,
      nativeSetStoredWords_active_value allocations heap dummy currentValue object table state represented storage slot key pointer cached active⟩,
    valid.2.2.2⟩⟩

theorem nativePinnedIntegerStoredAddCurrentPost_normal_valid (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (branch : PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (some branch) result)
    (hash : Int → Int) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some branch) result.state cost)
    (countMatch : SourceSetStoredMatches state)
    (valid : SourceSetArrayValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array) :
    SourceSetArrayValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array := by
  have oldValid := sourceSetMutationCallRun_valid 16 (by decide) hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer
    (nativeLongDecodedValue heap) rfl (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 malloc _ _ source countMatch) valid
  exact sourceSetArrayValid_current_words result.allocations result.heap p.dummy (nativeLongDecodedValue heap) (nativeLongDecodedValue after) hash nativeSetHashWord64
    p.object result.destination result.state oldValid post.represented post.storage

theorem nativePinnedIntegerStoredAdd_source_membership (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (hash : Int → Int) (malloc : Nat → Option Nat) (state result : SourceSetStoredState Int) (outcome : Option PythonSetMutationBranch) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result cost)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (invariant : SourceSetProbeInvariant state.array.entries state.array.tableBits hash nativeSetHashWord64 (nativeLongDecodedValue heap)) (key : Int) :
    key ∈ sourceSetProbeKeys result.array.entries ↔ key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceSetProbeKeys state.array.entries := by
  cases outcome with
  | none => exact sourceSetStoredCallRun_error_membership 16 hash nativeSetHashWord64 malloc _ _ (nativeLongDecodedValue heap) rfl source allocation invariant key
  | some branch =>
    simpa only [ite_true] using sourceSetStoredCallRun_membership 16 hash nativeSetHashWord64 malloc _ _ (nativeLongDecodedValue heap) rfl source countMatch allocation invariant key

theorem nativePinnedIntegerStoredAdd_valid_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat) (hash : Int → Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length) (countMatch : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (signed : p.tableBits ≤ 63) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (queryHash : p.hash = hash (nativeLongDecodedValue heap p.queryPointer))
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ outcome result after events cost answer probeEvents,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap events result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result ∧
      (∀ key, key ∈ sourceSetProbeKeys result.state.array.entries ↔ key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceSetProbeKeys state.array.entries) ∧
      (∀ branch, outcome = some branch → SourceSetArrayValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array) ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧ cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans ≤ state.array.entries.length ∧ cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  obtain ⟨outcome, result, after, events, cost, answer, probeEvents, probe, source, packet, post, roundBound, positionBound, compareBound, scans, slots, rounds⟩ :=
    nativePinnedIntegerStoredAdd_exists allocations valid heap heapValid p state scratch fields queryGeometry geometry represented storage countMatch arrayValid.1 arrayValid.2.1
      signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded hash queryHash malloc provenance ready
  have costBounds := nativeSetStoredCallClient_rehash_cost hash malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer source countMatch arrayValid.1 arrayValid.2.1
  exact ⟨outcome, result, after, events, cost, answer, probeEvents, probe, source, packet, post,
    nativePinnedIntegerStoredAdd_source_membership heap p hash malloc state result.state outcome cost source countMatch arrayValid.1 arrayValid.2.2,
    by
      intro branch normal
      subst outcome
      exact nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after p scratch count branch result post hash malloc state cost source countMatch arrayValid,
    roundBound, positionBound, compareBound, costBounds⟩

end LNF.Reducible
