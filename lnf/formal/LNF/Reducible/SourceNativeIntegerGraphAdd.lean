module

public import LNF.Reducible.SourceNativeIntegerStoredAddInvariant
import LNF.Reducible.SourceGraphSetUpdates

public section

/-! One ordinary current graph receiver binds the SAME native integer add,
source event/record, costs and atomic payload. The current receiver record
uses the after-heap decoder. Dictionary/method execution, other physical
clients and whole finite/GC packets are separate bindings. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerStoredAdd_record_returned (record : SourceSetObjectRecord Int) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (malloc : Nat → Option Nat) (state result : SourceSetStoredState Int)
    (outcome : Option PythonSetMutationBranch) (cost : SourceSetCallCost) :
    sourceSetStoredReturned (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result outcome cost).outcome = result := by
  cases outcome <;> rfl

theorem nativePinnedIntegerStoredAddCurrentPost_record_valid (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (hash : Int → Int) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (record : SourceSetObjectRecord Int) (recordValid : SourceSetObjectRecordValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap) record)
    (recordReady : record.outcome = .finished state) :
    SourceSetObjectRecordValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue after)
      (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost) := by
  have oldRecord := sourceSetObjectCallRecord_valid 16 (by decide) hash nativeSetHashWord64 (nativeLongDecodedValue heap) record
    ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost recordValid recordReady rfl source
  refine ⟨oldRecord.1, ?_⟩
  intro current finished
  cases outcome with
  | none => cases finished
  | some branch =>
    cases finished
    have before := recordValid.2 state recordReady
    exact ⟨post.counts, nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after p scratch count branch result post hash malloc state cost source before.1 before.2⟩

theorem nativePinnedIntegerGraphAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat) (hash : Int → Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (signed : p.tableBits ≤ 63) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (queryHash : p.hash = hash (nativeLongDecodedValue heap p.queryPointer))
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch)
    (graph : SourceGraphSetState Int) (role : Bool) (node : Int) (record : SourceSetObjectRecord Int)
    (reference : graph.refs role node = some p.object) (found : graph.store p.object = some record)
    (recordReady : record.outcome = .finished state) (recordValid : SourceSetObjectRecordValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap) record)
    (unique : SourceGraphSetRefsUnique graph) :
    ∃ outcome result after events cost answer probeEvents,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap events result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap)
        (.call role node ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩) graph
        (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost))
        (sourceSetMethodFailed true outcome) ∧
      SourceSetObjectRecordValid 16 hash nativeSetHashWord64 (nativeLongDecodedValue after)
        (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost) ∧
      (∀ key, key ∈ sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) role node ↔
        key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node) ∧
      (∀ otherRole otherNode, (otherRole, otherNode) ≠ (role, node) →
        sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) otherRole otherNode =
          sourceGraphSetKeys graph otherRole otherNode) ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧ cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans ≤ state.array.entries.length ∧ cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  have before := recordValid.2 state recordReady
  obtain ⟨outcome, result, after, events, cost, answer, probeEvents, probe, source, packet, post, membership, normalValid, roundBound, positionBound, compareBound, scans, rounds, slots⟩ :=
    nativePinnedIntegerStoredAdd_valid_exists allocations valid heap heapValid p state scratch hash fields queryGeometry geometry represented storage before.1 before.2
      signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded queryHash malloc provenance ready
  have step := SourceGraphSetStep.call
    (elementBytes := 16) (hash := hash) (hashWord := nativeSetHashWord64)
    (objectValue := nativeLongDecodedValue heap)
    graph role node p.object record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost
    reference found recordReady rfl source
  have currentRecord := nativePinnedIntegerStoredAddCurrentPost_record_valid heap after p scratch count outcome result post hash malloc state cost source record recordValid recordReady
  have targetMembership (key : Int) :
      key ∈ sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) role node ↔
        key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node := by
    rw [sourceGraphSetKeys_write _ role node _ _ reference,
      nativePinnedIntegerStoredAdd_record_returned record heap p malloc state result.state outcome cost,
      sourceGraphSetKeys_receiver graph role node p.object record reference found, recordReady]
    exact membership key
  exact ⟨outcome, result, after, events, cost, answer, probeEvents, probe, source, packet, post, step, currentRecord, targetMembership,
    fun otherRole otherNode different => sourceGraphSetStep_call_frame 16 hash nativeSetHashWord64 (nativeLongDecodedValue heap) step unique otherRole otherNode different,
    roundBound, positionBound, compareBound, scans, rounds, slots⟩

end LNF.Reducible
