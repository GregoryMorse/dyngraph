module

public import LNF.Reducible.SourceNativeIntegerTransientRegistryCall

public section

/-! The actual shared graph add with live iterator temporaries retains the
SAME byte packet, source graph step, all receiver banks and initialized total
population. Normal continuation and partial allocation failure are derived. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerTransientGraphAdd_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (temporary : List Nat) (live : temporary.length ≤ 2)
    (allocationsValid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (banks : NativeIntegerReceiverBanks before.allocations before.heap before.parameters scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots temporary)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (types : NativeIntegerReceiverTypeGeometry before.parameters records)
    (shared : NativeIntegerReceiverSharedGeometry before.allocations before.parameters scratch pool records)
    (bits : before.parameters.tableBits = before.state.array.tableBits)
    (dummyPositive : 0 < before.parameters.dummy) (dummyBound : before.parameters.dummy < 2 ^ 64)
    (notDummy : ∀ pointer, pool pointer → pointer ≠ before.parameters.dummy)
    (selected : pool before.parameters.queryPointer) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc)
    (graph : SourceGraphSetState Int) (binding : NativeGraphSetBinding (nativeIntegerByteRegistry before records) graph)
    (valid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) graph)
    (role : Bool) (node : Int) (record : SourceSetObjectRecord Int)
    (reference : graph.refs role node = some before.parameters.object) (found : graph.store before.parameters.object = some record)
    (recordReady : record.outcome = .finished before.state) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      let next := nativeIntegerPopulationNext before outcome result after
      let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
      let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
      let request : SourceSetRequest Int := ⟨true, nativeLongDecodedValue before.heap before.parameters.queryPointer, before.parameters.queryPointer, malloc⟩
      let updated := sourceGraphSetWrite graph before.parameters.object (sourceSetObjectCallRecord record request before.state result.state outcome cost)
      NativeIntegerTransientAddRun scratch longHashSymbol pool before malloc outcome result after hashEvents addEvents cost answer probeEvents ∧
      NativeIntegerReceiverBanks result.allocations after next.parameters scratch longHashSymbol pool written ∧
      NativeIntegerReceiverPayloadGeometry next.parameters pool written ∧ NativeIntegerReceiverTypeGeometry next.parameters written ∧
      NativeIntegerReceiverSharedGeometry result.allocations next.parameters scratch pool written ∧
      (∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
        NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩ ∧
          SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      NativeSetRegistrySeparated scratch registry ∧
      (∀ branch, outcome = some branch → NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
        ∀ object table state, written object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) (.call role node request) graph updated (sourceSetMethodFailed true outcome) ∧
      NativeGraphSetBinding registry updated ∧
      SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) updated ∧
      (∀ key, key ∈ sourceGraphSetKeys updated role node ↔ key = nativeLongDecodedValue before.heap before.parameters.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node) ∧
      (∀ otherRole otherNode, (otherRole, otherNode) ≠ (role, node) → sourceGraphSetKeys updated otherRole otherNode = sourceGraphSetKeys graph otherRole otherNode) ∧
      NativeIntegerTransientRegistryPost scratch pool objects roots temporary before records outcome result after := by
  obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, banks, currentPayloads, currentTypes, currentShared,
      peers, separated, normal, population⟩ :=
    nativeIntegerTransientRegistryAdd_exists scratch longHashSymbol pool before records objects enumeration roots temporary live allocationsValid heapValid
      present banks registryReady arrays rootFields rootGeometry matching payloads types shared bits dummyPositive dummyBound notDummy selected malloc provenance
  let request : SourceSetRequest Int := ⟨true, nativeLongDecodedValue before.heap before.parameters.queryPointer, before.parameters.queryPointer, malloc⟩
  let updated := sourceGraphSetWrite graph before.parameters.object (sourceSetObjectCallRecord record request before.state result.state outcome cost)
  have step : SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) (.call role node request) graph updated (sourceSetMethodFailed true outcome) :=
    SourceGraphSetStep.call (elementBytes := 16) (hash := pythonLongHash) (hashWord := nativeSetHashWord64) (objectValue := nativeLongDecodedValue before.heap)
      graph role node before.parameters.object record request before.state result.state outcome cost reference found recordReady rfl call.source
  have oldValid := sourceGraphSetStep_valid 16 (by decide) pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) step valid
  have selectedRecord := nativePinnedIntegerStoredAddCurrentPost_record_valid before.heap after (nativeIntegerHashedParameters before.heap before.parameters)
    scratch (before.parameters.counts before.parameters.queryPointer) outcome result call.post pythonLongHash malloc before.state cost call.source record
    (valid.1 before.parameters.object record found) recordReady
  have currentValid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) updated := by
    refine ⟨?_, oldValid.2⟩
    intro object observed member
    change sourceSetObjectWrite graph.store before.parameters.object _ object = some observed at member
    by_cases same : object = before.parameters.object
    · subst object
      rw [sourceSetObjectWrite_self] at member
      cases member
      exact selectedRecord
    · rw [sourceSetObjectWrite_other _ _ _ _ same] at member
      have old := valid.1 object observed member
      refine ⟨old.1, ?_⟩
      intro state completed
      obtain ⟨table, nativeRecord⟩ := binding object observed member
      change records object = some (table, sourceSetStoredReturned observed.outcome) at nativeRecord
      rw [completed] at nativeRecord
      exact ⟨(old.2 state completed).1, (peers object table state same nativeRecord).2⟩
  have membership := call.membership
  have target (key : Int) : key ∈ sourceGraphSetKeys updated role node ↔
      key = nativeLongDecodedValue before.heap before.parameters.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node := by
    rw [sourceGraphSetKeys_write graph role node before.parameters.object _ reference,
      nativePinnedIntegerStoredAdd_record_returned record before.heap before.parameters malloc before.state result.state outcome cost,
      sourceGraphSetKeys_receiver graph role node before.parameters.object record reference found, recordReady]
    exact membership key
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, banks, currentPayloads, currentTypes, currentShared, peers, separated, normal,
    step, nativeGraphSetBinding_write (nativeIntegerByteRegistry before records) graph binding before.parameters.object record request before.state outcome result cost,
    currentValid, target, fun otherRole otherNode different => sourceGraphSetStep_call_frame 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap)
      step valid.2.2 otherRole otherNode different, population⟩

end LNF.Reducible
