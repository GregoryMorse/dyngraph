module

public import LNF.Reducible.SourceNativeIntegerGraphPopulationContext

public section

/-! One actual selected graph receiver/query call uses current dictionary
resolution, source record, heap, integer bank, total population and allocator
owners. The same literal body derives its current and normal handoffs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerGraphPopulationCallRun (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    (choice : NativeIntegerGraphAddChoice) (before : NativeIntegerGraphPopulationContext)
    (outcome : Option PythonSetMutationBranch) (after : NativeIntegerGraphPopulationContext)
    (events : List NativeAtomicByteEvent) (cost : SourceSetCallCost) : Prop where
  body : ∃ object table state record result heap hashEvents addEvents answer probeEvents,
    let selected := nativeIntegerRegistryReceiverContext before.allocations before.heap before.parameters object table state choice.query
    before.graph.refs choice.role choice.node = some object ∧ before.graph.store object = some record ∧
    before.records object = some (table, state) ∧ record.outcome = .finished state ∧
    NativeIntegerPopulationCallRun scratch longHashSymbol pool (nativeIntegerRegistryExternalSlots before.records objects roots object)
      selected (allocator before.allocations) outcome result heap hashEvents addEvents cost answer probeEvents ∧
    after = nativeIntegerGraphPopulationNext before selected record (nativeIntegerGraphPopulationRequest before choice allocator) outcome result heap cost ∧
    events = hashEvents.map nativeAtomicScalarEvent ++ addEvents
  packet : NativeAtomicByteRun before.allocations before.heap events after.allocations after.heap
  current : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots after
  normal : ∀ branch, outcome = some branch → NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots after
  source : SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap)
    (.call choice.role choice.node (nativeIntegerGraphPopulationRequest before choice allocator)) before.graph after.graph (sourceSetMethodFailed true outcome)
  values : ∀ pointer, pool pointer → nativeLongDecodedValue after.heap pointer = nativeLongDecodedValue before.heap pointer
  refs : after.graph.refs = before.graph.refs
  membership : ∀ key, key ∈ sourceGraphSetKeys after.graph choice.role choice.node ↔
    key = nativeLongDecodedValue before.heap choice.query ∨ key ∈ sourceGraphSetKeys before.graph choice.role choice.node
  other : ∀ role node, (role, node) ≠ (choice.role, choice.node) →
    sourceGraphSetKeys after.graph role node = sourceGraphSetKeys before.graph role node

theorem nativeIntegerGraphPopulationCallRun_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    (before : NativeIntegerGraphPopulationContext) (ready : NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots before)
    (choice : NativeIntegerGraphAddChoice) (registered : pool choice.query) (object : Nat)
    (reference : before.graph.refs choice.role choice.node = some object)
    (provenance : NativeSetMallocProvenance before.allocations (allocator before.allocations)) :
    ∃ outcome after events cost,
      NativeIntegerGraphPopulationCallRun scratch longHashSymbol pool objects roots allocator choice before outcome after events cost := by
  have initial := ready.current
  obtain ⟨record, found⟩ := initial.graphValid.2.1 choice.role choice.node object reference
  obtain ⟨state, completed⟩ := ready.source object record found
  obtain ⟨table, bound⟩ := initial.binding object record found
  have present : before.records object = some (table, state) := by
    simpa only [nativeIntegerGraphPopulationRegistry, completed, sourceSetStoredReturned] using bound
  let selected := nativeIntegerRegistryReceiverContext before.allocations before.heap before.parameters object table state choice.query
  have banks : NativeIntegerReceiverBanks before.allocations before.heap selected.parameters scratch longHashSymbol pool before.records := by
    intro peer peerTable peerState member
    exact nativeIntegerRegistryBank_query before.allocations before.heap (nativeIntegerReceiverParameters before.parameters peer peerTable peerState.array.tableBits)
      peerState.array.entries scratch longHashSymbol pool (initial.banks peer peerTable peerState member) choice.query
  obtain ⟨outcome, result, heap, hashEvents, addEvents, cost, answer, probeEvents, call, currentBanks, currentPayloads, currentTypes, currentShared,
      peers, separated, normal, step, binding, graphValid, membership, other, population⟩ :=
    nativePinnedIntegerTotalPopulationGraphAdd_exists scratch longHashSymbol pool selected before.records objects initial.enumeration roots initial.allocationsValid initial.heapValid
      present banks ready.registry ready.arrays initial.rootFields ⟨initial.rootGeometry.receivers, initial.rootGeometry.scratch, initial.rootGeometry.counters⟩
      initial.matching initial.payloads initial.types initial.shared rfl initial.dummyPositive initial.dummyBound initial.notDummy registered
      (allocator before.allocations) provenance before.graph initial.binding initial.graphValid choice.role choice.node record reference found completed
  let after := nativeIntegerGraphPopulationNext before selected record (nativeIntegerGraphPopulationRequest before choice allocator) outcome result heap cost
  have current : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots after :=
    ⟨call.post.allocationsValid, call.post.byteValid, population.enumeration, currentBanks, currentPayloads, currentTypes, currentShared, population.tables, separated,
      population.rootsFields, population.rootsGeometry, population.matching, call.current.dummyPositive, call.current.dummyBound, call.current.notDummy, binding, graphValid⟩
  have nextReady (branch : PythonSetMutationBranch) (returned : outcome = some branch) :
      NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots after := by
    have registry := (normal branch returned).1
    change NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue heap) scratch
      ⟨result.allocations, result.heap, nativeIntegerReceiverRecordsWrite before.records object result⟩ at registry
    rw [← call.post.matching] at registry
    have sourceReady := sourceGraphSetStep_ready 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap)
      step (by rw [returned]; cases branch <;> rfl) ready.source
    exact ⟨current, registry, (normal branch returned).2, sourceReady⟩
  refine ⟨outcome, after, hashEvents.map nativeAtomicScalarEvent ++ addEvents, cost, ?_⟩
  exact ⟨⟨object, table, state, record, result, heap, hashEvents, addEvents, answer, probeEvents,
      reference, found, present, completed, call, rfl, rfl⟩,
    call.packet, current, nextReady, step, call.values, rfl, membership, other⟩

end LNF.Reducible
