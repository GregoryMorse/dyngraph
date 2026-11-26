module

public import LNF.Reducible.SourceNativeIntegerTransientGraphHandoff

public section

/-! The literal pred-add row inserts its SOURCE identity while releasing the
independently yielded SUCCESSOR identity. Both are registered ordinary inputs;
query and held pointers need not agree. The SAME packet constructs final global
fields and normal/error handoff with that distinct live temporary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerTransientIndependentQueryHandoff_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (temporary : List Nat) (live : temporary.length ≤ 1) (held : Nat) (registered : pool held)
    (address : Nat) (owner : (address, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects)
    (allocationsValid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (banks : NativeIntegerReceiverBanks before.allocations before.heap before.parameters scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots (held :: temporary))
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
      NativeIntegerTransientRegistryPost scratch pool objects roots (held :: temporary) before records outcome result after ∧
      NativeIntegerTransientGraphHandoff scratch longHashSymbol pool objects roots temporary held before records updated outcome result after hashEvents addEvents := by
  have liveNow : (held :: temporary).length ≤ 2 := by simp only [List.length_cons]; omega
  obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, currentBanks, currentPayloads, currentTypes, currentShared,
      peers, separated, normal, step, currentBinding, currentValid, target, logicalPeers, population⟩ :=
    nativeIntegerTransientGraphAdd_exists scratch longHashSymbol pool before records objects enumeration roots (held :: temporary) liveNow allocationsValid heapValid
      present banks registryReady arrays rootFields rootGeometry matching payloads types shared bits dummyPositive dummyBound notDummy selected malloc provenance
      graph binding valid role node record reference found recordReady
  have receiver := registryReady.fields before.parameters.object before.parameters.table before.state present
  have release := nativeIntegerTransientAdd_release_bank scratch longHashSymbol pool before records objects enumeration roots temporary live held registered address owner
    present receiver.allocation malloc outcome result after hashEvents addEvents cost answer probeEvents call population currentPayloads
  rcases release with ⟨counter, wordCounter, packet, byteValid, bank, slots, currentMatching, room, values, nonzero⟩
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  let current := nativeIntegerTransientReleaseContext before outcome result after held
  let request : SourceSetRequest Int := ⟨true, nativeLongDecodedValue before.heap before.parameters.queryPointer, before.parameters.queryPointer, malloc⟩
  let updated := sourceGraphSetWrite graph before.parameters.object (sourceSetObjectCallRecord record request before.state result.state outcome cost)
  have afterValues (pointer : Nat) (present : pool pointer) : nativeLongDecodedValue current.heap pointer = nativeLongDecodedValue after pointer :=
    (values pointer present).trans (call.values pointer present).symm
  have active : ∀ object table state, written object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer := by
    intro object table state member slot inside value pointer cached atSlot
    exact (currentBanks object table state member).active slot inside value pointer cached atSlot
  have ranges (object table : Nat) (state : SourceSetStoredState Int) (member : written object = some (table, state)) :
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetObjectBuffer object) ∧
        NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetTableBuffer table state.array.entries.length) := by
    have geometry := currentPayloads object table state member held registered
    exact ⟨nativeWordSubview_disjoint _ _ _ _ (nativeLongPayload_reference_subview held (next.parameters.sizes held))
      (nativeWordSubview_refl _) geometry.1.symm,
      nativeWordSubview_disjoint _ _ _ _ (nativeLongPayload_reference_subview held (next.parameters.sizes held))
      (nativeWordSubview_refl _) geometry.2.symm⟩
  have initialFields (object table : Nat) (state : SourceSetStoredState Int) (member : written object = some (table, state)) :
      NativeSetStoredWords (nativeAlignedByteWordHeap after) before.parameters.dummy (nativeLongDecodedValue after) object table state ∧
        NativeSetStorage result.allocations object table state.array.entries.length := by
    by_cases same : object = before.parameters.object
    · subst object
      simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
      have pair := Option.some.inj member; cases pair
      have represented := call.post.represented
      rw [← call.post.matching] at represented
      exact ⟨represented, call.post.storage⟩
    · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
      have fields := (peers object table state same member).1
      have represented := fields.represented
      rw [← call.post.matching] at represented
      exact ⟨represented, fields.storage⟩
  have fields (object table : Nat) (state : SourceSetStoredState Int) (member : written object = some (table, state)) :
      NativeSetStoredWords (nativeAlignedByteWordHeap current.heap) before.parameters.dummy (nativeLongDecodedValue current.heap) object table state ∧
        NativeSetStorage result.allocations object table state.array.entries.length :=
    nativeIntegerCounter_store_receiver_fields result.allocations after held (next.parameters.counts held - 1) before.parameters.dummy object table state pool
      (initialFields object table state member).1 (initialFields object table state member).2
      (ranges object table state member).1 (ranges object table state member).2 (active object table state member) afterValues
  have releasedBanks := nativeIntegerReceiverBanks_of_current result.allocations current.heap current.parameters result.state.array.entries scratch longHashSymbol pool
    written bank currentPayloads currentTypes currentShared active
  have releasedRoots : NativeReferenceSlots result.allocations current.heap roots := by
    refine ⟨population.rootsFields.1, ?_⟩
    intro slot member
    exact slots.2 slot (List.mem_append_left _ member)
  have releasedValid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue current.heap) updated := by
    refine ⟨?_, currentValid.2⟩
    intro object observed member
    have old := currentValid.1 object observed member
    refine ⟨old.1, ?_⟩
    intro state completed
    obtain ⟨table, nativeRecord⟩ := currentBinding object observed member
    change written object = some (table, sourceSetStoredReturned observed.outcome) at nativeRecord
    rw [completed] at nativeRecord
    have currentFields := fields object table state nativeRecord
    exact ⟨(old.2 state completed).1,
      sourceSetArrayValid_current_words result.allocations (nativeAlignedByteWordHeap current.heap) before.parameters.dummy
        (nativeLongDecodedValue after) (nativeLongDecodedValue current.heap) pythonLongHash nativeSetHashWord64 object table state
        (old.2 state completed).2 currentFields.1 currentFields.2⟩
  have releasedNormal (branch : PythonSetMutationBranch) (returned : outcome = some branch) :
      NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue current.heap) scratch (nativeIntegerByteRegistry current written) ∧
        ∀ object table state, written object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue current.heap) state.array := by
    have original := normal branch returned
    refine ⟨⟨?_, separated⟩, ?_⟩
    · intro object table state member
      have beforeReady : NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch
          ⟨result.allocations, nativeAlignedByteWordHeap after, table, state⟩ := by
        rw [call.post.matching]
        exact original.1.fields object table state member
      exact nativeIntegerCounter_store_receiver_ready result.allocations after held (next.parameters.counts held - 1)
        before.parameters.dummy object table scratch state pool beforeReady byteValid
        (ranges object table state member).1 (ranges object table state member).2 (active object table state member) afterValues
    · intro object table state member
      have currentFields := fields object table state member
      exact sourceSetArrayValid_current_words result.allocations (nativeAlignedByteWordHeap current.heap) before.parameters.dummy
        (nativeLongDecodedValue after) (nativeLongDecodedValue current.heap) pythonLongHash nativeSetHashWord64 object table state
        (original.2 object table state member) currentFields.1 currentFields.2
  have handoff : NativeIntegerTransientGraphHandoff scratch longHashSymbol pool objects roots temporary held before records updated outcome result after hashEvents addEvents :=
    ⟨counter, wordCounter, packet, byteValid, bank, releasedBanks, slots, releasedRoots, currentMatching, room, fields,
      (fun object observed member => currentBinding object observed member), releasedValid, releasedNormal, values, nonzero⟩
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, currentBanks, currentPayloads, currentTypes, currentShared,
    peers, separated, normal, step, currentBinding, currentValid, target, logicalPeers, population, handoff⟩

end LNF.Reducible
