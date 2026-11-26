module

public import LNF.Reducible.SourceNativeIntegerReceiverBanks

@[expose] public section

/-! Ordinary current fields construct ONE actual integer add, retaining every
peer receiver and deriving complete current banks and uniform geometry for
every updated registry entry. Allocation failure preserves its partial state;
normal return derives whole registry readiness. Global ownership/caller
history production remains separate from this single-call construction. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

def nativeIntegerByteRegistry (before : NativeIntegerPopulationContext)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) : NativeSetRegistry Int :=
  ⟨before.allocations, nativeAlignedByteWordHeap before.heap, records⟩

theorem nativeIntegerPopulationCallRun_registry_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (before : NativeIntegerPopulationContext) (ready : NativeIntegerPopulationReady scratch longHashSymbol pool external before)
    (selected : pool before.parameters.queryPointer) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc)
    (records : Nat → Option (Nat × SourceSetStoredState Int))
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (active : ∀ object table state, records object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (types : NativeIntegerReceiverTypeGeometry before.parameters records)
    (shared : NativeIntegerReceiverSharedGeometry before.allocations before.parameters scratch pool records) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      let next := nativeIntegerPopulationNext before outcome result after
      let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
      let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
      NativeIntegerPopulationCallRun scratch longHashSymbol pool external before malloc outcome result after hashEvents addEvents cost answer probeEvents ∧
      NativeIntegerReceiverBanks result.allocations after next.parameters scratch longHashSymbol pool written ∧
      NativeIntegerReceiverPayloadGeometry next.parameters pool written ∧ NativeIntegerReceiverTypeGeometry next.parameters written ∧
      NativeIntegerReceiverSharedGeometry result.allocations next.parameters scratch pool written ∧
      (∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
        NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch
          ⟨result.allocations, result.heap, table, state⟩ ∧
        SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      NativeSetRegistrySeparated scratch registry ∧
      (∀ branch, outcome = some branch →
        NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
          ∀ object table state, written object = some (table, state) →
            SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) := by
  obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call⟩ :=
    nativeIntegerPopulationCallRun_exists scratch longHashSymbol pool external before ready selected malloc provenance
  let hashed := nativeIntegerHashedParameters before.heap before.parameters
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
  have updated := nativeIntegerReceiverGeometry_updated before.allocations before.heap after hashed before.state scratch longHashSymbol pool records
    present payloads types shared selected outcome result call.current.bank call.frame call.destination
  have currentActive : ∀ object table state, written object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer := by
    intro object table state member slot inside value pointer cached atSlot
    by_cases same : object = before.parameters.object
    · subst object
      simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
      have pair := Option.some.inj member; cases pair
      exact call.current.bank.active slot inside value pointer cached atSlot
    · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
      exact active object table state member slot inside value pointer cached atSlot
  have banks := nativeIntegerReceiverBanks_of_current result.allocations after next.parameters result.state.array.entries scratch longHashSymbol pool written
    call.current.bank updated.1 updated.2.1 updated.2.2 currentActive
  have peers (object table : Nat) (state : SourceSetStoredState Int) (different : object ≠ before.parameters.object)
      (member : records object = some (table, state)) :
      NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩ ∧
        SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array := by
    have old := registryReady.fields object table state member
    have separated := registryReady.separated before.parameters.object before.parameters.table before.state object table state present member (Ne.symm different)
    have ranges := payloads object table state member before.parameters.queryPointer selected
    have originalGeometry := nativeIntegerPeerReceiverGeometry_of_payload before.parameters before.state.array.entries scratch object table state.array.entries.length
      separated ranges.1 ranges.2
    have geometry : NativeIntegerPeerReceiverGeometry hashed before.state.array.entries scratch object table state.array.entries.length :=
      ⟨originalGeometry.separated, originalGeometry.queryObject, originalGeometry.queryTable⟩
    have current := nativeIntegerStoredAdd_peer_ready before.allocations before.heap after hashed before.state.array.entries scratch pool object table state
      old geometry (active object table state member) call.values outcome result (before.parameters.counts before.parameters.queryPointer)
      call.post call.frame call.retained call.destination
    have peerReady := current.1
    rw [call.post.matching] at peerReady
    have currentArray := sourceSetArrayValid_current_words result.allocations result.heap before.parameters.dummy (nativeLongDecodedValue before.heap)
      (nativeLongDecodedValue after) pythonLongHash nativeSetHashWord64 object table state (arrays object table state member) peerReady.represented peerReady.storage
    exact ⟨peerReady, currentArray⟩
  have separated : NativeSetRegistrySeparated scratch registry :=
    nativeSetRegistryWrite_separated before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records) registryReady
      before.parameters.object before.parameters.table before.state present result call.destination call.post.ready
  have normal (branch : PythonSetMutationBranch) (returned : outcome = some branch) :
      NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
        ∀ object table state, written object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array := by
    have normalFields := call.normal branch returned
    have heapValid : NativeWordHeapValid result.heap := by
      rw [← call.post.matching]; exact nativeAlignedByteWordHeap_valid after call.post.byteValid
    have selectedReady : NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) before.parameters.object scratch
        ⟨result.allocations, result.heap, result.destination, result.state⟩ :=
      ⟨call.post.allocationsValid, heapValid, call.post.represented, call.post.storage, call.post.counts, call.post.allocation,
        normalFields.arrayValid.2.1, call.post.ready⟩
    refine ⟨⟨?_, separated⟩, ?_⟩
    · intro object table state member
      by_cases same : object = before.parameters.object
      · subst object
        change written before.parameters.object = some (table, state) at member
        simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
        have pair := Option.some.inj member; cases pair
        exact selectedReady
      · change written object = some (table, state) at member
        simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
        exact (peers object table state same member).1
    · intro object table state member
      by_cases same : object = before.parameters.object
      · subst object
        simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
        have pair := Option.some.inj member; cases pair
        exact normalFields.arrayValid
      · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
        exact (peers object table state same member).2
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, banks, updated.1, updated.2.1, updated.2.2, peers, separated, normal⟩

end LNF.Reducible
