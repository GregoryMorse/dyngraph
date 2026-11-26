module

public import LNF.Reducible.SourceNativeRegistryPopulationGraphCall

public section

/-! Current total owning populations permit selection of any mapped receiver
and registered query. After a normal actual add, every such next call context
is derived from the updated banks, tables, roots and exact global count map. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerRegistryReceiverContext (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (object table : Nat) (state : SourceSetStoredState Int) (query : Nat) : NativeIntegerPopulationContext :=
  ⟨allocations, heap, nativeIntegerHashClientParameters (nativeIntegerReceiverParameters p object table state.array.tableBits) query, state⟩

theorem nativeIntegerRegistryPopulationReady_retarget (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap)
    (banks : NativeIntegerReceiverBanks allocations heap p scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady p.dummy (nativeLongDecodedValue heap) scratch ⟨allocations, nativeAlignedByteWordHeap heap, records⟩)
    (arrays : ∀ object table state, records object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (rootFields : NativeReferenceSlots allocations heap roots) (rootGeometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (payloads : NativeIntegerReceiverPayloadGeometry p pool records)
    (matching : NativeIntegerRegistryReferenceMatches pool p.counts records objects roots)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (notDummy : ∀ pointer, pool pointer → pointer ≠ p.dummy)
    (object table : Nat) (state : SourceSetStoredState Int) (present : records object = some (table, state)) (query : Nat) :
    NativeIntegerPopulationReady scratch longHashSymbol pool (nativeIntegerRegistryExternalSlots records objects roots object)
      (nativeIntegerRegistryReceiverContext allocations heap p object table state query) := by
  let before := nativeIntegerRegistryReceiverContext allocations heap p object table state query
  have currentBanks : NativeIntegerReceiverBanks allocations heap before.parameters scratch longHashSymbol pool records := by
    intro peer peerTable peerState member
    exact nativeIntegerRegistryBank_query allocations heap (nativeIntegerReceiverParameters p peer peerTable peerState.array.tableBits)
      peerState.array.entries scratch longHashSymbol pool (banks peer peerTable peerState member) query
  exact nativeIntegerRegistryPopulationReady_select scratch longHashSymbol pool before records objects enumeration roots valid heapValid present currentBanks
    registryReady arrays rootFields ⟨rootGeometry.receivers, rootGeometry.scratch, rootGeometry.counters⟩ payloads matching rfl dummyPositive dummyBound notDummy

theorem nativeIntegerRegistryPopulationPost_normal_retarget (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (before : NativeIntegerPopulationContext)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (malloc : Nat → Option Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap)
    (hashEvents : List NativeByteMemoryEvent) (addEvents : List NativeAtomicByteEvent) (cost : SourceSetCallCost)
    (answer : Nat × Bool) (probeEvents : List NativeAtomicByteEvent)
    (call : NativeIntegerPopulationCallRun scratch longHashSymbol pool
      (nativeIntegerRegistryExternalSlots records objects roots before.parameters.object) before malloc outcome result after hashEvents addEvents cost answer probeEvents)
    (population : NativeIntegerRegistryPopulationPost scratch pool objects roots before records outcome result after)
    (banks : NativeIntegerReceiverBanks result.allocations after (nativeIntegerPopulationNext before outcome result after).parameters
      scratch longHashSymbol pool (nativeIntegerReceiverRecordsWrite records before.parameters.object result))
    (payloads : NativeIntegerReceiverPayloadGeometry (nativeIntegerPopulationNext before outcome result after).parameters pool
      (nativeIntegerReceiverRecordsWrite records before.parameters.object result))
    (normal : ∀ branch, outcome = some branch →
      NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch (nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result) ∧
      ∀ object table state, nativeIntegerReceiverRecordsWrite records before.parameters.object result object = some (table, state) →
        SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array)
    (branch : PythonSetMutationBranch) (returned : outcome = some branch)
    (object table : Nat) (state : SourceSetStoredState Int)
    (present : nativeIntegerReceiverRecordsWrite records before.parameters.object result object = some (table, state)) (query : Nat) :
    NativeIntegerPopulationReady scratch longHashSymbol pool
      (nativeIntegerRegistryExternalSlots (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects roots object)
      (nativeIntegerRegistryReceiverContext result.allocations after (nativeIntegerPopulationNext before outcome result after).parameters object table state query) := by
  have ready := (normal branch returned).1
  change NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch
    ⟨result.allocations, result.heap, nativeIntegerReceiverRecordsWrite records before.parameters.object result⟩ at ready
  rw [← call.post.matching] at ready
  exact nativeIntegerRegistryPopulationReady_retarget result.allocations after (nativeIntegerPopulationNext before outcome result after).parameters
    scratch longHashSymbol pool _ objects population.enumeration roots call.post.allocationsValid call.post.byteValid banks ready (normal branch returned).2
    population.rootsFields population.rootsGeometry payloads population.matching call.current.dummyPositive call.current.dummyBound call.current.notDummy
    object table state present query

end LNF.Reducible
