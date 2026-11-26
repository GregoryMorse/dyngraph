module

public import LNF.Reducible.SourceNativeIntegerRegistryProfile

public section

/-! Ordinary current registry/receiver fields construct the SAME complete
hash and stored add, with all resize outcomes, actual current registry,
membership and normal continuation invariant. No completed body, after bank,
after owner/table certificate or unexplained output budget is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerRegistryAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p state.array.entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (room : ∀ pointer, pool pointer → p.counts pointer + 1 < 2 ^ 63)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length) (counts : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (bits : p.tableBits = state.array.tableBits) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64)
    (queryNotDummy : p.queryPointer ≠ p.dummy) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ outcome result after addEvents cost answer probeEvents hashEvents,
      NativeIntegerHashProviderRun allocations heap p longHashSymbol (nativeIntegerHashedParameters heap p).hash hashEvents ∧
      NativeOwnedByteRun allocations hashEvents heap heap ∧
      hashEvents.length = 4 + pythonLongHashReadCount (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      hashEvents.length ≤ 7 + (p.sizes p.queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun allocations heap (nativeIntegerHashedParameters heap p) state.array.entries (p.counts p.queryPointer)
        answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap (hashEvents.map nativeAtomicScalarEvent ++ addEvents) result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after (nativeIntegerHashedParameters heap p) scratch (p.counts p.queryPointer) outcome result ∧
      NativeIntegerAddProtectedFrame allocations result.allocations heap after (nativeIntegerHashedParameters heap p) state.array.entries scratch ∧
      NativeIntegerPayloadOwners result.allocations (nativeIntegerHashedParameters heap p) state.array.entries ∧
      NativeIntegerRetainedOwners allocations result.allocations (nativeIntegerHashedParameters heap p) state.array.entries ∧
      NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result ∧
      NativeIntegerRegistryBank result.allocations after
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) (p.counts p.queryPointer) outcome result)
        result.state.array.entries scratch longHashSymbol pool ∧
      (∀ pointer, pool pointer → NativeIntegerCurrentHashClient result.allocations heap after (nativeIntegerHashedParameters heap p) pointer longHashSymbol) ∧
      (∀ key, key ∈ sourceSetProbeKeys result.state.array.entries ↔ key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceSetProbeKeys state.array.entries) ∧
      (∀ branch, outcome = some branch → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array) ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧ cost.resizeScans ≤ state.array.entries.length ∧
      cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  let hashed := nativeIntegerHashedParameters heap p
  have initial := nativeIntegerRegistryBank_hashed allocations heap p state.array.entries scratch longHashSymbol pool bank
  have fields := nativeIntegerRegistryBank_probe_fields allocations heap p state scratch longHashSymbol pool bank selected room represented storage counts arrayValid.1 bits
  have geometry := nativeIntegerRegistryBank_call_geometry allocations heap hashed state.array.entries scratch longHashSymbol pool initial selected
  have reference := bank.references p.queryPointer selected
  have queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 (p.counts p.queryPointer) :=
    ⟨nativeWordOwns_subview allocations _ _ (bank.payloads p.queryPointer selected).1 (nativeLongPayload_reference_subview _ _),
      by change 0 < 1; decide,
      by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using reference.countRead⟩
  have signed : hashed.tableBits ≤ 63 := by
    have bound := sourceSetArrayAllocationValid_bits 16 (by decide) state.array arrayValid.1
    change p.tableBits ≤ 63; rw [bits]; omega
  obtain ⟨hashEvents, provider, hashMemory, hashExact, hashBound, hashValid, hashNotError⟩ :=
    nativeIntegerHashProviderRun_exists allocations heap p longHashSymbol (bank.hashes p.queryPointer selected) bank.nonUnicode (bank.integers p.queryPointer selected)
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, probe, source, packet, post, frame, owners, retained, tableGeometry,
      rounds, positions, comparisons, scansMatch, slotsMatch, roundsMatch⟩ :=
    nativePinnedIntegerStoredAdd_table_exists allocations valid heap heapValid hashed state scratch fields geometry.1 geometry.2 represented storage counts arrayValid.1 arrayValid.2.1
      signed dummyPositive dummyBound queryNotDummy (p.counts p.queryPointer) queryRead reference.positive (room p.queryPointer selected) pythonLongHash rfl malloc provenance ready
  have afterBank := nativeIntegerStoredAdd_registry_bank allocations valid heap after hashed state scratch longHashSymbol pool initial selected outcome result post frame owners tableGeometry
    (room p.queryPointer selected) pythonLongHash malloc cost source arrayValid.1
  have membership := nativePinnedIntegerStoredAdd_source_membership heap hashed pythonLongHash malloc state result.state outcome cost source counts arrayValid.1 arrayValid.2.2
  have normal (branch : PythonSetMutationBranch) (returned : outcome = some branch) :
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array := by
    subst outcome
    exact nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after hashed scratch (p.counts p.queryPointer) branch result post pythonLongHash malloc state cost source counts arrayValid
  have costs := nativeSetStoredCallClient_rehash_cost pythonLongHash malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer source counts arrayValid.1 arrayValid.2.1
  exact ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound,
    probe, source, nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations hashMemory) packet, post, frame, owners, retained, tableGeometry,
    afterBank.1, afterBank.2, membership, normal, rounds, positions, comparisons, costs⟩

end LNF.Reducible
