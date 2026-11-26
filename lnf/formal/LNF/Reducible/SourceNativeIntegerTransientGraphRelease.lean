module

public import LNF.Reducible.SourceNativeIntegerTransientGraphAdd

public section

/-! A persistent owning occurrence survives the SAME source add, including
allocation failure. Actual current payload/root geometry derives counter versus
owner separation. The yielded temporary then releases by literal nonzero DECREF,
retaining its complete bank/population and composing the SAME byte packet. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerRegistryPopulation_counter_separated
    (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat))
    (geometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (payloads : NativeIntegerReceiverPayloadGeometry p pool records) (held : Nat) (registered : pool held) :
    ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩ := by
  intro slot member
  rcases List.mem_append.mp member with root | tableSlot
  · simpa only [nativeReferenceCountBuffer, NativeWordBuffersDisjoint, NativeByteBuffersDisjoint, Nat.mul_one] using
      geometry.counters held registered slot root
  · obtain ⟨object, table, state, objectMember, present, currentSlot⟩ :=
      nativeIntegerRegistryReferenceSlots_member records objects slot tableSlot
    exact nativeWordSubview_disjoint _ _ _ _ (nativeLongPayload_reference_subview held (p.sizes held))
      (nativeSetReferenceSlots_subviews table state.array.entries slot currentSlot)
      (payloads object table state present held registered).2.symm

theorem nativeIntegerTransientAdd_release_bank
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (before : NativeIntegerPopulationContext)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (temporary : List Nat) (live : temporary.length ≤ 1) (held : Nat) (registered : pool held)
    (address : Nat) (owner : (address, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (allocation : SourceSetArrayAllocationValid 16 before.state.array) (malloc : Nat → Option Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap)
    (hashEvents : List NativeByteMemoryEvent) (addEvents : List NativeAtomicByteEvent) (cost : SourceSetCallCost)
    (answer : Nat × Bool) (probeEvents : List NativeAtomicByteEvent)
    (call : NativeIntegerTransientAddRun scratch longHashSymbol pool before malloc outcome result after hashEvents addEvents cost answer probeEvents)
    (population : NativeIntegerTransientRegistryPost scratch pool objects roots (held :: temporary) before records outcome result after)
    (payloads : NativeIntegerReceiverPayloadGeometry (nativeIntegerPopulationNext before outcome result after).parameters pool
      (nativeIntegerReceiverRecordsWrite records before.parameters.object result)) :
    let next := nativeIntegerPopulationNext before outcome result after
    let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
    let released := nativeByteStoreLE after held 8 (next.parameters.counts held - 1)
    let parameters := nativeIntegerReferenceCounterParameters next.parameters held false
    NativeByteCountRun result.allocations after held 8 false (next.parameters.counts held) released
      [.read held 8 (next.parameters.counts held), .store held 8 (next.parameters.counts held - 1)] ∧
    NativeReferenceCountRun result.allocations (nativeAlignedByteWordHeap after) held false (next.parameters.counts held)
      (nativeAlignedByteWordHeap released) false
      [.read (nativeReferenceCountBuffer held) 0 (next.parameters.counts held),
        .write (.store (nativeReferenceCountBuffer held) 0 (next.parameters.counts held - 1))] ∧
    NativeAtomicByteRun before.allocations before.heap
      ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++
        [.read held 8 (next.parameters.counts held), .store held 8 (next.parameters.counts held - 1)].map nativeAtomicScalarEvent)
      result.allocations released ∧
    NativeByteHeapValid released ∧
    NativeIntegerRegistryBank result.allocations released parameters result.state.array.entries scratch longHashSymbol pool ∧
    NativeReferenceSlots result.allocations released (roots ++ nativeIntegerRegistryReferenceSlots written objects) ∧
    NativeIntegerTransientReferenceMatches pool parameters.counts written objects roots temporary ∧
    (∀ pointer, pool pointer → parameters.counts pointer + 2 < 2 ^ 63) ∧
    (∀ pointer, pool pointer → nativeLongDecodedValue released pointer = nativeLongDecodedValue before.heap pointer) ∧
    1 < next.parameters.counts held := by
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  have oldPositive := nativeIntegerRegistryPopulation_slot_positive records objects roots address held owner
  have member := (enumeration.2 before.parameters.object).mpr ⟨before.parameters.table, before.state, present⟩
  have counts := nativeIntegerRegistryPopulation_source_add_counts before.parameters records objects roots enumeration.1 member before.state present
    (nativeLongDecodedValue before.heap before.parameters.queryPointer) malloc outcome result cost call.source allocation held
  have persistent : 0 < ((roots ++ nativeIntegerRegistryReferenceSlots written objects).map Prod.snd).count held := by
    change 0 < ((roots ++ nativeIntegerRegistryReferenceSlots (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects).map Prod.snd).count held
    omega
  have currentOwner : ∃ currentAddress, (currentAddress, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots written objects := by
    obtain ⟨slot, stored, target⟩ := List.mem_map.mp (List.count_pos_iff.mp persistent)
    rcases slot with ⟨currentAddress, pointer⟩
    change pointer = held at target
    subst pointer
    exact ⟨currentAddress, stored⟩
  obtain ⟨currentAddress, ownerNow⟩ := currentOwner
  have separate := nativeIntegerRegistryPopulation_counter_separated next.parameters scratch pool written objects roots
    population.rootsGeometry payloads held registered
  have release := nativeIntegerTransientRelease_bank result.allocations call.post.allocationsValid after next.parameters result.state.array.entries scratch longHashSymbol pool
    call.bank written objects roots temporary held registered population.population population.matching live currentAddress ownerNow separate
  have memory := (nativeByteCountRun_memory result.allocations after held 8 release.1).1
  have packet := nativeAtomicByteRun_append call.packet (nativeOwnedByteRun_atomic result.allocations memory)
  have counterOwned := nativeWordOwns_subview result.allocations _ _ (call.bank.payloads held registered).1
    (nativeLongPayload_reference_subview held (next.parameters.sizes held))
  have aligned := (nativeWordOwns_valid result.allocations call.post.allocationsValid _ counterOwned).2.1
  have word := nativeByteCountRun_reference_word result.allocations after held release.1 counterOwned aligned (call.bank.references held registered).positive
  have notOne : next.parameters.counts held ≠ 1 := by have positive := release.2.2.2.2.2.2; omega
  refine ⟨release.1, ?_, packet, nativeOwnedByteRun_valid result.allocations memory call.post.byteValid,
    release.2.1, release.2.2.1, release.2.2.2.1, release.2.2.2.2.1, ?_, release.2.2.2.2.2.2⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte, decide_eq_false notOne, nativeReferenceCountResult] using word
  · intro pointer present
    exact (release.2.2.2.2.2.1 pointer present).trans (call.values pointer present)

end LNF.Reducible
