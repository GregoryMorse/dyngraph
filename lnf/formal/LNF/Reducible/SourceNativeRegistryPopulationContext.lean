module

public import LNF.Reducible.SourceNativeRegistryReferenceFields
public import LNF.Reducible.SourceNativeIntegerRegistryCall

public section

/-! A selected receiver's ordinary call representation is derived from the
current total registry population. Peer key words supply the external slice;
stable root ownership and geometry survive the actual selected mutation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerRegistryExternalSlots_geometry (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (scratch : Nat) (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (unique : objects.Nodup) (roots : List (Nat × Nat))
    (present : records p.object = some (p.table, state))
    (rootGeometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (payloads : NativeIntegerReceiverPayloadGeometry p pool records)
    (separated : NativeSetRegistrySeparated scratch ⟨[], fun _ => none, records⟩) :
    NativeIntegerExternalReferenceGeometry p state.array.entries scratch pool (nativeIntegerRegistryExternalSlots records objects roots p.object) := by
  have peerRanges (slot : Nat × Nat) (member : slot ∈ nativeIntegerRegistryReferenceSlots records (objects.erase p.object)) :
      NativeSetClientProtected p.object p.table state.array.entries.length scratch ⟨slot.1, 1⟩ ∧
        ∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨slot.1, 8⟩ := by
    obtain ⟨peer, table, peerState, peerMember, peerRecord, peerSlot⟩ := nativeIntegerRegistryReferenceSlots_member records _ slot member
    have different := (unique.mem_erase_iff.mp peerMember).1
    have ranges := (separated p.object p.table state peer table peerState present peerRecord (Ne.symm different)).2
    have subview := nativeSetReferenceSlots_subviews table peerState.array.entries slot peerSlot
    refine ⟨⟨nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview ranges.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview ranges.2.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview ranges.2.2⟩, ?_⟩
    intro pointer registered
    have counterSubview : NativeWordSubview ⟨pointer, 1⟩ (nativeLongPayloadBuffer pointer (p.sizes pointer)) :=
      ⟨0, by simp [nativeLongPayloadBuffer], by change 0 + 1 ≤ 3 + ((p.sizes pointer).natAbs + 1) / 2; omega⟩
    exact nativeWordSubview_disjoint _ _ _ _ counterSubview subview (payloads peer table peerState peerRecord pointer registered).2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro slot member
    rcases List.mem_append.mp member with root | peer
    · exact (rootGeometry.receivers p.object p.table state present slot root).1
    · exact (peerRanges slot peer).1.1
  · intro slot member
    rcases List.mem_append.mp member with root | peer
    · exact (rootGeometry.receivers p.object p.table state present slot root).2
    · exact (peerRanges slot peer).1.2.1
  · intro slot member
    rcases List.mem_append.mp member with root | peer
    · exact rootGeometry.scratch slot root
    · exact (peerRanges slot peer).1.2.2
  · intro pointer registered slot member
    rcases List.mem_append.mp member with root | peer
    · exact rootGeometry.counters pointer registered slot root
    · exact (peerRanges slot peer).2 pointer registered

theorem nativeIntegerRegistryRoots_updated (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (roots : List (Nat × Nat)) (present : records p.object = some (p.table, state)) (selected : pool p.queryPointer)
    (rootFields : NativeReferenceSlots allocations heap roots) (geometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch)
    (destination : NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result) :
    NativeReferenceSlots result.allocations after roots ∧
      NativeIntegerRegistryRootGeometry (nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result)
        scratch pool (nativeIntegerReceiverRecordsWrite records p.object result) roots := by
  have selectedGeometry : NativeIntegerExternalReferenceGeometry p state.array.entries scratch pool roots :=
    ⟨fun slot member => (geometry.receivers p.object p.table state present slot member).1,
      fun slot member => (geometry.receivers p.object p.table state present slot member).2, geometry.scratch, geometry.counters⟩
  have retained := nativeIntegerStoredAdd_external_references allocations valid heap after p state.array.entries scratch longHashSymbol pool roots
    selected rootFields selectedGeometry outcome result frame destination
  refine ⟨retained.1, ⟨?_, geometry.scratch, geometry.counters⟩⟩
  intro object table peerState member slot rootMember
  by_cases same : object = p.object
  · subst object
    simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
    have pair := Option.some.inj member; cases pair
    exact ⟨retained.2.objectSeparate slot rootMember, retained.2.tableSeparate slot rootMember⟩
  · simp only [nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
    exact geometry.receivers object table peerState member slot rootMember

theorem nativeIntegerRegistryPopulationReady_select (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (valid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (banks : NativeIntegerReceiverBanks before.allocations before.heap before.parameters scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (matching : NativeIntegerRegistryReferenceMatches pool before.parameters.counts records objects roots)
    (bits : before.parameters.tableBits = before.state.array.tableBits)
    (dummyPositive : 0 < before.parameters.dummy) (dummyBound : before.parameters.dummy < 2 ^ 64)
    (notDummy : ∀ pointer, pool pointer → pointer ≠ before.parameters.dummy) :
    NativeIntegerPopulationReady scratch longHashSymbol pool
      (nativeIntegerRegistryExternalSlots records objects roots before.parameters.object) before := by
  have receiver := registryReady.fields before.parameters.object before.parameters.table before.state present
  have tableFields : NativeIntegerRegistryTableFields before.allocations before.heap before.parameters.dummy records := by
    intro object table state member
    have fields := registryReady.fields object table state member
    exact ⟨fields.represented.2.2.2.2.1, fields.storage.2.1⟩
  have externalFields := nativeIntegerRegistryExternalSlots_fields before.allocations before.heap heapValid before.parameters scratch pool records objects
    enumeration.1 roots rootFields rootGeometry tableFields registryReady.separated before.parameters.object
  have externalGeometry := nativeIntegerRegistryExternalSlots_geometry before.parameters before.state scratch pool records objects enumeration.1 roots present
    rootGeometry payloads registryReady.separated
  have member := (enumeration.2 before.parameters.object).mpr ⟨before.parameters.table, before.state, present⟩
  have referenceMatch := nativeIntegerRegistryReferenceMatches_select pool before.parameters.counts records objects roots matching
    before.parameters.object before.parameters.table before.state member present
  have bank := banks before.parameters.object before.parameters.table before.state present
  have same : nativeIntegerReceiverParameters before.parameters before.parameters.object before.parameters.table before.state.array.tableBits = before.parameters := by
    rw [← bits]; rfl
  rw [same] at bank
  exact ⟨⟨valid, heapValid, bank, externalFields, externalGeometry, referenceMatch, receiver.represented, receiver.storage, receiver.countMatch,
    receiver.allocation, bits, dummyPositive, dummyBound, notDummy, receiver.ranges⟩,
    arrays before.parameters.object before.parameters.table before.state present⟩

end LNF.Reducible
