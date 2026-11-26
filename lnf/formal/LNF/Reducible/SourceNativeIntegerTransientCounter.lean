module

public import LNF.Reducible.SourceNativeIntegerCounterBank

public section

/-! Current persistent pointer words and actual live temporary identities
derive safe literal reference acquire/release, their complete integer bank,
unchanged owning slots and continuing transient count matching. A persistent
owning slot proves nonzero release; no desired future reserve is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerReferenceCounter_population_fields (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (slots : List (Nat × Nat)) (before : NativeReferenceSlots allocations heap slots) (held value : Nat)
    (separate : ∀ slot, slot ∈ slots → NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩) :
    NativeReferenceSlots allocations (nativeByteStoreLE heap held 8 value) slots := by
  refine ⟨before.1, ?_⟩
  intro slot member
  have word := before.2 slot member
  have old := nativeOwnedWordRead_byte allocations valid heap _ _ _ word
  have current := nativeOwnedByteRead_storeLE_frame allocations heap held 8 value slot.1 8 slot.2
    (by simpa only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] using old) (separate slot member)
  have aligned := (nativeWordOwns_valid allocations valid _ word.owned).2.1
  exact ⟨word.owned, by change 0 < 1; decide, by
    simp only [nativeWordAddress, Nat.mul_zero, Nat.add_zero]
    rw [nativeAlignedByteWordHeap_at _ slot.1 aligned]; exact current.observed⟩

theorem nativeIntegerRegistryPopulation_slot_positive (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (roots : List (Nat × Nat)) (address held : Nat)
    (owner : (address, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects) :
    0 < ((roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count held := by
  apply List.count_pos_iff.mpr
  exact List.mem_map.mpr ⟨(address, held), owner, rfl⟩

theorem nativeIntegerTransientAcquire_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary) (live : temporary.length ≤ 1)
    (held : Nat) (registered : pool held)
    (separate : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects → NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩) :
    let after := nativeByteStoreLE heap held 8 (p.counts held + 1)
    let next := nativeIntegerReferenceCounterParameters p held true
    NativeByteCountRun allocations heap held 8 true (p.counts held) after [.read held 8 (p.counts held), .store held 8 (p.counts held + 1)] ∧
    NativeIntegerRegistryBank allocations after next entries scratch longHashSymbol pool ∧
    NativeReferenceSlots allocations after (roots ++ nativeIntegerRegistryReferenceSlots records objects) ∧
    NativeIntegerTransientReferenceMatches pool next.counts records objects roots (held :: temporary) ∧
    (∀ pointer, pool pointer → next.counts pointer + 2 < 2 ^ 63) ∧
    (∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer) ∧ (held :: temporary).length ≤ 2 := by
  have room := nativeIntegerTransientReferenceMatches_room allocations valid heap pool p.counts records objects roots temporary population matching (by omega)
  have actual := nativeIntegerReferenceCounter_registry_bank allocations valid heap p entries scratch longHashSymbol pool bank held registered true
    (by intro _; have bound := room held registered; omega) (by intro impossible; cases impossible)
  have fields := nativeIntegerReferenceCounter_population_fields allocations valid heap _ population held (p.counts held + 1) separate
  have current := nativeIntegerTransientReferenceMatches_acquire pool p.counts records objects roots temporary matching held
  have length : (held :: temporary).length ≤ 2 := by simp only [List.length_cons]; omega
  have afterRoom := nativeIntegerTransientReferenceMatches_room allocations valid _ pool _ records objects roots (held :: temporary) fields current length
  exact ⟨actual.1, actual.2.2.1, fields, current, afterRoom, actual.2.2.2, length⟩

theorem nativeIntegerTransientRelease_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (held : Nat) (registered : pool held)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots (held :: temporary)) (live : temporary.length ≤ 1)
    (address : Nat) (owner : (address, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects)
    (separate : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects → NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩) :
    let after := nativeByteStoreLE heap held 8 (p.counts held - 1)
    let next := nativeIntegerReferenceCounterParameters p held false
    NativeByteCountRun allocations heap held 8 false (p.counts held) after [.read held 8 (p.counts held), .store held 8 (p.counts held - 1)] ∧
    NativeIntegerRegistryBank allocations after next entries scratch longHashSymbol pool ∧
    NativeReferenceSlots allocations after (roots ++ nativeIntegerRegistryReferenceSlots records objects) ∧
    NativeIntegerTransientReferenceMatches pool next.counts records objects roots temporary ∧
    (∀ pointer, pool pointer → next.counts pointer + 2 < 2 ^ 63) ∧
    (∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer) ∧ 1 < p.counts held := by
  have persistent := nativeIntegerRegistryPopulation_slot_positive records objects roots address held owner
  have positive := nativeIntegerTransientReferenceMatches_release_positive pool p.counts records objects roots temporary held matching registered persistent
  have actual := nativeIntegerReferenceCounter_registry_bank allocations valid heap p entries scratch longHashSymbol pool bank held registered false
    (by intro impossible; cases impossible) (fun _ => positive.1)
  have fields := nativeIntegerReferenceCounter_population_fields allocations valid heap _ population held (p.counts held - 1) separate
  have current := nativeIntegerTransientReferenceMatches_release pool p.counts records objects roots temporary held matching
  have afterRoom := nativeIntegerTransientReferenceMatches_room allocations valid _ pool _ records objects roots temporary fields current (by omega)
  exact ⟨actual.1, actual.2.2.1, fields, current, afterRoom, actual.2.2.2, positive.1⟩

end LNF.Reducible
