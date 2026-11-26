module

public import LNF.Reducible.SourceNativeRegistryReferenceSlots

public section

/-! Physical initialized owning slots for every current receiver and stable
external roots. Distinct addresses follow from finite enumeration, actual
table fields and registry range separation; signed room follows from the
64-bit address space, without a future reference-count budget. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerRegistryRootGeometry (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (roots : List (Nat × Nat)) : Prop where
  receivers : ∀ object table state, records object = some (table, state) → ∀ slot, slot ∈ roots →
    NativeWordBuffersDisjoint (nativeSetObjectBuffer object) ⟨slot.1, 1⟩ ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) ⟨slot.1, 1⟩
  scratch : ∀ slot, slot ∈ roots → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) ⟨slot.1, 1⟩
  counters : ∀ pointer, pool pointer → ∀ slot, slot ∈ roots → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨slot.1, 8⟩

@[expose] def NativeIntegerRegistryTableFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (dummy : Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  ∀ object table state, records object = some (table, state) →
    NativeSetTableWords (nativeAlignedByteWordHeap heap) dummy (nativeLongDecodedValue heap) table state.array.entries ∧
      NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length)

theorem nativeIntegerReferenceSlots_append (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (left right : List (Nat × Nat)) (leftFields : NativeReferenceSlots allocations heap left) (rightFields : NativeReferenceSlots allocations heap right)
    (separate : ∀ a, a ∈ left → ∀ b, b ∈ right → NativeWordBuffersDisjoint ⟨a.1, 1⟩ ⟨b.1, 1⟩) :
    NativeReferenceSlots allocations heap (left ++ right) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨leftFields.1, rightFields.1, ?_⟩
    intro a aMember b bMember same
    obtain ⟨aSlot, aPresent, aAddress⟩ := List.mem_map.mp aMember
    obtain ⟨bSlot, bPresent, bAddress⟩ := List.mem_map.mp bMember
    have disjoint := separate aSlot aPresent bSlot bPresent
    change aSlot.1 + 8 * 1 ≤ bSlot.1 ∨ bSlot.1 + 8 * 1 ≤ aSlot.1 at disjoint
    omega
  · intro slot member
    rcases List.mem_append.mp member with before | after
    · exact leftFields.2 slot before
    · exact rightFields.2 slot after

theorem nativeIntegerRegistryReferenceSlots_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (dummy scratch : Nat) (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (unique : objects.Nodup)
    (fields : NativeIntegerRegistryTableFields allocations heap dummy records)
    (separated : NativeSetRegistrySeparated scratch ⟨allocations, nativeAlignedByteWordHeap heap, records⟩) :
    NativeReferenceSlots allocations heap (nativeIntegerRegistryReferenceSlots records objects) := by
  induction objects with
  | nil => exact ⟨by simp [nativeIntegerRegistryReferenceSlots], by simp [nativeIntegerRegistryReferenceSlots]⟩
  | cons object rest ih =>
    have shape := List.nodup_cons.mp unique
    have tailFields := ih shape.2
    cases record : records object with
    | none => simpa only [nativeIntegerRegistryReferenceSlots, List.flatMap_cons, nativeIntegerReceiverReferenceSlots, record, List.nil_append] using tailFields
    | some pair =>
      have ownFields := fields object pair.1 pair.2 record
      have ownSlots := nativeSetReferenceSlots_fields allocations heap heapValid dummy pair.1 (nativeLongDecodedValue heap) pair.2.array.entries ownFields.1 ownFields.2
      change NativeReferenceSlots allocations heap (nativeIntegerReceiverReferenceSlots records object ++ nativeIntegerRegistryReferenceSlots records rest)
      simp only [nativeIntegerReceiverReferenceSlots, record]
      apply nativeIntegerReferenceSlots_append allocations heap _ _ ownSlots tailFields
      intro left leftMember right rightMember
      obtain ⟨peer, table, state, peerMember, peerRecord, peerSlot⟩ := nativeIntegerRegistryReferenceSlots_member records rest right rightMember
      have different : object ≠ peer := by intro same; exact shape.1 (same ▸ peerMember)
      have tables := (separated object pair.1 pair.2 peer table state record peerRecord different).2.2.1
      exact nativeWordSubview_disjoint _ _ _ _
        (nativeSetReferenceSlots_subviews pair.1 pair.2.array.entries left leftMember)
        (nativeSetReferenceSlots_subviews table state.array.entries right peerSlot) tables

theorem nativeIntegerRegistryPopulation_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (unique : objects.Nodup) (roots : List (Nat × Nat)) (rootFields : NativeReferenceSlots allocations heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (fields : NativeIntegerRegistryTableFields allocations heap p.dummy records)
    (separated : NativeSetRegistrySeparated scratch ⟨allocations, nativeAlignedByteWordHeap heap, records⟩) :
    NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects) := by
  have tables := nativeIntegerRegistryReferenceSlots_fields allocations heap heapValid p.dummy scratch records objects unique fields separated
  apply nativeIntegerReferenceSlots_append allocations heap _ _ rootFields tables
  intro root rootMember slot slotMember
  obtain ⟨object, table, state, member, record, inside⟩ := nativeIntegerRegistryReferenceSlots_member records objects slot slotMember
  exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _)
    (nativeSetReferenceSlots_subviews table state.array.entries slot inside) (rootGeometry.receivers object table state record root rootMember).2.symm

theorem nativeIntegerRegistryExternalSlots_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (unique : objects.Nodup) (roots : List (Nat × Nat)) (rootFields : NativeReferenceSlots allocations heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (fields : NativeIntegerRegistryTableFields allocations heap p.dummy records)
    (separated : NativeSetRegistrySeparated scratch ⟨allocations, nativeAlignedByteWordHeap heap, records⟩) (object : Nat) :
    NativeReferenceSlots allocations heap (nativeIntegerRegistryExternalSlots records objects roots object) :=
  nativeIntegerRegistryPopulation_fields allocations heap heapValid p scratch pool records (objects.erase object) (unique.erase object)
    roots rootFields rootGeometry fields separated

theorem nativeIntegerRegistryReferenceMatches_room (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (unique : objects.Nodup)
    (roots : List (Nat × Nat)) (rootFields : NativeReferenceSlots allocations heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry p scratch pool records roots)
    (fields : NativeIntegerRegistryTableFields allocations heap p.dummy records)
    (separated : NativeSetRegistrySeparated scratch ⟨allocations, nativeAlignedByteWordHeap heap, records⟩)
    (matching : NativeIntegerRegistryReferenceMatches pool p.counts records objects roots) :
    ∀ pointer, pool pointer → p.counts pointer + 2 < 2 ^ 63 := by
  have slots := nativeIntegerRegistryPopulation_fields allocations heap heapValid p scratch pool records objects unique roots rootFields rootGeometry fields separated
  intro pointer member
  exact nativeReferenceSlots_count_room allocations valid heap _ slots pointer (p.counts pointer) (matching pointer member)

end LNF.Reducible
