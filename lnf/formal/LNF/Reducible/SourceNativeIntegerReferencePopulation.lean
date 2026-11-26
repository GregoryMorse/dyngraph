module

public import LNF.Reducible.SourceNativeSetReferenceSlots

public section

/-! Exact initialized reference-count/owning-slot representation for one
receiver and a fixed external ownership slice. Actual source multiplicity
and protected external words preserve this equation. Address capacity then
derives signed temporary room, without a scalar future-budget premise.
Producing a complete external interpreter ownership slice remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def NativeIntegerReferenceMatches (pool : Nat → Prop) (counts : Nat → Nat)
    (external : List (Nat × Nat)) (entries : List (PythonSetProbeEntry Int)) : Prop :=
  ∀ pointer, pool pointer → counts pointer = (external.map Prod.snd).count pointer + (sourceSetOwnedIdentities entries).count pointer

structure NativeIntegerExternalReferenceGeometry (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop) (external : List (Nat × Nat)) : Prop where
  objectSeparate : ∀ slot, slot ∈ external → NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) ⟨slot.1, 1⟩
  tableSeparate : ∀ slot, slot ∈ external → NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) ⟨slot.1, 1⟩
  scratchSeparate : ∀ slot, slot ∈ external → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) ⟨slot.1, 1⟩
  counters : ∀ pointer, pool pointer → ∀ slot, slot ∈ external → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨slot.1, 8⟩

theorem nativeIntegerReferenceMatches_source_add (p : NativeIntegerProbeParameters) (pool : Nat → Prop)
    (external : List (Nat × Nat)) (query : Int) (hash : Int → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat)
    {state result : SourceSetStoredState Int} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun 16 hash hashWord malloc query p.queryPointer true state outcome result cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array)
    (before : NativeIntegerReferenceMatches pool p.counts external state.array.entries) :
    NativeIntegerReferenceMatches pool (nativeIntegerAddCurrentCounts p (p.counts p.queryPointer) outcome) external result.array.entries := by
  intro pointer present
  have multiplicity := sourceSetStoredAdd_owned_counts hash hashWord malloc query p.queryPointer run allocation pointer
  have counts := nativeIntegerAddCurrentCounts_step p (p.counts p.queryPointer) outcome pointer
  have initial : nativeIntegerBeforeCounts p (p.counts p.queryPointer) pointer = p.counts pointer := by
    by_cases same : pointer = p.queryPointer <;> simp [nativeIntegerBeforeCounts, same]
  rw [initial, before pointer present] at counts
  rw [counts, multiplicity]
  omega

theorem nativeIntegerReferenceMatches_room (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (pool : Nat → Prop) (external : List (Nat × Nat))
    (externalFields : NativeReferenceSlots allocations heap external)
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer p.table entries.length))
    (separate : ∀ slot, slot ∈ external → NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) ⟨slot.1, 1⟩)
    (matching : NativeIntegerReferenceMatches pool p.counts external entries) :
    ∀ pointer, pool pointer → p.counts pointer + 2 < 2 ^ 63 := by
  have tableFields := nativeSetReferenceSlots_fields allocations heap heapValid p.dummy p.table (nativeLongDecodedValue heap) entries represented tableOwned
  have unique : ((external ++ nativeSetReferenceSlots p.table entries).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨externalFields.1, tableFields.1, ?_⟩
    intro left leftMember right rightMember same
    obtain ⟨leftSlot, leftPresent, leftAddress⟩ := List.mem_map.mp leftMember
    obtain ⟨rightSlot, rightPresent, rightAddress⟩ := List.mem_map.mp rightMember
    have outside := separate leftSlot leftPresent
    have inside := nativeWordSubview_bounds _ _ (nativeSetReferenceSlots_subviews p.table entries rightSlot rightPresent)
    change p.table + 8 * (2 * entries.length) ≤ leftSlot.1 ∨ leftSlot.1 + 8 * 1 ≤ p.table at outside
    change p.table ≤ rightSlot.1 ∧ rightSlot.1 + 8 * 1 ≤ p.table + 8 * (2 * entries.length) at inside
    omega
  have population : NativeReferenceSlots allocations heap (external ++ nativeSetReferenceSlots p.table entries) :=
    ⟨unique, by
      intro slot present
      rcases List.mem_append.mp present with left | right
      · exact externalFields.2 slot left
      · exact tableFields.2 slot right⟩
  intro pointer present
  apply nativeReferenceSlots_count_room allocations valid heap _ population pointer (p.counts pointer)
  rw [List.map_append, List.count_append, nativeSetReferenceSlots_targets]
  exact matching pointer present

theorem nativeIntegerStoredAdd_external_references (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat)) (selected : pool p.queryPointer)
    (before : NativeReferenceSlots allocations heap external)
    (geometry : NativeIntegerExternalReferenceGeometry p entries scratch pool external)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p entries scratch)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table entries.length result) :
    NativeReferenceSlots result.allocations after external ∧
      NativeIntegerExternalReferenceGeometry (nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result)
        result.state.array.entries scratch pool external := by
  have retained (slot : Nat × Nat) (present : slot ∈ external) :=
    frame ⟨slot.1, 1⟩ (before.2 slot present).owned (by change 0 < 1; decide)
      (geometry.counters p.queryPointer selected slot present) (geometry.objectSeparate slot present)
      (geometry.tableSeparate slot present) (geometry.scratchSeparate slot present)
  refine ⟨⟨before.1, ?_⟩, ⟨geometry.objectSeparate, ?_, geometry.scratchSeparate, geometry.counters⟩⟩
  · intro slot present
    have word := before.2 slot present
    have original := nativeOwnedWordRead_byte allocations valid heap _ _ _ word
    have keep := retained slot present
    have current := nativeOwnedByteRead_live_frame allocations result.allocations heap after ⟨slot.1, 1⟩ keep.1 keep.2 slot.1 8 slot.2
      (by simpa only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] using original)
      (Nat.le_refl _) (by change slot.1 + 8 ≤ slot.1 + 8 * 1; omega)
    have aligned := (nativeWordOwns_valid allocations valid _ word.owned).2.1
    exact ⟨keep.1, by change 0 < 1; decide, by
      simp only [nativeWordAddress, Nat.mul_zero, Nat.add_zero]
      rw [nativeAlignedByteWordHeap_at after slot.1 aligned]; exact current.observed⟩
  · intro slot present
    exact nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table entries.length result tableGeometry ⟨slot.1, 1⟩
      (before.2 slot present).owned (geometry.objectSeparate slot present) (geometry.tableSeparate slot present)

end LNF.Reducible
