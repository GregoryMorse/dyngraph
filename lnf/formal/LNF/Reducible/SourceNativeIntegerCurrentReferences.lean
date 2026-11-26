module

public import LNF.Reducible.SourceNativeIntegerStoredAddOwned
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! The SAME result derives current query/key header ownership and exact
reference words. Only the query can retain a net increment; aliases use
the observed initial count, while distinct old keys keep their count. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerAddCurrentCounts (p : NativeIntegerProbeParameters) (count : Nat)
    (outcome : Option PythonSetMutationBranch) (pointer : Nat) : Nat :=
  if pointer = p.queryPointer then nativePinnedIntegerStoredAddQueryCount count outcome else p.counts pointer

structure NativeIntegerCurrentReferenceFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (pointer count : Nat) : Prop where
  headerOwned : NativeWordOwns allocations (nativeObjectHeaderBuffer pointer)
  countRead : nativeAlignedByteWordHeap heap pointer = some count
  positive : 0 < count
  countBound : count < 2 ^ 63

theorem nativePinnedIntegerStoredAddQueryCount_bounds (count : Nat) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (outcome : Option PythonSetMutationBranch) :
    0 < nativePinnedIntegerStoredAddQueryCount count outcome ∧ nativePinnedIntegerStoredAddQueryCount count outcome < 2 ^ 63 := by
  cases outcome with
  | none => simp only [nativePinnedIntegerStoredAddQueryCount]; omega
  | some branch => cases branch <;> simp only [nativePinnedIntegerStoredAddQueryCount] <;> omega

theorem nativeIntegerOldKey_reference_geometry (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch)
    (slot : Nat) (inside : slot < entries.length) (value : Int) (pointer : Nat) (cached : Int)
    (active : sourceSetProbeArray entries slot = .active value pointer cached) (different : pointer ≠ p.queryPointer) :
    NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeReferenceCountBuffer pointer) := by
  have key := geometry.keys slot inside value pointer cached active
  have subview := nativeLongPayload_reference_subview pointer (p.sizes pointer)
  have queryAligned := (nativeWordOwns_valid allocations valid _ geometry.query.1).2.1
  have keyAligned := (nativeWordOwns_valid allocations valid _ key.1).2.1
  refine ⟨nativeWordOwns_subview allocations _ _ key.1 subview, ?_,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.2.2⟩
  change p.queryPointer % 8 = 0 at queryAligned
  change pointer % 8 = 0 at keyAligned
  change p.queryPointer + 8 ≤ pointer ∨ pointer + 8 ≤ p.queryPointer
  omega

theorem nativeIntegerAddProtectedFrame_old_reference (allocations afterAllocations : List NativeWordBuffer)
    (valid : NativeWordAllocationsValid allocations) (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch slot : Nat) (inside : slot < entries.length) (value : Int) (pointer : Nat) (cached : Int)
    (active : sourceSetProbeArray entries slot = .active value pointer cached) (different : pointer ≠ p.queryPointer)
    (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch)
    (frame : NativeIntegerAddProtectedFrame allocations afterAllocations heap after p entries scratch)
    (fields : NativeIntegerProbeTableFields allocations heap p entries) :
    nativeAlignedByteWordHeap after pointer = some (p.counts pointer) := by
  have keyGeometry := nativeIntegerOldKey_reference_geometry allocations valid p entries scratch geometry slot inside value pointer cached active different
  have retained := frame _ keyGeometry.owned (by change 0 < 1; decide) keyGeometry.querySeparate keyGeometry.objectSeparate keyGeometry.tableSeparate keyGeometry.scratchSeparate
  have initial : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer pointer) 0 (p.counts pointer) :=
    ⟨keyGeometry.owned, by change 0 < 1; decide, by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using (fields.keys slot inside value pointer cached active).countRead⟩
  have byteRead := nativeOwnedWordRead_byte allocations valid heap _ _ _ initial
  have current := nativeOwnedByteRead_live_frame allocations afterAllocations heap after _ retained.1 retained.2 pointer 8 (p.counts pointer)
    (by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using byteRead)
    (Nat.le_refl _) (by change pointer + 8 ≤ pointer + 8 * 1; omega)
  have aligned := (nativeWordOwns_valid allocations valid _ keyGeometry.owned).2.1
  rw [nativeAlignedByteWordHeap_at after pointer aligned]
  exact current.observed

theorem nativeIntegerStoredAdd_current_reference_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch)
    (owners : NativeIntegerPayloadOwners result.allocations p state.array.entries)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerCurrentReferenceFields result.allocations after p.queryPointer (nativeIntegerAddCurrentCounts p count outcome p.queryPointer) ∧
      ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
        sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
        NativeIntegerCurrentReferenceFields result.allocations after pointer (nativeIntegerAddCurrentCounts p count outcome pointer) := by
  have bounds := nativePinnedIntegerStoredAddQueryCount_bounds count positive bounded outcome
  have query : NativeIntegerCurrentReferenceFields result.allocations after p.queryPointer (nativeIntegerAddCurrentCounts p count outcome p.queryPointer) :=
    ⟨nativeWordOwns_subview result.allocations _ _ owners.1 (nativeLongPayload_header_subview p.queryPointer (p.sizes p.queryPointer)),
      by simpa only [nativeIntegerAddCurrentCounts, ↓reduceIte] using post.queryCount,
      by simpa only [nativeIntegerAddCurrentCounts, ↓reduceIte] using bounds.1,
      by simpa only [nativeIntegerAddCurrentCounts, ↓reduceIte] using bounds.2⟩
  have oldReference (slot : Nat) (inside : slot < state.array.entries.length) (value : Int) (pointer : Nat) (cached : Int)
      (active : sourceSetProbeArray state.array.entries slot = .active value pointer cached) :
      NativeIntegerCurrentReferenceFields result.allocations after pointer (nativeIntegerAddCurrentCounts p count outcome pointer) := by
    by_cases same : pointer = p.queryPointer
    · subst pointer; exact query
    · have oldFields := fields.keys slot inside value pointer cached active
      exact ⟨nativeWordOwns_subview result.allocations _ _ (owners.2 slot inside value pointer cached active)
          (nativeLongPayload_header_subview pointer (p.sizes pointer)),
        by simpa only [nativeIntegerAddCurrentCounts, ite_eq_right same] using
          nativeIntegerAddProtectedFrame_old_reference allocations result.allocations valid heap after p state.array.entries scratch slot inside value pointer cached active same geometry frame fields,
        by simpa only [nativeIntegerAddCurrentCounts, ite_eq_right same] using oldFields.positive,
        by simp only [nativeIntegerAddCurrentCounts, ite_eq_right same]; have bound := oldFields.bounded; omega⟩
  refine ⟨query, ?_⟩
  intro slot inside value pointer cached active
  have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
  · rw [inserted.2.1]; exact query
  · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
    exact oldReference oldSlot oldInside value pointer cached oldActive

end LNF.Reducible
