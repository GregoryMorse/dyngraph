module

public import LNF.Reducible.SourceNativeIntegerRegisteredProfile
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! The current registered payload and actual receiver destination derive
acquisition/resize ranges for a different query. Source triple origin supplies
every actual active-key range, including the previous inserted query. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerRegisteredQuery_resize_geometry (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query longHashSymbol : Nat)
    (current : NativeIntegerCurrentRegisteredQuery heap after p scratch count outcome result query longHashSymbol)
    (resize : NativeIntegerAddResizeGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch) :
    NativeIntegerAddResizeGeometry result.allocations (nativeIntegerRegisteredParameters after p count outcome result query) result.state.array.entries scratch :=
  ⟨⟨current.2.2.owned, current.2.2.objectSeparate, current.2.2.tableSeparate, current.2.2.scratchSeparate⟩,
    fun slot inside value pointer cached active => resize.keys slot inside value pointer cached active⟩

theorem nativeIntegerRegisteredQuery_query_geometry (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query longHashSymbol : Nat)
    (registered : NativeIntegerRegisteredQuery allocations heap p state.array.entries scratch query longHashSymbol)
    (current : NativeIntegerCurrentRegisteredQuery heap after p scratch count outcome result query longHashSymbol)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerAddQueryGeometry (nativeIntegerRegisteredParameters after p count outcome result query) result.state.array.entries := by
  let next := nativeIntegerRegisteredParameters after p count outcome result query
  have header := nativeWordSubview_disjoint (nativeReferenceCountBuffer query) (nativeSetHeaderBuffer p.object)
    (nativeLongPayloadBuffer query (p.sizes query)) (nativeSetObjectBuffer p.object) (nativeLongPayload_reference_subview _ _)
    (nativeSetHeader_subview _) current.2.2.objectSeparate.symm
  have table := nativeWordSubview_disjoint (nativeReferenceCountBuffer query) (nativeSetTableBuffer result.destination result.state.array.entries.length)
    (nativeLongPayloadBuffer query (p.sizes query)) (nativeSetTableBuffer result.destination result.state.array.entries.length) (nativeLongPayload_reference_subview _ _)
    (nativeWordSubview_refl _) current.2.2.tableSeparate.symm
  refine ⟨?_, ?_, registered.protectedRanges, registered.currentSeparate, registered.interpreterSeparate, ?_⟩
  · change query + 8 * 1 ≤ p.object ∨ p.object + 8 * 8 ≤ query at header
    change query + 8 ≤ p.object ∨ p.object + 64 ≤ query
    omega
  · change query + 8 * 1 ≤ result.destination ∨ result.destination + 8 * (2 * result.state.array.entries.length) ≤ query at table
    change query + 8 ≤ result.destination ∨ result.destination + 16 * result.state.array.entries.length ≤ query
    omega
  · intro slot inside value pointer cached active
    by_cases same : pointer = query
    · subst pointer
      exact ⟨Or.inl (by change query + 8 ≤ query + 8; omega), Or.inl (by change query + 8 ≤ query + 16; omega)⟩
    · have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
        rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
      rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
      · rw [inserted.2.1]
        exact nativeLongPayload_reference_fields_separate _ _ _ _ registered.previousSeparate
      · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
        exact nativeLongPayload_reference_fields_separate _ _ _ _ (registered.keysSeparate oldSlot oldInside value pointer cached oldActive same)

end LNF.Reducible
