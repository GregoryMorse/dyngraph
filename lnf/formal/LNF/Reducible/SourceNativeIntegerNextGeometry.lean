module

public import LNF.Reducible.SourceNativeIntegerStoredAddTable
public import LNF.Reducible.SourceNativeIntegerNextProbeFields
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! Actual destination provenance, retained payload owners and source triple
origin derive the next SAME-query/payload/protected-client physical geometry.
The input stages are constructed by the ordinary graph-add wrapper below. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerStoredAdd_current_view_geometry (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p entries scratch)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table entries.length result)
    (kept : NativeWordBuffer) (positive : 0 < kept.words)
    (geometry : NativeIntegerProtectedViewGeometry allocations p entries scratch kept) :
    NativeIntegerProtectedViewGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch kept := by
  have retained := frame kept geometry.owned positive geometry.querySeparate geometry.objectSeparate geometry.tableSeparate geometry.scratchSeparate
  exact ⟨retained.1, geometry.querySeparate, geometry.objectSeparate,
    nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table entries.length result tableGeometry kept geometry.owned geometry.objectSeparate geometry.tableSeparate,
    geometry.scratchSeparate⟩

theorem nativeIntegerStoredAdd_current_resize_geometry (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result)
    (owners : NativeIntegerPayloadOwners result.allocations p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerAddResizeGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch := by
  let next := nativeIntegerNextProbeParameters after p count outcome result
  have query : NativeWordOwns result.allocations (nativeLongPayloadBuffer next.queryPointer (next.sizes next.queryPointer)) ∧
      NativeWordBuffersDisjoint (nativeSetObjectBuffer next.object) (nativeLongPayloadBuffer next.queryPointer (next.sizes next.queryPointer)) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer next.table result.state.array.entries.length) (nativeLongPayloadBuffer next.queryPointer (next.sizes next.queryPointer)) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer next.queryPointer (next.sizes next.queryPointer)) :=
    ⟨owners.1, geometry.query.2.1,
      nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result tableGeometry _ geometry.query.1 geometry.query.2.1 geometry.query.2.2.1,
      geometry.query.2.2.2⟩
  refine ⟨query, ?_⟩
  intro slot inside value pointer cached active
  have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
  · rw [inserted.2.1]; exact query
  · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
    have before := geometry.keys oldSlot oldInside value pointer cached oldActive
    exact ⟨owners.2 oldSlot oldInside value pointer cached oldActive, before.2.1,
      nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result tableGeometry _ before.1 before.2.1 before.2.2.1,
      before.2.2.2⟩

theorem nativeIntegerStoredAdd_current_query_geometry (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (geometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (resizeGeometry : NativeIntegerAddResizeGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerAddQueryGeometry (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries := by
  let next := nativeIntegerNextProbeParameters after p count outcome result
  have tableSeparate := nativeWordSubview_disjoint (nativeSetTableBuffer next.table result.state.array.entries.length)
    (nativeReferenceCountBuffer next.queryPointer) (nativeSetTableBuffer next.table result.state.array.entries.length)
    (nativeLongPayloadBuffer next.queryPointer (next.sizes next.queryPointer)) (nativeWordSubview_refl _)
    (nativeLongPayload_reference_subview _ _) resizeGeometry.query.2.2.1
  refine ⟨geometry.header, ?_, geometry.common, geometry.current, geometry.interpreter, ?_⟩
  · have separate := tableSeparate.symm
    change next.queryPointer + 8 * 1 ≤ next.table ∨ next.table + 8 * (2 * result.state.array.entries.length) ≤ next.queryPointer at separate
    change next.queryPointer + 8 ≤ next.table ∨ next.table + 16 * result.state.array.entries.length ≤ next.queryPointer
    omega
  · intro slot inside value pointer cached active
    have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
      rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
    rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
    · rw [inserted.2.1]
      exact ⟨Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 8; omega), Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega)⟩
    · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
      exact geometry.keys oldSlot oldInside value pointer cached oldActive

theorem nativeIntegerSharedFieldBuffers_positive (p : NativeIntegerProbeParameters) (buffer : NativeByteBuffer)
    (member : buffer ∈ nativeIntegerSharedFieldBuffers p) : 0 < buffer.bytes := by
  simp only [nativeIntegerSharedFieldBuffers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem nativeIntegerStoredAdd_current_shared_geometry (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p entries scratch)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table entries.length result)
    (geometry : NativeIntegerSharedGeometry allocations p entries scratch) :
    NativeIntegerSharedGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch := by
  intro buffer member
  have beforeMember : buffer ∈ nativeIntegerSharedFieldBuffers p := member
  obtain ⟨kept, protectedView, lower, upper⟩ := geometry buffer beforeMember
  have bytesPositive := nativeIntegerSharedFieldBuffers_positive p buffer beforeMember
  exact ⟨kept, nativeIntegerStoredAdd_current_view_geometry allocations heap after p entries scratch count outcome result frame tableGeometry kept (by omega) protectedView, lower, upper⟩

end LNF.Reducible
