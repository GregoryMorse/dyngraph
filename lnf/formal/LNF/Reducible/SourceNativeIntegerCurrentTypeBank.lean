module

public import LNF.Reducible.SourceSetStoredAddEntryOrigin
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! The actual protected frames derive current query and EVERY final active
key's normalized payload, type, hash and rich slots/flags. Source triple
origin supplies initial physical fields; no final typed bank is a premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerAddProtectedFrame_current_type_bank (allocations afterAllocations : List NativeWordBuffer)
    (valid : NativeWordAllocationsValid allocations) (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (state result : SourceSetStoredState Int) (scratch longHashSymbol : Nat)
    (frame : NativeIntegerAddProtectedFrame allocations afterAllocations heap after p state.array.entries scratch)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (typeGeometry : NativeIntegerProtectedViewGeometry allocations p state.array.entries scratch (nativeLongHashTypeBuffer p.intType))
    (hashDispatch : NativeLongHashDispatchFields allocations heap p.queryPointer p.intType longHashSymbol)
    (richDispatch : NativeLongDispatchFields allocations heap p.queryPointer p.queryPointer p.intType p.longRichCompareSymbol p.flags)
    (hash : Int → Int) (malloc : Nat → Option Nat) (outcome : Option PythonSetMutationBranch) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerCurrentHashClient afterAllocations heap after p p.queryPointer longHashSymbol ∧
      NativeLongDispatchFields afterAllocations after p.queryPointer p.queryPointer p.intType p.longRichCompareSymbol p.flags ∧
      ∀ slot, slot < result.array.entries.length → ∀ value pointer cached,
        sourceSetProbeArray result.array.entries slot = .active value pointer cached →
        NativeIntegerCurrentHashClient afterAllocations heap after p pointer longHashSymbol ∧
          NativeLongDispatchFields afterAllocations after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags := by
  have queryClientGeometry := nativeIntegerHashClientGeometry_query allocations p state.array.entries scratch geometry typeGeometry
  have query := nativeIntegerAddProtectedFrame_hash_client allocations afterAllocations heap after p state.array.entries scratch p.queryPointer longHashSymbol
    frame queryClientGeometry fields.common.queryFields hashDispatch fields.common.nonUnicode
  have typeFrame := frame _ typeGeometry.owned (by change 0 < 26; decide) typeGeometry.querySeparate
    typeGeometry.objectSeparate typeGeometry.tableSeparate typeGeometry.scratchSeparate
  have queryTail := frame _ queryClientGeometry.1.owned (by change 0 < 2 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega)
    queryClientGeometry.1.querySeparate queryClientGeometry.1.objectSeparate queryClientGeometry.1.tableSeparate queryClientGeometry.1.scratchSeparate
  have queryRich := nativeLongDispatchFields_live_frame allocations afterAllocations heap after p.queryPointer p.queryPointer p.intType p.longRichCompareSymbol p.flags
    (p.sizes p.queryPointer) (p.sizes p.queryPointer) richDispatch queryTail.1 queryTail.2 queryTail.1 queryTail.2 typeFrame.1 typeFrame.2
  have oldClient (slot : Nat) (inside : slot < state.array.entries.length) (value : Int) (pointer : Nat) (cached : Int)
      (active : sourceSetProbeArray state.array.entries slot = .active value pointer cached) :
      NativeIntegerCurrentHashClient afterAllocations heap after p pointer longHashSymbol ∧
        NativeLongDispatchFields afterAllocations after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags := by
    have oldFields := fields.keys slot inside value pointer cached active
    have keyGeometry := nativeIntegerHashClientGeometry_active allocations valid p state.array.entries scratch queryGeometry geometry typeGeometry slot inside value pointer cached active
    have initialHash : NativeLongHashDispatchFields allocations heap pointer p.intType longHashSymbol :=
      ⟨oldFields.dispatchFields.leftType, hashDispatch.hashSlot,
        by have positive := (nativeWordOwns_valid allocations valid _ oldFields.headerOwned).1; change 0 < pointer at positive; omega,
        hashDispatch.typeNonzero, hashDispatch.symbolNonzero⟩
    have current := nativeIntegerAddProtectedFrame_hash_client allocations afterAllocations heap after p state.array.entries scratch pointer longHashSymbol
      frame keyGeometry oldFields.integerFields initialHash fields.common.nonUnicode
    have tail := frame _ keyGeometry.1.owned (by change 0 < 2 + ((p.sizes pointer).natAbs + 1) / 2; omega)
      keyGeometry.1.querySeparate keyGeometry.1.objectSeparate keyGeometry.1.tableSeparate keyGeometry.1.scratchSeparate
    exact ⟨current, nativeLongDispatchFields_live_frame allocations afterAllocations heap after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags
      (p.sizes pointer) (p.sizes p.queryPointer) oldFields.dispatchFields tail.1 tail.2 queryTail.1 queryTail.2 typeFrame.1 typeFrame.2⟩
  refine ⟨query, queryRich, ?_⟩
  intro slot inside value pointer cached active
  have present : PythonSetProbeEntry.active value pointer cached ∈ result.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result outcome cost source allocation value pointer cached present with inserted | old
  · rw [inserted.2.1]; exact ⟨query, queryRich⟩
  · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
    exact oldClient oldSlot oldInside value pointer cached oldActive

end LNF.Reducible
