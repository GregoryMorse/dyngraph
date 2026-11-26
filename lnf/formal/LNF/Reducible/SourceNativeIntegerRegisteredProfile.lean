module

public import LNF.Reducible.SourceNativeIntegerRegisteredQuery
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! Actual current query/reference/type fields and source entry origin derive
the complete receiver profile for a DIFFERENT initially registered query.
The previous query's temporary room follows conditionally from two original
increments of room; distinct old key counts retain their original room. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerRegisteredParameters (after : NativeByteHeap) (p : NativeIntegerProbeParameters) (count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query : Nat) : NativeIntegerProbeParameters :=
  { nativeIntegerNextProbeParameters after p count outcome result with queryPointer := query, hash := pythonLongHash (nativeLongDecodedValue after query) }

theorem nativeIntegerRegisteredQuery_common_fields (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query longHashSymbol : Nat)
    (common : NativeIntegerProbeCommonFields result.allocations after (nativeIntegerNextProbeParameters after p count outcome result))
    (current : NativeIntegerCurrentRegisteredQuery heap after p scratch count outcome result query longHashSymbol) :
    NativeIntegerProbeCommonFields result.allocations after (nativeIntegerRegisteredParameters after p count outcome result query) := by
  have hashRange := pythonLongHash_signed64 (nativeLongDecodedValue after query)
  exact ⟨hashRange.1, hashRange.2, current.1.2.1.objectNonzero, common.nonUnicode, common.tableRead, common.maskRead,
    common.threadFields, common.room, common.limitBound, current.1.1, common.boolFields⟩

theorem nativeIntegerRegisteredQuery_current_profile (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query longHashSymbol : Nat)
    (registered : NativeIntegerRegisteredQuery allocations heap p state.array.entries scratch query longHashSymbol)
    (current : NativeIntegerCurrentRegisteredQuery heap after p scratch count outcome result query longHashSymbol)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (common : NativeIntegerProbeCommonFields result.allocations after (nativeIntegerNextProbeParameters after p count outcome result))
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (selfGeometry : NativeLongRichCompareGeometry p.queryPointer p.queryPointer p.intType p.trueObject p.falseObject
      (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes p.queryPointer) (p.sizes p.queryPointer))
    (references : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeIntegerCurrentReferenceFields result.allocations after pointer (nativeIntegerAddCurrentCounts p count outcome pointer))
    (types : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeLongFields result.allocations after pointer (p.sizes pointer) (p.digits pointer) ∧
        NativeLongDispatchFields result.allocations after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (room : count + 2 < 2 ^ 63) :
    NativeIntegerProbeTableFields result.allocations after (nativeIntegerRegisteredParameters after p count outcome result query) result.state.array.entries := by
  let next := nativeIntegerRegisteredParameters after p count outcome result query
  have currentCommon := nativeIntegerRegisteredQuery_common_fields heap after p scratch count outcome result query longHashSymbol common current
  have represented : NativeSetTableWords (nativeAlignedByteWordHeap after) next.dummy (nativeLongDecodedValue after) next.table result.state.array.entries := by
    rw [post.matching]
    exact post.represented.2.2.2.2.1
  refine ⟨currentCommon, post.allocation.1, post.storage.2.1, represented, ?_⟩
  intro slot inside value pointer cached active
  have reference := references slot inside value pointer cached active
  have typed := types slot inside value pointer cached active
  have currentDispatch : NativeLongDispatchFields result.allocations after pointer query p.intType p.longRichCompareSymbol p.flags :=
    ⟨typed.2.leftType, current.1.2.1.objectType, typed.2.richSlot, typed.2.typeFlags, typed.2.typeNonzero, typed.2.symbolNonzero, typed.2.longSubclass⟩
  have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  have oldOrigin : pointer ≠ p.queryPointer → ∃ oldSlot, oldSlot < state.array.entries.length ∧
      sourceSetProbeArray state.array.entries oldSlot = .active value pointer cached := by
    intro different
    rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
    · exact (different inserted.2.1).elim
    · exact old
  have ranges : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨query + 8, 8⟩ ∧
      NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨query + 16, 8 + 4 * (p.sizes query).natAbs⟩ := by
    by_cases sameQuery : pointer = query
    · subst pointer
      exact ⟨Or.inl (by change query + 8 ≤ query + 8; omega), Or.inl (by change query + 8 ≤ query + 16; omega)⟩
    · by_cases previous : pointer = p.queryPointer
      · subst pointer
        exact nativeLongPayload_reference_fields_separate _ _ _ _ registered.previousSeparate.symm
      · obtain ⟨oldSlot, oldInside, oldActive⟩ := oldOrigin previous
        exact nativeLongPayload_reference_fields_separate _ _ _ _ (registered.keysSeparate oldSlot oldInside value pointer cached oldActive sameQuery).symm
  by_cases previous : pointer = p.queryPointer
  · subst pointer
    have countUpper : nativePinnedIntegerStoredAddQueryCount count outcome ≤ count + 1 := by
      cases outcome with
      | none => simp [nativePinnedIntegerStoredAddQueryCount]
      | some branch => cases branch <;> simp [nativePinnedIntegerStoredAddQueryCount]
    have bounded : next.counts p.queryPointer + 1 < 2 ^ 63 := by
      change nativeIntegerAddCurrentCounts p count outcome p.queryPointer + 1 < 2 ^ 63
      simp only [nativeIntegerAddCurrentCounts, ↓reduceIte]
      omega
    exact ⟨reference.headerOwned, reference.countRead, reference.positive, bounded, typed.1, currentDispatch,
      nativeLongRichCompareGeometry_retarget _ _ _ _ _ _ _ _ _ _ _ selfGeometry registered.richGeometry,
      nativeIntegerProtectedRanges_retarget p p.queryPointer query queryGeometry.common ranges.1 ranges.2,
      queryGeometry.current, queryGeometry.interpreter⟩
  · obtain ⟨oldSlot, oldInside, oldActive⟩ := oldOrigin previous
    have old := fields.keys oldSlot oldInside value pointer cached oldActive
    have bounded : next.counts pointer + 1 < 2 ^ 63 := by
      change nativeIntegerAddCurrentCounts p count outcome pointer + 1 < 2 ^ 63
      simp only [nativeIntegerAddCurrentCounts, ite_eq_right previous]
      exact old.bounded
    exact ⟨reference.headerOwned, reference.countRead, reference.positive, bounded, typed.1, currentDispatch,
      nativeLongRichCompareGeometry_retarget _ _ _ _ _ _ _ _ _ _ _ old.geometry registered.richGeometry,
      nativeIntegerProtectedRanges_retarget p pointer query old.protectedRanges ranges.1 ranges.2,
      old.currentSeparate, old.interpreterSeparate⟩

end LNF.Reducible
