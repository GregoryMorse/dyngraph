module

public import LNF.Reducible.SourceNativeIntegerSharedFields
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! Current receiver table/mask and shared fields derive the SAME-query pinned
add scan profile. Only distinct matched old keys need temporary reference
room; their counts and physical rich geometry are retained by this execution. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerNextProbeParameters (after : NativeByteHeap) (p : NativeIntegerProbeParameters) (count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) : NativeIntegerProbeParameters :=
  { p with table := result.destination, tableBits := result.state.array.tableBits, counts := nativeIntegerAddCurrentCounts p count outcome, hash := pythonLongHash (nativeLongDecodedValue after p.queryPointer) }

theorem nativeIntegerStoredAdd_current_common_fields (allocations : List NativeWordBuffer) (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (before : NativeIntegerProbeCommonFields allocations heap p)
    (thread : NativeThreadRecursionFields result.allocations after p.layout p.tstate p.interpreter p.depth p.limit)
    (booleans : NativeBooleanSingletonFields result.allocations after p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount) :
    NativeIntegerProbeCommonFields result.allocations after (nativeIntegerNextProbeParameters after p count outcome result) := by
  have tableRead := nativeSetStoredWords_read_table result.allocations result.heap p.dummy (nativeLongDecodedValue after) p.object result.destination result.state post.represented post.storage
  have maskRead := nativeSetStoredWords_read_mask result.allocations result.heap p.dummy (nativeLongDecodedValue after) p.object result.destination result.state post.represented post.storage
  have capacity : result.state.metadata.capacity = nativeIntegerProbeCapacity (nativeIntegerNextProbeParameters after p count outcome result) := by
    rw [post.counts]
    change result.state.array.entries.length = 2 ^ result.state.array.tableBits
    exact post.allocation.1
  rw [capacity] at maskRead
  rw [← post.matching] at tableRead maskRead
  have hashRange := pythonLongHash_signed64 (nativeLongDecodedValue after p.queryPointer)
  exact ⟨hashRange.1, hashRange.2, before.queryNonzero, before.nonUnicode, tableRead, maskRead,
    thread, before.room, before.limitBound, post.queryFields, booleans⟩

theorem nativeIntegerStoredAdd_current_probe_fields (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries)
    (thread : NativeThreadRecursionFields result.allocations after p.layout p.tstate p.interpreter p.depth p.limit)
    (booleans : NativeBooleanSingletonFields result.allocations after p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount)
    (references : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeIntegerCurrentReferenceFields result.allocations after pointer (nativeIntegerAddCurrentCounts p count outcome pointer))
    (types : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeLongFields result.allocations after pointer (p.sizes pointer) (p.digits pointer) ∧
        NativeLongDispatchFields result.allocations after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags)
    (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerAddCurrentFields result.allocations after (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries ∧
      (nativeIntegerNextProbeParameters after p count outcome result).tableBits ≤ 63 := by
  let next := nativeIntegerNextProbeParameters after p count outcome result
  have common : NativeIntegerProbeCommonFields result.allocations after next :=
    nativeIntegerStoredAdd_current_common_fields allocations heap after p scratch count outcome result post fields.common thread booleans
  have represented : NativeSetTableWords (nativeAlignedByteWordHeap after) next.dummy (nativeLongDecodedValue after) next.table result.state.array.entries := by
    rw [post.matching]
    exact post.represented.2.2.2.2.1
  refine ⟨⟨common, post.allocation.1, post.storage.2.1, represented, ?_⟩, ?_⟩
  · intro slot inside value pointer cached active matching different
    have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
      rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
    rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
    · exact (different inserted.2.1).elim
    · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
      have oldFields := fields.keys oldSlot oldInside value pointer cached oldActive
      have currentReference := references slot inside value pointer cached active
      have currentType := types slot inside value pointer cached active
      have distinct : pointer ≠ p.queryPointer := different
      have sameCount : next.counts pointer = p.counts pointer := by
        change nativeIntegerAddCurrentCounts p count outcome pointer = p.counts pointer
        simp only [nativeIntegerAddCurrentCounts, ite_eq_right distinct]
      exact ⟨currentReference.headerOwned, currentReference.countRead,
        by rw [sameCount]; exact oldFields.positive,
        by rw [sameCount]; exact oldFields.bounded,
        currentType.1, currentType.2, oldFields.geometry, oldFields.protectedRanges, oldFields.currentSeparate, oldFields.interpreterSeparate⟩
  · have bits := sourceSetArrayAllocationValid_bits 16 (by decide) result.state.array post.allocation
    change result.state.array.tableBits ≤ 63
    omega

end LNF.Reducible
