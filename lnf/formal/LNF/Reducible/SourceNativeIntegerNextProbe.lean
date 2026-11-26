module

public import LNF.Reducible.SourceNativeIntegerNextProbeFields

public section

/-! Normal returned allocation/metadata/placement derive unused space for a
new SAME-query literal pinned add scan on the actual after heap. No post-room
assumption is needed for that scan; a later query INCREF remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerStoredAdd_normal_next_probe_exists (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch count : Nat) (branch : PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (some branch) result)
    (fields : NativeIntegerAddCurrentFields result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries)
    (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some branch) result.state cost)
    (countMatch : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array) :
    ∃ answer positions rounds comparisons events,
      NativePinnedIntegerAddProbeRun result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries answer positions rounds comparisons events ∧
      NativeAtomicByteRun result.allocations after events result.allocations after ∧
      events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries positions ∧
      rounds ≤ 13 + result.state.array.entries.length ∧ positions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < result.state.array.entries.length ∧ position + 9 < 2 ^ 64 := by
  have currentValid := nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after p scratch count branch result post pythonLongHash malloc state cost source countMatch arrayValid
  have space := currentValid.2.1.2.1
  change pythonSetFilledSlots (result.state.array.entries.map sourceSetProbeSlot) < result.state.array.entries.length at space
  have bits := sourceSetArrayAllocationValid_bits 16 (by decide) result.state.array currentValid.1
  exact nativePinnedIntegerAddProbeRun_exists result.allocations post.allocationsValid after post.byteValid
    (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries fields (by change result.state.array.tableBits ≤ 63; omega) space

end LNF.Reducible
