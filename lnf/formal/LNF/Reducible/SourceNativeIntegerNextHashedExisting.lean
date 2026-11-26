module

public import LNF.Reducible.SourceNativeIntegerNextExisting

public section

/-! Current query type/hash fields construct the actual second hash provider
before the SAME acquired-query existing-key packet. Its whole heap and owner
list return unchanged; provider digit reads remain in the literal packet bound. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerStoredAdd_next_hashed_existing_exists (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch count : Nat) (branch : PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (some branch) result)
    (fields : NativeIntegerAddCurrentFields result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries)
    (geometry : NativeIntegerAddQueryGeometry (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries)
    (integers : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeLongFields result.allocations after pointer (p.sizes pointer) (p.digits pointer))
    (longHashSymbol : Nat) (dispatch : NativeLongHashDispatchFields result.allocations after p.queryPointer p.intType longHashSymbol)
    (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some branch) result.state cost)
    (countMatch : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (positive : 0 < count) (room : count + 2 < 2 ^ 63) :
    ∃ index positions rounds comparisons events suffix hashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) longHashSymbol
        (nativeIntegerNextProbeParameters after p count (some branch) result).hash hashEvents ∧
      NativeOwnedByteRun result.allocations hashEvents after after ∧
      hashEvents.length = 4 + pythonLongHashReadCount (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      hashEvents.length ≤ 7 + (p.sizes p.queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries
        (nativePinnedIntegerStoredAddQueryCount count (some branch)) (index, true) positions rounds comparisons events ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue after p.queryPointer) p.queryPointer true
        result.state (some .addExisting) result.state ⟨positions, rounds, comparisons, 0, 0, 0⟩ ∧
      NativeByteCountRun result.allocations
        (nativeIntegerAddHeldHeap after (nativeIntegerNextProbeParameters after p count (some branch) result) (nativePinnedIntegerStoredAddQueryCount count (some branch)))
        p.queryPointer 8 false (nativePinnedIntegerStoredAddQueryCount count (some branch) + 1) after suffix ∧
      NativeAtomicByteRun result.allocations after (hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent)) result.allocations after ∧
      (hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent)).length ≤ 12 + (p.sizes p.queryPointer).natAbs + rounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries positions ∧
      rounds ≤ 13 + result.state.array.entries.length ∧ positions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ comparisons ≤ positions.length := by
  obtain ⟨index, positions, rounds, comparisons, events, suffix, probe, sourceAgain, release, packet, packetBound, roundBound, positionBound, compareBound⟩ :=
    nativeIntegerStoredAdd_next_existing_exists heap after p state scratch count branch result post fields geometry integers malloc cost source countMatch arrayValid positive room
  obtain ⟨hashEvents, provider, hashPacket, hashExact, hashBound, signed, notError⟩ := nativeIntegerHashProviderRun_exists result.allocations after
    (nativeIntegerNextProbeParameters after p count (some branch) result) longHashSymbol dispatch fields.common.nonUnicode fields.common.queryFields
  change hashEvents.length ≤ 7 + (p.sizes p.queryPointer).natAbs at hashBound
  exact ⟨index, positions, rounds, comparisons, events, suffix, hashEvents, provider, hashPacket, hashExact, hashBound, probe, sourceAgain, release,
    nativeAtomicByteRun_append (nativeOwnedByteRun_atomic result.allocations hashPacket) packet,
    by simp only [List.length_append, List.length_map] at packetBound ⊢; omega,
    roundBound, positionBound, compareBound⟩

end LNF.Reducible
