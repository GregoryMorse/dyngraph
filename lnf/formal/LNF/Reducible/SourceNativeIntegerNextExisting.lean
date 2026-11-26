module

public import LNF.Reducible.SourceNativeIntegerQueryCurrentProfile

public section

/-! The normal first add's actual current invariant and membership force the
next SAME-query call to find an existing key. Query INCREF/probe/DECREF derive
the whole current heap restoration. Future query room follows conditionally
from two initial increments of numeric room, not an invented after bound. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerStoredAdd_next_existing_exists (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch count : Nat) (branch : PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (some branch) result)
    (fields : NativeIntegerAddCurrentFields result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries)
    (geometry : NativeIntegerAddQueryGeometry (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries)
    (integers : ∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
      NativeLongFields result.allocations after pointer (p.sizes pointer) (p.digits pointer))
    (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some branch) result.state cost)
    (countMatch : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (positive : 0 < count) (room : count + 2 < 2 ^ 63) :
    ∃ index positions rounds comparisons events suffix,
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries
        (nativePinnedIntegerStoredAddQueryCount count (some branch)) (index, true) positions rounds comparisons events ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue after p.queryPointer) p.queryPointer true
        result.state (some .addExisting) result.state ⟨positions, rounds, comparisons, 0, 0, 0⟩ ∧
      NativeByteCountRun result.allocations
        (nativeIntegerAddHeldHeap after (nativeIntegerNextProbeParameters after p count (some branch) result) (nativePinnedIntegerStoredAddQueryCount count (some branch)))
        p.queryPointer 8 false (nativePinnedIntegerStoredAddQueryCount count (some branch) + 1) after suffix ∧
      NativeAtomicByteRun result.allocations after (events ++ suffix.map nativeAtomicScalarEvent) result.allocations after ∧
      (events ++ suffix.map nativeAtomicScalarEvent).length ≤ 5 + rounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after p count (some branch) result) result.state.array.entries positions ∧
      rounds ≤ 13 + result.state.array.entries.length ∧ positions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ comparisons ≤ positions.length := by
  let next := nativeIntegerNextProbeParameters after p count (some branch) result
  let currentCount := nativePinnedIntegerStoredAddQueryCount count (some branch)
  have initialBound : count + 1 < 2 ^ 63 := by omega
  have currentPositive := (nativePinnedIntegerStoredAddQueryCount_bounds count positive initialBound (some branch)).1
  have countUpper : currentCount ≤ count + 1 := by
    cases branch <;> simp [currentCount, nativePinnedIntegerStoredAddQueryCount]
  have currentRoom : currentCount + 1 < 2 ^ 63 := by omega
  have currentValid := nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after p scratch count branch result post pythonLongHash malloc state cost source countMatch arrayValid
  have space := currentValid.2.1.2.1
  change pythonSetFilledSlots (result.state.array.entries.map sourceSetProbeSlot) < result.state.array.entries.length at space
  have bits := sourceSetArrayAllocationValid_bits 16 (by decide) result.state.array currentValid.1
  have queryRead : NativeOwnedWordRead result.allocations (nativeAlignedByteWordHeap after) (nativeReferenceCountBuffer next.queryPointer) 0 currentCount :=
    ⟨post.queryOwned, by change 0 < 1; decide,
      by change nativeAlignedByteWordHeap after p.queryPointer = some (nativePinnedIntegerStoredAddQueryCount count (some branch)); exact post.queryCount⟩
  obtain ⟨answer, positions, rounds, comparisons, events, probe, packet, payloadBound, roundBound, positionBound, compareBound⟩ :=
    nativeIntegerAddQueryProbeRun_current_exists result.allocations post.allocationsValid after post.byteValid next result.state.array.entries fields geometry
      (by change result.state.array.tableBits ≤ 63; omega) space currentCount queryRead currentPositive currentRoom integers
  have logical := nativeIntegerAddQueryProbeRun_spec result.allocations after next result.state.array.entries currentCount fields.common.queryFields probe
  have storedLookup : PythonSetProbeRun (sourceSetProbeArray result.state.array.entries) 64 result.state.array.tableBits
      (nativeLongDecodedValue after p.queryPointer) p.queryPointer (pythonLongHash (nativeLongDecodedValue after p.queryPointer))
      (pythonSetProbeInitial result.state.array.tableBits (nativeSetHashWord64 (pythonLongHash (nativeLongDecodedValue after p.queryPointer)))) answer positions rounds comparisons := by
    rw [nativeSetHashWord64_valid _ (pythonLongHash_signed64 (nativeLongDecodedValue after p.queryPointer)).1]
    exact logical
  have membership := nativePinnedIntegerStoredAdd_source_membership heap p pythonLongHash malloc state result.state (some branch) cost source countMatch arrayValid.1 arrayValid.2.2
  have present : nativeLongDecodedValue after p.queryPointer ∈ sourceSetProbeKeys result.state.array.entries := by
    rw [post.queryValue]
    exact (membership _).mpr (Or.inl rfl)
  have found := (sourceSetProbeRun_agrees result.state.array.entries result.state.array.tableBits pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after)
    currentValid.2.2.1 currentValid.2.2.2.1 (nativeLongDecodedValue after p.queryPointer) p.queryPointer rfl storedLookup).mpr present
  rcases answer with ⟨index, flag⟩
  change flag = true at found
  subst flag
  obtain ⟨suffix, release, restored, packetBound⟩ := nativeIntegerAddQueryProbeRun_existing_return result.allocations post.allocationsValid after post.byteValid next
    result.state.array.entries currentCount probe rfl
  exact ⟨index, positions, rounds, comparisons, events, suffix, probe, .addExisting storedLookup, release, restored, packetBound, roundBound, positionBound, compareBound⟩

end LNF.Reducible
