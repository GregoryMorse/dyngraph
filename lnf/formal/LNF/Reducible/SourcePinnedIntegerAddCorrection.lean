module

public import LNF.Reducible.SourceNativeIntegerAddQueryTerminal
public import LNF.Reducible.SourceNativeIntegerAddTarget

public section

/-! Kernel witnesses distinguish the preserved freeslot/extra-read variant
from the freshly checked pinned CPython3.9.25 add control. These refute the
previous source attribution, not the validity of the older variant kernels.
No manuscript/prototype, checker, resource guard or prior proof is changed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

def nativePinnedAddDummyWitnessEntries : List (PythonSetProbeEntry Int) := .dummy :: List.replicate 7 .empty

theorem nativePinnedAddDummyWitness_lookup :
    PythonSetProbeRun (sourceSetProbeArray nativePinnedAddDummyWitnessEntries) 64 3 (0 : Int) 4096 0 (pythonSetProbeInitial 3 0) (1, false) [0, 1] 2 0 := by
  refine PythonSetProbeRun.next (table := sourceSetProbeArray nativePinnedAddDummyWitnessEntries) (wordBits := 64) (tableBits := 3)
    (query := (0 : Int)) (identity := 4096) (hash := 0) (state := pythonSetProbeInitial 3 0) (answer := (1, false)) (positions := [1]) (rounds := 1) (comparisons := 0) (by decide) ?_
  exact PythonSetProbeRun.found (table := sourceSetProbeArray nativePinnedAddDummyWitnessEntries) (wordBits := 64) (tableBits := 3)
    (query := (0 : Int)) (identity := 4096) (hash := 0) (state := pythonSetProbeAdvance 64 3 (pythonSetProbeInitial 3 0)) (answer := (1, false)) (by decide)

theorem nativePinnedAddDummyWitness_targets :
    nativePinnedAddDummyWitnessEntries.length = 8 ∧
      nativeIntegerAddFreeSlots nativePinnedAddDummyWitnessEntries [0, 1] none = some 0 ∧
      nativeIntegerAddTarget (1, false) (some 0) = 0 ∧ (1 : Nat) ≠ 0 := by decide

theorem nativePinnedAddDummyWitness_metadata :
    (sourceSetProbeMetadata (sourceSetProbeAddSlots nativePinnedAddDummyWitnessEntries (0 : Int) 4096 0 (1, false))).filled = 2 ∧
      (sourceSetProbeMetadata (nativeIntegerAddSlots nativePinnedAddDummyWitnessEntries (0 : Int) 4096 0 (1, false) (some 0))).filled = 1 := by decide

theorem nativePinnedAddDummyWitness_read_counts (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (common : NativeIntegerProbeCommonFields allocations heap p) (index : Nat)
    (hashRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer p.table (nativeIntegerProbeCapacity p)) (2 * index + 1) (2 ^ 64 - 1)) :
    ∃ pinnedEvents variantEvents,
      NativePinnedIntegerAddEntryRun allocations heap p index .dummy none 0 pinnedEvents ∧
      NativeIntegerAddEntryRun allocations heap p index .dummy none 0 variantEvents ∧ pinnedEvents.length = 2 ∧ variantEvents.length = 3 := by
  have different := nativeIntegerProbeHashWord_not_dummy allocations heap p common
  have gate := NativeSetProbeEntryGateRun.missNonzero (2 ^ 64 - 1) (by decide) (Ne.symm different) hashRead
  have actual := NativePinnedIntegerAddEntryRun.dummy gate
  have variant := NativeIntegerAddEntryRun.dummy gate hashRead
  exact ⟨_, _, actual, variant, by simp, by simp⟩

end LNF.Reducible
