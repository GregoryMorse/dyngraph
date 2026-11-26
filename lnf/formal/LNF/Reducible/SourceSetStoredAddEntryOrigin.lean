module

public import LNF.Reducible.SourceNativeIntegerHashClientFrames
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! Every final active value/pointer/cache triple comes from the inserted
query or an actual old entry, on every supported stored-add outcome. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem sourceSetProbeWrite_active_origin (entries : List (PythonSetProbeEntry Int)) (position : Nat) (inside : position < entries.length)
    (query : Int) (identity : Nat) (hash value : Int) (pointer : Nat) (cached : Int)
    (present : PythonSetProbeEntry.active value pointer cached ∈ sourceSetProbeWrite entries position (.active query identity hash)) :
    (value = query ∧ pointer = identity ∧ cached = hash) ∨
      ∃ slot, slot < entries.length ∧ sourceSetProbeArray entries slot = .active value pointer cached := by
  obtain ⟨slot, slotInside, active⟩ := sourceSetProbeEntry_mem_index _ _ present
  rw [sourceSetProbeWrite_length] at slotInside
  by_cases same : position = slot
  · subst slot
    rw [sourceSetProbeWrite_self _ _ _ inside] at active
    cases active
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [sourceSetProbeWrite_other _ _ _ _ same] at active
    exact Or.inr ⟨slot, slotInside, active⟩

theorem sourceSetStoredAdd_active_origin (hash : Int → Int) (malloc : Nat → Option Nat) (query : Int) (identity : Nat)
    (state result : SourceSetStoredState Int) (outcome : Option PythonSetMutationBranch) (cost : SourceSetCallCost)
    (run : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc query identity true state outcome result cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (value : Int) (pointer : Nat) (cached : Int)
    (present : PythonSetProbeEntry.active value pointer cached ∈ result.array.entries) :
    (value = query ∧ pointer = identity ∧ cached = hash query) ∨
      ∃ slot, slot < state.array.entries.length ∧ sourceSetProbeArray state.array.entries slot = .active value pointer cached := by
  cases run with
  | addExisting lookup => exact Or.inr (sourceSetProbeEntry_mem_index _ _ present)
  | @addStay state position positions rounds comparisons lookup stay
  | @addMemoryError state position positions rounds comparisons lookup grow large failed =>
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (nativeSetHashWord64 (hash query)) lookup
    exact sourceSetProbeWrite_active_origin state.array.entries position inside query identity (hash query) value pointer cached present
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (nativeSetHashWord64 (hash query)) lookup
    have origin := sourceSetResizeRun_active_origin (sourceSetStoredMinimum state) state.array.embedded nativeSetHashWord64 resize value pointer cached present
    exact sourceSetProbeWrite_active_origin state.array.entries position inside query identity (hash query) value pointer cached origin

end LNF.Reducible
