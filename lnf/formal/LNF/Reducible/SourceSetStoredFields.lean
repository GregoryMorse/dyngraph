module

public import LNF.Reducible.SourceSetMutationHistory

public section

/-! Explicit stored C fields (mask+1, used, fill) alongside the SAME array.
Guards/minima read stored fields and writes increment/decrement those fields;
they never regenerate the counters by traversing the array. The array-only
kernel is a proved projection under the prefix count invariant. Concrete
heap/ABI/hash/equality/refcount realization remains a separate obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SourceSetStoredState (V : Type u) where
  array : SourceSetArrayState V
  metadata : PythonSetMetadata

@[expose] def sourceSetStoredBirth : SourceSetStoredState V := ⟨sourceSetArrayBirth, ⟨8, 0, 0⟩⟩

@[expose] def SourceSetStoredMatches (state : SourceSetStoredState V) : Prop :=
  state.metadata = sourceSetProbeMetadata state.array.entries

@[expose] def SourceSetStoredGuard (state : SourceSetStoredState V) : Prop :=
  ((state.metadata.filled + 1) * 5) % 2 ^ 64 < ((state.metadata.capacity - 1) * 3) % 2 ^ 64

@[expose] def sourceSetStoredMinimum (state : SourceSetStoredState V) : Nat := pythonSetAddMinimum (state.metadata.used + 1)

@[expose] def sourceSetStoredAdded (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (position : Nat) : SourceSetStoredState V :=
  ⟨sourceSetCallAdded state.array query identity hash position,
    ⟨state.metadata.capacity, state.metadata.used + 1, state.metadata.filled + 1⟩⟩

@[expose] def sourceSetStoredDiscarded (state : SourceSetStoredState V) (position : Nat) : SourceSetStoredState V :=
  ⟨sourceSetCallDiscarded state.array position, { state.metadata with used := state.metadata.used - 1 }⟩

@[expose] def sourceSetStoredResized (state : SourceSetStoredState V) (entries : List (PythonSetProbeEntry V)) : SourceSetStoredState V :=
  ⟨sourceSetArrayResizeState (sourceSetStoredMinimum state) entries,
    ⟨(pythonSetAllocationSize (sourceSetStoredMinimum state)).1, state.metadata.used + 1, state.metadata.used + 1⟩⟩

omit [DecidableEq V] in
theorem sourceSetStoredMatches_birth : SourceSetStoredMatches (sourceSetStoredBirth (V := V)) := by
  change ⟨8, 0, 0⟩ = sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V))
  exact (sourceSetProbeMetadata_blank 8).symm

omit [DecidableEq V] in
theorem sourceSetStoredMatches_guard (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state) :
    SourceSetStoredGuard state ↔ SourceSetProbeAddWordGuard state.array.entries := by
  unfold SourceSetStoredGuard
  rw [countMatch]
  rfl

omit [DecidableEq V] in
theorem sourceSetStoredMatches_minimum (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state) :
    sourceSetStoredMinimum state = sourceSetCallMinimum state.array := by
  unfold sourceSetStoredMinimum
  rw [countMatch]
  rfl

inductive SourceSetStoredCallRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) :
    Bool → SourceSetStoredState V → Option PythonSetMutationBranch → SourceSetStoredState V → SourceSetCallCost → Prop where
  | addExisting {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity true state (some .addExisting) state ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | addStay {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      SourceSetStoredGuard state →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity true state (some .addUnused)
        (sourceSetStoredAdded state query identity (hash query) position) ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | addResize {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat}
      {entries : List (PythonSetProbeEntry V)} {scans slots rehashRounds : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      ¬ SourceSetStoredGuard state →
      ((pythonSetAllocationSize (sourceSetStoredMinimum state)).1 = 8 ∨
        ∃ address, pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize (sourceSetStoredMinimum state)).1 = some address) →
      SourceSetResizeRun (sourceSetStoredMinimum state) state.array.embedded hashWord
        (sourceSetProbeWrite state.array.entries position (.active query identity (hash query))) entries scans slots rehashRounds →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity true state (some .addUnused)
        (sourceSetStoredResized state entries) ⟨positions, rounds, comparisons, scans, slots, rehashRounds⟩
  | addMemoryError {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      ¬ SourceSetStoredGuard state → (pythonSetAllocationSize (sourceSetStoredMinimum state)).1 ≠ 8 →
      pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize (sourceSetStoredMinimum state)).1 = none →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity true state none
        (sourceSetStoredAdded state query identity (hash query) position) ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | discardMissing {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity false state (some .discardMissing) state ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | discardFound {state : SourceSetStoredState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
        (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons →
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity false state (some .discardFound)
        (sourceSetStoredDiscarded state position) ⟨positions, rounds, comparisons, 0, 0, 0⟩

theorem sourceSetStoredCallRun_project (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetStoredState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost)
    (countMatch : SourceSetStoredMatches state) :
    SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state.array outcome result.array cost := by
  cases run with
  | addExisting lookup => exact .addExisting lookup
  | discardMissing lookup => exact .discardMissing lookup
  | addStay lookup stay => exact .addStay lookup ((sourceSetStoredMatches_guard _ countMatch).mp stay)
  | discardFound lookup => exact .discardFound lookup
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have minimum := sourceSetStoredMatches_minimum state countMatch
    rw [minimum] at returned resize
    have projected := SourceSetMutationCallRun.addResize lookup
      (fun stay => grow ((sourceSetStoredMatches_guard state countMatch).mpr stay)) returned resize
    simpa only [sourceSetStoredResized, minimum] using projected
  | @addMemoryError state position positions rounds comparisons lookup grow large failed =>
    have minimum := sourceSetStoredMatches_minimum state countMatch
    rw [minimum] at large failed
    exact .addMemoryError lookup (fun stay => grow ((sourceSetStoredMatches_guard state countMatch).mpr stay)) large failed

theorem sourceSetStoredCallRun_matches (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetStoredState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost)
    (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) : SourceSetStoredMatches result := by
  cases run with
  | addExisting lookup | discardMissing lookup => exact countMatch
  | @addStay state position positions rounds comparisons lookup stay
  | @addMemoryError state position positions rounds comparisons lookup grow large failed =>
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup
    have empty := sourceSetProbeRun_unused state.array.entries state.array.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
    have counts := sourceSetProbeWrite_add_counts state.array.entries position inside empty query identity (hash query)
    change (⟨state.metadata.capacity, state.metadata.used + 1, state.metadata.filled + 1⟩ : PythonSetMetadata) = _
    rw [countMatch]
    exact counts.symm
  | @discardFound state position positions rounds comparisons lookup =>
    have raw := SourceSetMutationCallRun.discardFound lookup (elementBytes := elementBytes) (malloc := malloc)
    have counts := sourceSetMutationCallRun_metadata elementBytes pointerBytes hash hashWord malloc query identity raw allocation metadata
    change { state.metadata with used := state.metadata.used - 1 } = _
    rw [countMatch]
    exact counts.symm
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have inside := sourceSetProbeRun_answer_inside state.array.entries state.array.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup
    have empty := sourceSetProbeRun_unused state.array.entries state.array.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
    have written := sourceSetProbeWrite_add_counts state.array.entries position inside empty query identity (hash query)
    have layout : state.array.embedded = true → (sourceSetProbeWrite state.array.entries position (.active query identity (hash query))).length = 8 :=
      fun embedded => (sourceSetProbeWrite_length _ _ _).trans (allocation.2.1 embedded)
    have counts := sourceSetResizeRun_metadata _ _ hashWord resize layout
    rw [written] at counts
    change (⟨(pythonSetAllocationSize (sourceSetStoredMinimum state)).1, state.metadata.used + 1, state.metadata.used + 1⟩ : PythonSetMetadata) = _
    rw [countMatch]
    exact counts.symm

theorem sourceSetStoredCallRun_lift (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state)
    {result : SourceSetArrayState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state.array outcome result cost) :
    ∃ storedResult, storedResult.array = result ∧
      SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome storedResult cost := by
  cases run with
  | addExisting lookup => exact ⟨state, rfl, .addExisting lookup⟩
  | discardMissing lookup => exact ⟨state, rfl, .discardMissing lookup⟩
  | addStay lookup stay => exact ⟨_, rfl, .addStay lookup ((sourceSetStoredMatches_guard state countMatch).mpr stay)⟩
  | discardFound lookup => exact ⟨_, rfl, .discardFound lookup⟩
  | addResize lookup grow returned resize =>
    have minimum := sourceSetStoredMatches_minimum state countMatch
    rw [← minimum] at returned resize
    refine ⟨sourceSetStoredResized state _, ?_, .addResize lookup (fun stay => grow ((sourceSetStoredMatches_guard state countMatch).mp stay)) returned resize⟩
    simp only [sourceSetStoredResized, minimum]
  | addMemoryError lookup grow large failed =>
    have minimum := sourceSetStoredMatches_minimum state countMatch
    rw [← minimum] at large failed
    exact ⟨_, rfl, .addMemoryError lookup (fun stay => grow ((sourceSetStoredMatches_guard state countMatch).mp stay)) large failed⟩

theorem sourceSetStoredCallRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (adding : Bool) (state : SourceSetStoredState V)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) :
    ∃ outcome result cost, SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost := by
  obtain ⟨outcome, result, cost, run⟩ := sourceSetMutationCallRun_exists elementBytes pointerBytes hash hashWord word malloc query identity adding state.array allocation metadata
  obtain ⟨storedResult, _, stored⟩ := sourceSetStoredCallRun_lift elementBytes hash hashWord malloc query identity state countMatch run
  exact ⟨outcome, storedResult, cost, stored⟩

theorem sourceSetStoredDiscard_positive (hash : V → Int) (hashWord : Int → Nat) (query : V) (identity : Nat)
    (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state)
    {position : Nat} {positions : List Nat} {rounds comparisons : Nat}
    (lookup : PythonSetProbeRun (sourceSetProbeArray state.array.entries) 64 state.array.tableBits query identity (hash query)
      (pythonSetProbeInitial state.array.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons) :
    0 < state.metadata.used := by
  obtain ⟨key, pointer, active, _⟩ := sourceSetProbeRun_active state.array.entries state.array.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
  have present := (sourceSetProbeKeys_mem state.array.entries key).mpr ⟨position, pointer, hash query, active⟩
  rw [countMatch]
  exact List.length_pos_of_mem present

end LNF.Reducible
