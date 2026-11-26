module

public import LNF.Reducible.SourceSetAllocationState

public section

/-! Compose SAME actual lookup, indexed writes, unsigned resize guard,
primitive allocation response and complete resize into the literal stable-
key add/discard call. Allocation failure retains its real pre-resize key/
count write. Completed metadata projection is derived, never supplied.
Hash/equality/type/heap/refcount/vendor realization remains an API boundary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SourceSetCallCost where
  lookupPositions : List Nat
  lookupRounds : Nat
  equalityCalls : Nat
  resizeScans : Nat
  resizeSlots : Nat
  resizeRounds : Nat

@[expose] def sourceSetCallAdded (state : SourceSetArrayState V) (query : V) (identity : Nat) (hash : Int) (position : Nat) : SourceSetArrayState V :=
  sourceSetArrayWriteState state (sourceSetProbeWrite state.entries position (.active query identity hash))

@[expose] def sourceSetCallDiscarded (state : SourceSetArrayState V) (position : Nat) : SourceSetArrayState V :=
  sourceSetArrayWriteState state (sourceSetProbeWrite state.entries position .dummy)

@[expose] def sourceSetCallMinimum (state : SourceSetArrayState V) : Nat :=
  pythonSetAddMinimum ((sourceSetProbeMetadata state.entries).used + 1)

inductive SourceSetMutationCallRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) :
    Bool → SourceSetArrayState V → Option PythonSetMutationBranch → SourceSetArrayState V → SourceSetCallCost → Prop where
  | addExisting {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity true state (some .addExisting) state ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | addStay {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      SourceSetProbeAddWordGuard state.entries →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity true state (some .addUnused)
        (sourceSetCallAdded state query identity (hash query) position) ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | addResize {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat}
      {entries : List (PythonSetProbeEntry V)} {scans slots rehashRounds : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      ¬ SourceSetProbeAddWordGuard state.entries →
      ((pythonSetAllocationSize (sourceSetCallMinimum state)).1 = 8 ∨
        ∃ address, pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize (sourceSetCallMinimum state)).1 = some address) →
      SourceSetResizeRun (sourceSetCallMinimum state) state.embedded hashWord
        (sourceSetProbeWrite state.entries position (.active query identity (hash query))) entries scans slots rehashRounds →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity true state (some .addUnused)
        (sourceSetArrayResizeState (sourceSetCallMinimum state) entries) ⟨positions, rounds, comparisons, scans, slots, rehashRounds⟩
  | addMemoryError {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      ¬ SourceSetProbeAddWordGuard state.entries →
      (pythonSetAllocationSize (sourceSetCallMinimum state)).1 ≠ 8 →
      pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize (sourceSetCallMinimum state)).1 = none →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity true state none
        (sourceSetCallAdded state query identity (hash query) position) ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | discardMissing {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, false) positions rounds comparisons →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity false state (some .discardMissing) state ⟨positions, rounds, comparisons, 0, 0, 0⟩
  | discardFound {state : SourceSetArrayState V} {position : Nat} {positions : List Nat} {rounds comparisons : Nat} :
      PythonSetProbeRun (sourceSetProbeArray state.entries) 64 state.tableBits query identity (hash query)
        (pythonSetProbeInitial state.tableBits (hashWord (hash query))) (position, true) positions rounds comparisons →
      SourceSetMutationCallRun elementBytes hash hashWord malloc query identity false state (some .discardFound)
        (sourceSetCallDiscarded state position) ⟨positions, rounds, comparisons, 0, 0, 0⟩

theorem sourceSetMutationCallRun_metadata (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    sourceSetProbeMetadata result.entries = pythonSetMetadataStep (sourceSetProbeMetadata state.entries) branch := by
  cases run with
  | addExisting lookup | discardMissing lookup => rfl
  | @addStay state position positions rounds comparisons lookup stay =>
    have guard := (sourceSetArrayAllocationValid_guard elementBytes pointerBytes state allocation metadata).mp stay
    have update := sourceSetProbeAddSlots_no_resize state.entries state.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup rfl guard
    simpa only [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false, sourceSetCallAdded, sourceSetArrayWriteState] using update
  | @discardFound state position positions rounds comparisons lookup =>
    have update := sourceSetProbeDiscardSlots_found state.entries state.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup rfl
    simpa only [sourceSetProbeDiscardSlots, ite_true, sourceSetCallDiscarded, sourceSetArrayWriteState] using update
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have notStay : ¬ ((sourceSetProbeMetadata state.entries).filled + 1) * 5 < (state.entries.length - 1) * 3 :=
      fun stay => grow ((sourceSetArrayAllocationValid_guard elementBytes pointerBytes state allocation metadata).mpr stay)
    have inside := sourceSetProbeRun_answer_inside state.entries state.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup
    have empty := sourceSetProbeRun_unused state.entries state.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
    have written := sourceSetProbeWrite_add_counts state.entries position inside empty query identity (hash query)
    have layout : state.embedded = true → (sourceSetProbeWrite state.entries position (.active query identity (hash query))).length = 8 :=
      fun embedded => (sourceSetProbeWrite_length _ _ _).trans (allocation.2.1 embedded)
    have resized := sourceSetResizeRun_metadata (sourceSetCallMinimum state) state.embedded hashWord resize layout
    rw [written] at resized
    change sourceSetProbeMetadata entries = _
    have guard : ¬ ((sourceSetProbeMetadata state.entries).filled + 1) * 5 < ((sourceSetProbeMetadata state.entries).capacity - 1) * 3 := notStay
    rw [pythonSetMetadataStep, ite_eq_right guard]
    exact resized

theorem sourceSetMutationCallRun_allocation (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state) : SourceSetArrayAllocationValid elementBytes result := by
  cases run with
  | addExisting lookup | discardMissing lookup => exact allocation
  | addStay lookup stay | discardFound lookup =>
    exact sourceSetArrayAllocationValid_write elementBytes _ allocation _ (sourceSetProbeWrite_length _ _ _)
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have written := sourceSetArrayAllocationValid_write elementBytes state allocation
      (sourceSetProbeWrite state.entries position (.active query identity (hash query))) (sourceSetProbeWrite_length _ _ _)
    exact sourceSetArrayAllocationValid_resize elementBytes pointerBytes malloc hashWord _ written _ resize returned

theorem sourceSetMutationCallRun_metadata_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) : PythonSetMetadataValid (sourceSetProbeMetadata result.entries) := by
  rw [sourceSetMutationCallRun_metadata elementBytes pointerBytes hash hashWord malloc query identity run allocation metadata]
  exact pythonSetMetadataStep_valid _ branch metadata

theorem sourceSetMutationCallRun_error_write (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetArrayState V} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state none result cost)
    (capacity : state.entries.length = 2 ^ state.tableBits) :
    adding = true ∧ result.entries.length = state.entries.length ∧
      sourceSetProbeMetadata result.entries =
        ⟨state.entries.length, (sourceSetProbeMetadata state.entries).used + 1, (sourceSetProbeMetadata state.entries).filled + 1⟩ := by
  cases run with
  | @addMemoryError state position positions rounds comparisons lookup grow large failed =>
    have inside := sourceSetProbeRun_answer_inside state.entries state.tableBits capacity query identity (hash query) (hashWord (hash query)) lookup
    have empty := sourceSetProbeRun_unused state.entries state.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
    exact ⟨rfl, sourceSetProbeWrite_length _ _ _, sourceSetProbeWrite_add_counts state.entries position inside empty query identity (hash query)⟩

theorem sourceSetMutationCallRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ hash, hashWord hash < 2 ^ 64)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (adding : Bool) (state : SourceSetArrayState V)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    ∃ outcome result cost, SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost := by
  have bits := sourceSetArrayAllocationValid_bits elementBytes pointerBytes state allocation
  obtain ⟨answer, positions, rounds, comparisons, lookup, _⟩ := sourceSetProbeArray_lookup_exists state.entries state.tableBits (by omega)
    allocation.1 metadata.2.1 query identity (hash query) (hashWord (hash query)) (word (hash query))
  rcases answer with ⟨position, found⟩
  cases adding with
  | false =>
    cases found with
    | false => exact ⟨some .discardMissing, state, _, .discardMissing lookup⟩
    | true => exact ⟨some .discardFound, _, _, .discardFound lookup⟩
  | true =>
    cases found with
    | true => exact ⟨some .addExisting, state, _, .addExisting lookup⟩
    | false =>
      by_cases stay : SourceSetProbeAddWordGuard state.entries
      · exact ⟨some .addUnused, _, _, .addStay lookup stay⟩
      · have signed := sourceSetArrayAllocationValid_add_minimum elementBytes pointerBytes state allocation metadata
        have inside := sourceSetProbeRun_answer_inside state.entries state.tableBits allocation.1 query identity (hash query) (hashWord (hash query)) lookup
        have empty := sourceSetProbeRun_unused state.entries state.tableBits query identity (hash query) (hashWord (hash query)) lookup rfl
        have written := sourceSetProbeWrite_add_counts state.entries position inside empty query identity (hash query)
        have request : (sourceSetProbeMetadata (sourceSetProbeWrite state.entries position (.active query identity (hash query)))).used ≤ sourceSetCallMinimum state := by
          rw [written]
          exact (pythonSetAddMinimum_bounds _).1
        by_cases small : (pythonSetAllocationSize (sourceSetCallMinimum state)).1 = 8
        · obtain ⟨entries, scans, slots, rehashRounds, resize⟩ := sourceSetResizeRun_exists _ signed state.embedded hashWord word _ request
          exact ⟨some .addUnused, _, _, .addResize lookup stay (Or.inl small) resize⟩
        · cases returned : pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize (sourceSetCallMinimum state)).1 with
          | none => exact ⟨none, _, _, .addMemoryError lookup stay small returned⟩
          | some address =>
            obtain ⟨entries, scans, slots, rehashRounds, resize⟩ := sourceSetResizeRun_exists _ signed state.embedded hashWord word _ request
            exact ⟨some .addUnused, _, _, .addResize lookup stay (Or.inr ⟨address, returned⟩) resize⟩

theorem sourceSetMutationCallRun_invariant (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (objectValue : Nat → V) (object : objectValue identity = query)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (invariant : SourceSetProbeInvariant state.entries state.tableBits hash hashWord objectValue) :
    SourceSetProbeInvariant result.entries result.tableBits hash hashWord objectValue := by
  cases run with
  | addExisting lookup | discardMissing lookup => exact invariant
  | @addStay state position positions rounds comparisons lookup stay =>
    have updated := sourceSetProbeAddSlots_invariant state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup
    simpa only [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false, sourceSetCallAdded, sourceSetArrayWriteState] using updated
  | @discardFound state position positions rounds comparisons lookup =>
    have updated := sourceSetProbeDiscardSlots_invariant state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity lookup
    simpa only [sourceSetProbeDiscardSlots, ite_true, sourceSetCallDiscarded, sourceSetArrayWriteState] using updated
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have updated := sourceSetProbeAddSlots_invariant state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup
    simp only [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false] at updated
    have layout : state.embedded = true → (sourceSetProbeWrite state.entries position (.active query identity (hash query))).length = 8 :=
      fun embedded => (sourceSetProbeWrite_length _ _ _).trans (allocation.2.1 embedded)
    exact sourceSetResizeRun_invariant _ state.embedded hashWord resize state.tableBits
      ((sourceSetProbeWrite_length _ _ _).trans allocation.1) layout hash objectValue updated

theorem sourceSetMutationCallRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    (objectValue : Nat → V) (object : objectValue identity = query)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (valid : SourceSetArrayValid elementBytes hash hashWord objectValue state) :
    SourceSetArrayValid elementBytes hash hashWord objectValue result :=
  ⟨sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord malloc query identity run valid.1,
    sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord malloc query identity run valid.1 valid.2.1,
    sourceSetMutationCallRun_invariant elementBytes hash hashWord malloc query identity objectValue object run valid.1 valid.2.2⟩

theorem sourceSetMutationCallRun_lookup_cost (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ hash, hashWord hash < 2 ^ 64)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {adding : Bool} {state result : SourceSetArrayState V} {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state outcome result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    cost.lookupRounds ≤ 13 + state.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧
      ∀ position, position ∈ cost.lookupPositions → position < state.entries.length ∧ position + 9 < 2 ^ 64 := by
  have bits := sourceSetArrayAllocationValid_bits elementBytes pointerBytes state allocation
  cases run <;> rename_i lookup
  all_goals
    first
    | assumption
    | apply sourceSetProbeArray_lookup_bounded state.entries state.tableBits (by omega) allocation.1 metadata.2.1 query identity (hash query) (hashWord (hash query)) (word (hash query))
      assumption

end LNF.Reducible
