module
public import StandaloneValidHeaderFMMMarkedObservationPeeling

@[expose] public section

/-! Actual m3 sparse writes preserve unique keys and positive stored weights.
These structural facts supply native written-cell positivity in cache induction. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderFMMMarkedStored (table : StandaloneValidHeaderFMMMarkedTable) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ entry ∈ table, 0 < entry.2

public theorem fmm_marked_fold_invariant {A B : Type} (property : B → Prop)
    (step : B → A → B) (indices : List A) (initial : B) (valid : property initial)
    (preserves : ∀ item ∈ indices, ∀ current, property current → property (step current item)) :
    property (indices.foldl step initial) := by
  induction indices generalizing initial with
  | nil => exact valid
  | cons head tail ih =>
    exact ih (step initial head) (preserves head List.mem_cons_self initial valid)
      (fun item member => preserves item (List.mem_cons_of_mem head member))

theorem standalone_valid_header_fmm_marked_insert_unique (added : StandaloneValidHeaderFMMMarkedKey × Int)
    (table : StandaloneValidHeaderFMMMarkedTable) (unique : (table.map Prod.fst).Nodup) :
    ((weightedTableInsert added table).map Prod.fst).Nodup := by
  induction table with
  | nil => simp only [weightedTableInsert, List.map_cons, List.map_nil, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
  | cons head tail ih =>
    have old := List.nodup_cons.mp unique
    by_cases same : head.1 = added.1
    · rw [weightedTableInsert, ite_eq_left same]
      exact unique
    · rw [weightedTableInsert, ite_eq_right same]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
        have keys := weighted_table_insert_preserves_key_property added tail (fun key => key ≠ head.1)
          (Ne.symm same) (fun previous inside different => old.1
            (List.mem_map.mpr ⟨previous, inside, different⟩))
        exact keys entry present equal
      · exact ih old.2

theorem standalone_valid_header_fmm_marked_add_stored (key : StandaloneValidHeaderFMMMarkedKey)
    (weight : Int) (nonnegative : 0 ≤ weight) (table : StandaloneValidHeaderFMMMarkedTable)
    (stored : StandaloneValidHeaderFMMMarkedStored table) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedAdd key weight table) := by
  by_cases zero : weight = 0
  · simp only [standaloneValidHeaderFMMMarkedAdd, ite_eq_left zero]
    exact stored
  · rw [standaloneValidHeaderFMMMarkedAdd, ite_eq_right zero]
    constructor
    · exact standalone_valid_header_fmm_marked_insert_unique (key, weight) table stored.1
    · have positive : 0 < weight := by omega
      induction table with
      | nil =>
        intro entry member
        have same := List.mem_singleton.mp member
        subst entry
        exact positive
      | cons head tail ih =>
        have before := stored.2 head List.mem_cons_self
        have rest : StandaloneValidHeaderFMMMarkedStored tail :=
          ⟨(List.nodup_cons.mp stored.1).2, fun entry member => stored.2 entry (List.mem_cons_of_mem head member)⟩
        by_cases same : head.1 = key
        · rw [weightedTableInsert, ite_eq_left same]
          intro entry member
          rcases List.mem_cons.mp member with equal | old
          · subst entry
            dsimp only
            omega
          · exact rest.2 entry old
        · rw [weightedTableInsert, ite_eq_right same]
          intro entry member
          rcases List.mem_cons.mp member with equal | old
          · subst entry
            exact before
          · exact ih rest entry old

theorem standalone_valid_header_fmm_marked_isolated_rows_stored (n k i : Nat)
    (child : StandaloneEverywhereDAGTable) (positive : ∀ entry ∈ child, 0 < entry.2)
    (table : StandaloneValidHeaderFMMMarkedTable) (stored : StandaloneValidHeaderFMMMarkedStored table) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedIsolatedRows n k i child table) := by
  apply fmm_marked_fold_invariant _ _ child table stored
  intro entry member current valid
  unfold standaloneValidHeaderFMMMarkedIsolatedItem
  apply standalone_valid_header_fmm_marked_add_stored _ _ _ current valid
  have count : 0 ≤ entry.2 := Int.le_of_lt (positive entry member)
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) count)
    (standalone_everywhere_shoot_nonnegative _ _ _)

public theorem fmm_marked_remainder_term_nonnegative (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (positive : 0 < entry.2) (dh ro : Nat) :
    0 ≤ standaloneValidHeaderFMMMarkedRemainderTerm n k i entry dh ro := by
  unfold standaloneValidHeaderFMMMarkedRemainderTerm
  dsimp only
  rw [standalone_valid_header_fmm_marked_shoot_kernel]
  exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.le_of_lt positive))
    (marked_shooting_kernel_nonnegative _ _ _ _ _)

theorem standalone_valid_header_fmm_marked_remainder_rows_stored (n k i : Nat)
    (child table : StandaloneValidHeaderFMMMarkedTable)
    (positive : ∀ entry ∈ child, 0 < entry.2) (stored : StandaloneValidHeaderFMMMarkedStored table) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedRemainderRows n k i child table) := by
  apply fmm_marked_fold_invariant _ _ child table stored
  intro entry member current valid
  unfold standaloneValidHeaderFMMMarkedRemainderItem standaloneValidHeaderFMMMarkedHitUpdates
  apply fmm_marked_fold_invariant _ _ _ current valid
  intro dh _ current valid
  unfold standaloneValidHeaderFMMMarkedOnlyRows
  apply fmm_marked_fold_invariant _ _ _ current valid
  intro ro _ current valid
  exact standalone_valid_header_fmm_marked_add_stored _ _
    (fmm_marked_remainder_term_nonnegative n k i entry (positive entry member) dh ro) current valid

theorem standalone_valid_header_fmm_marked_fresh_stored {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n : Nat)
    (dagStored : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGStored m (dag m state).1 ∧ valid (dag m state).2)
    (markedStored : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedStored (marked m state).1 ∧ valid (marked m state).2)
    (state : S) (stateValid : valid state) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedFresh dag marked n state).1 ∧
      valid (standaloneValidHeaderFMMMarkedFresh dag marked n state).2 := by
  let property := fun current : StandaloneValidHeaderFMMMarkedTable × S =>
    StandaloneValidHeaderFMMMarkedStored current.1 ∧ valid current.2
  have step (k i : Nat) (positive : 1 ≤ k) (bounded : k ≤ n)
      (current : StandaloneValidHeaderFMMMarkedTable × S) (currentValid : property current) :
      property (standaloneValidHeaderFMMMarkedStep dag marked n k i current) := by
    have smaller : n - k < n := by omega
    by_cases skip : standaloneValidHeaderFMMMarkedSkip n k i
    · simp only [standaloneValidHeaderFMMMarkedStep, ite_eq_left skip]
      exact currentValid
    · simp only [standaloneValidHeaderFMMMarkedStep, ite_eq_right skip]
      by_cases isolated : 1 ≤ i
      · have child := dagStored (n - k) smaller current.2 currentValid.2
        have rows := standalone_valid_header_fmm_marked_isolated_rows_stored n k i _
          (fun entry member => (child.1.2 entry member).1) current.1 currentValid.1
        simp only [ite_eq_left isolated]
        by_cases remainder : k < n
        · have next := markedStored (n - k) smaller (dag (n - k) current.2).2 child.2
          simp only [ite_eq_left remainder]
          exact ⟨standalone_valid_header_fmm_marked_remainder_rows_stored n k i _ _ next.1.2 rows, next.2⟩
        · simp only [ite_eq_right remainder]
          exact ⟨rows, child.2⟩
      · simp only [ite_eq_right isolated]
        by_cases remainder : k < n
        · have next := markedStored (n - k) smaller current.2 currentValid.2
          simp only [ite_eq_left remainder]
          exact ⟨standalone_valid_header_fmm_marked_remainder_rows_stored n k i _ _ next.1.2 currentValid.1, next.2⟩
        · simp only [ite_eq_right remainder]
          exact currentValid
  by_cases one : n = 1
  · simp only [standaloneValidHeaderFMMMarkedFresh, ite_eq_left one]
    constructor
    · simp [StandaloneValidHeaderFMMMarkedStored]
    · exact stateValid
  · simp only [standaloneValidHeaderFMMMarkedFresh, ite_eq_right one]
    apply fmm_marked_fold_invariant property _ _ ([], state)
      ⟨by simp [StandaloneValidHeaderFMMMarkedStored], stateValid⟩
    intro k member current currentValid
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
    have small := List.mem_range.mp inside
    unfold standaloneValidHeaderFMMMarkedInner
    exact fmm_marked_fold_invariant property _ _ current currentValid
      (fun i _ next nextValid => step (j + 1) i (by omega) (by omega) next nextValid)

theorem standalone_valid_header_fmm_marked_native_lookup (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable)
    (counted : ∀ observe, weightedTableObservation table observe =
      standaloneValidHeaderFMMMarkedCountObservation n observe)
    (key : StandaloneValidHeaderFMMMarkedKey) :
    weightedTableLookup table key = markedDAGSourceSinkTable n key.1 key.2.1 key.2.2.1 key.2.2.2 := by
  rw [weightedTableLookup, counted]
  cases n with
  | zero => simp only [standaloneValidHeaderFMMMarkedCountObservation, marked_dag_source_sink_table_zero,
      Int.zero_mul, int_prefix_sum_constant_zero]
  | succ n =>
    have size : (optionListing (finListing n)).elements.length = n + 1 := by
      rw [option_listing_size, fin_listing_length]
    have moved := standalone_valid_header_fmm_marked_original_observation
      (optionListing (finListing n)) none (fun candidate => if candidate = key then (1 : Int) else 0)
    rw [size] at moved
    rw [moved, marked_dag_source_sink_table_exact]
    simpa only [Prod.ext_iff, MarkedDAGSourceSinkNumber] using
      marked_dag_source_sink_indicator_count (optionListing (finListing n)) none
        key.1 key.2.1 key.2.2.1 key.2.2.2

theorem standalone_valid_header_fmm_marked_dictionary_lookup (table : StandaloneValidHeaderFMMMarkedTable)
    (unique : (table.map Prod.fst).Nodup) (key : StandaloneValidHeaderFMMMarkedKey) :
    weightedTableLookup table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨headKey, weight⟩
    have keys := List.nodup_cons.mp unique
    have later := ih keys.2
    change weight * (if headKey = key then 1 else 0) + weightedTableLookup tail key = _
    by_cases same : key = headKey
    · have absent : weightedTableLookup tail key = 0 := by
        have zero := List.map_congr_left (l := tail) (f := fun entry =>
          entry.2 * (if entry.1 = key then (1 : Int) else 0)) (g := fun _ => (0 : Int))
          (fun entry member => by
            have different : entry.1 ≠ key := by
              intro equal
              exact keys.1 (List.mem_map.mpr ⟨entry, member, equal.trans same⟩)
            rw [ite_eq_right different, Int.mul_zero])
        exact (congrArg List.sum zero).trans (sum_map_zero_integer tail)
      rw [absent]
      simp only [same, ite_true, Int.mul_one, Int.add_zero,
        List.lookup_cons, beq_self_eq_true, Option.getD_some]
    · simp only [ite_eq_right (Ne.symm same), Int.mul_zero, Int.zero_add,
        List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact later

public theorem fmm_marked_lookup_member (table : StandaloneValidHeaderFMMMarkedTable)
    (unique : (table.map Prod.fst).Nodup) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (member : entry ∈ table) : table.lookup entry.1 = some entry.2 := by
  induction table generalizing entry with
  | nil => cases member
  | cons head tail ih =>
    have old := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | inside
    · subst entry
      rcases head with ⟨key, weight⟩
      simp only [List.lookup_cons, beq_self_eq_true]
    · have different : entry.1 ≠ head.1 := by
        intro equal
        exact old.1 (List.mem_map.mpr ⟨entry, inside, equal⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr different]
      exact ih old.2 entry inside

theorem standalone_valid_header_fmm_marked_models_from_count (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (stored : StandaloneValidHeaderFMMMarkedStored table)
    (counted : ∀ observe, weightedTableObservation table observe =
      standaloneValidHeaderFMMMarkedCountObservation n observe) :
    StandaloneValidHeaderFMMMarkedCountModels n table := by
  constructor
  · exact counted
  · intro entry member
    have coefficient := standalone_valid_header_fmm_marked_native_lookup n table counted entry.1
    rw [standalone_valid_header_fmm_marked_dictionary_lookup table stored.1 entry.1,
      fmm_marked_lookup_member table stored.1 entry member, Option.getD_some] at coefficient
    rw [← coefficient]
    exact stored.2 entry member

theorem standalone_valid_header_fmm_marked_dictionary_native (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (stored : StandaloneValidHeaderFMMMarkedStored table)
    (counted : ∀ observe, weightedTableObservation table observe =
      standaloneValidHeaderFMMMarkedCountObservation n observe) (key : StandaloneValidHeaderFMMMarkedKey) :
    (table.lookup key).getD 0 = markedDAGSourceSinkTable n key.1 key.2.1 key.2.2.1 key.2.2.2 := by
  rw [← standalone_valid_header_fmm_marked_dictionary_lookup table stored.1 key]
  exact standalone_valid_header_fmm_marked_native_lookup n table counted key

theorem standalone_valid_header_fmm_marked_fresh_complete_models {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n : Nat)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGStored m (dag m state).1 ∧
        StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedStored (marked m state).1 ∧
        StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (state : S) (stateValid : valid state) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedFresh dag marked n state).1 ∧
      StandaloneValidHeaderFMMMarkedCountModels n (standaloneValidHeaderFMMMarkedFresh dag marked n state).1 ∧
      valid (standaloneValidHeaderFMMMarkedFresh dag marked n state).2 := by
  have support := standalone_valid_header_fmm_marked_fresh_stored valid dag marked n
    (fun m smaller current currentValid =>
      ⟨(dagModel m smaller current currentValid).1, (dagModel m smaller current currentValid).2.2⟩)
    (fun m smaller current currentValid =>
      ⟨(markedModel m smaller current currentValid).1, (markedModel m smaller current currentValid).2.2⟩)
    state stateValid
  have counted := standalone_valid_header_fmm_marked_fresh_count_truth valid dag marked n
    (fun m smaller current currentValid => (dagModel m smaller current currentValid).2)
    (fun m smaller current currentValid => (markedModel m smaller current currentValid).2) state stateValid
  exact ⟨support.1, standalone_valid_header_fmm_marked_models_from_count n _ support.1 counted.1, support.2⟩

end ReducibleFlow.Formal

