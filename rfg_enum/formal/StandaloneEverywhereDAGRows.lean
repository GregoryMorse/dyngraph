module
public import StandaloneEverywhereShoot
public import RefinedShootingBoundaries
public import FiniteWeightedTableSupport
public import FiniteSubsetRealizations

@[expose] public section

/-! Actual _fmm_dagss item updates and the ordered child-dictionary loop.
The literal signed shooting callback, zero guard, two binomial factors,
first-key additive overwrite and new-key insertion are retained. -/
namespace ReducibleFlow.Formal

abbrev StandaloneEverywhereDAGTable := FiniteWeightedTable (Nat × Nat)

def StandaloneEverywhereDAGStored (n : Nat) (table : StandaloneEverywhereDAGTable) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ entry ∈ table,
    0 < entry.2 ∧ entry.1.1 ≤ n ∧ entry.1.2 ≤ n

theorem standalone_everywhere_dag_insert_unique (added : (Nat × Nat) × Int)
    (table : StandaloneEverywhereDAGTable) (unique : (table.map Prod.fst).Nodup) :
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

theorem standalone_everywhere_dag_insert_stored (n : Nat) (added : (Nat × Nat) × Int)
    (table : StandaloneEverywhereDAGTable) (stored : StandaloneEverywhereDAGStored n table)
    (positive : 0 < added.2) (bounds : added.1.1 ≤ n ∧ added.1.2 ≤ n) :
    StandaloneEverywhereDAGStored n (weightedTableInsert added table) := by
  constructor
  · exact standalone_everywhere_dag_insert_unique added table stored.1
  · induction table with
    | nil =>
      intro entry member
      have same := List.mem_singleton.mp member
      subst entry
      exact ⟨positive, bounds⟩
    | cons head tail ih =>
      have before := stored.2 head List.mem_cons_self
      have tailStored : StandaloneEverywhereDAGStored n tail :=
        ⟨(List.nodup_cons.mp stored.1).2,
          fun entry member => stored.2 entry (List.mem_cons.mpr (Or.inr member))⟩
      by_cases same : head.1 = added.1
      · rw [weightedTableInsert, ite_eq_left same]
        intro entry member
        rcases List.mem_cons.mp member with equal | old
        · subst entry
          exact ⟨by dsimp only; omega, before.2⟩
        · exact tailStored.2 entry old
      · rw [weightedTableInsert, ite_eq_right same]
        intro entry member
        rcases List.mem_cons.mp member with equal | later
        · subst entry
          exact before
        · exact ih tailStored entry later

def standaloneEverywhereDAGItem (n k i : Nat) (table : StandaloneEverywhereDAGTable)
    (entry : (Nat × Nat) × Int) : StandaloneEverywhereDAGTable :=
  let weight := standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1)
  if weight = 0 then table else
    weightedTableInsert ((k, entry.1.2 + i),
      (Binomial n k : Int) * (Binomial k i : Int) * entry.2 * weight) table

def standaloneEverywhereDAGRows (n k i : Nat) (child table : StandaloneEverywhereDAGTable) :
    StandaloneEverywhereDAGTable :=
  child.foldl (standaloneEverywhereDAGItem n k i) table

theorem standalone_everywhere_dag_item_observation (n k i : Nat)
    (table : StandaloneEverywhereDAGTable) (entry : (Nat × Nat) × Int) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGItem n k i table entry) observe =
      weightedTableObservation table observe + entry.2 *
        ((Binomial n k : Int) * (Binomial k i : Int) *
          standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1) * observe (k, entry.1.2 + i)) := by
  unfold standaloneEverywhereDAGItem
  by_cases zero : standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1) = 0
  · simp only [zero, ite_true, Int.mul_zero, Int.zero_mul, Int.add_zero]
  · rw [ite_eq_right zero, weighted_table_insert_observation]
    dsimp only
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem standalone_everywhere_dag_rows_observation (n k i : Nat)
    (child table : StandaloneEverywhereDAGTable) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGRows n k i child table) observe =
      weightedTableObservation table observe + weightedTableObservation child (fun key =>
        (Binomial n k : Int) * (Binomial k i : Int) *
          standaloneEverywhereShoot (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i)) := by
  induction child generalizing table with
  | nil => simp only [standaloneEverywhereDAGRows, List.foldl_nil, weightedTableObservation,
      List.map_nil, List.sum_nil, Int.add_zero]
  | cons head tail ih =>
    change weightedTableObservation
      (standaloneEverywhereDAGRows n k i tail (standaloneEverywhereDAGItem n k i table head)) observe = _
    rw [ih, standalone_everywhere_dag_item_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc]

theorem standalone_everywhere_dag_rows_lookup (n k i : Nat)
    (child table : StandaloneEverywhereDAGTable) (key : Nat × Nat) :
    weightedTableLookup (standaloneEverywhereDAGRows n k i child table) key =
      weightedTableLookup table key + weightedTableObservation child (fun childKey =>
        (Binomial n k : Int) * (Binomial k i : Int) *
          standaloneEverywhereShoot (k - i) childKey.1 (n - k - childKey.1) *
          (if (k, childKey.2 + i) = key then 1 else 0)) :=
  standalone_everywhere_dag_rows_observation n k i child table
    (fun candidate => if candidate = key then 1 else 0)

theorem standalone_everywhere_dag_item_stored (n k i : Nat) (kBound : k ≤ n) (iBound : i ≤ k)
    (table : StandaloneEverywhereDAGTable) (stored : StandaloneEverywhereDAGStored n table)
    (entry : (Nat × Nat) × Int) (positive : 0 < entry.2)
    (childBounds : entry.1.1 ≤ n - k ∧ entry.1.2 ≤ n - k) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGItem n k i table entry) := by
  unfold standaloneEverywhereDAGItem
  by_cases zero : standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1) = 0
  · rw [ite_eq_left zero]
    exact stored
  · rw [ite_eq_right zero]
    have weightPositive : 0 < standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1) := by
      have nonnegative := standalone_everywhere_shoot_nonnegative (k - i) entry.1.1 (n - k - entry.1.1)
      omega
    have first : 0 < (Binomial n k : Int) := by
      exact_mod_cast (binomial_positive_iff_bounded n k).mpr kBound
    have second : 0 < (Binomial k i : Int) := by
      exact_mod_cast (binomial_positive_iff_bounded k i).mpr iBound
    exact standalone_everywhere_dag_insert_stored n _ table stored
      (Int.mul_pos (Int.mul_pos (Int.mul_pos first second) positive) weightPositive)
      ⟨kBound, by dsimp only; omega⟩

theorem standalone_everywhere_dag_rows_stored (n k i : Nat) (kBound : k ≤ n) (iBound : i ≤ k)
    (child table : StandaloneEverywhereDAGTable)
    (childStored : StandaloneEverywhereDAGStored (n - k) child)
    (stored : StandaloneEverywhereDAGStored n table) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGRows n k i child table) := by
  induction child generalizing table with
  | nil => exact stored
  | cons head tail ih =>
    have headStored := childStored.2 head List.mem_cons_self
    have tailStored : StandaloneEverywhereDAGStored (n - k) tail :=
      ⟨(List.nodup_cons.mp childStored.1).2,
        fun entry member => childStored.2 entry (List.mem_cons.mpr (Or.inr member))⟩
    exact ih (standaloneEverywhereDAGItem n k i table head) tailStored
      (standalone_everywhere_dag_item_stored n k i kBound iBound table stored head headStored.1 headStored.2)

abbrev standaloneEverywhereDAGSkip (n k i : Nat) : Prop :=
  (k < n ∧ i = k) ∨ (k = n ∧ i ≠ k)

theorem standalone_everywhere_dag_skipped_weight (n k i m l : Nat)
    (kBound : k ≤ n) (iBound : i ≤ k) (skipped : standaloneEverywhereDAGSkip n k i) :
    (dagSourceSinkTable (n - k) m l) * standaloneEverywhereShoot (k - i) m (n - k - m) = 0 := by
  rw [dag_source_sink_table_exact, standalone_everywhere_shoot_count]
  rcases skipped with earlier | last
  · have same := earlier.2
    subst i
    rw [Nat.sub_self]
    exact dag_positive_remainder_all_isolated_term (n - k) m l (by omega)
  · have same := last.1
    subst k
    rw [Nat.sub_self]
    exact dag_empty_remainder_nonisolated_term n i m l (by omega)

end ReducibleFlow.Formal

