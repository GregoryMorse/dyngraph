module
public import StandaloneEverywhereDAGCountModels
public import SingleSourceArithmetic
public import StandaloneLabeledCfgOperators

@[expose] public section

/-! Actual local _fmm_ssd sparse item/degree traversal. The child callback is
 the accepted whole _fmm_dagss program; no finite controls or assumed tables. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMSSDItem (n : Nat) (entry : (Nat × Nat) × Int)
    (table : StandaloneEverywhereDAGTable) (d : Nat) : StandaloneEverywhereDAGTable :=
  let w := Binomial (n - 1 - entry.1.1) (d - entry.1.1)
  if w = 0 then table else weightedTableInsert ((d, entry.1.2), entry.2 * (w : Int)) table

def standaloneValidHeaderFMMSSDDegrees (n : Nat) (entry : (Nat × Nat) × Int)
    (degrees : List Nat) (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  degrees.foldl (standaloneValidHeaderFMMSSDItem n entry) table

def standaloneValidHeaderFMMSSDRows (n : Nat) (child table : StandaloneEverywhereDAGTable) :
    StandaloneEverywhereDAGTable :=
  child.foldl (fun current entry => standaloneValidHeaderFMMSSDDegrees n entry
    ((List.range (n - entry.1.1)).map (fun i => entry.1.1 + i)) current) table

def standaloneValidHeaderFMMSSDDegreeObservation (n : Nat) (key : Nat × Nat)
    (observe : Nat × Nat → Int) : Int :=
  (((List.range (n - key.1)).map (fun i => key.1 + i)).map (fun d =>
    (Binomial (n - 1 - key.1) (d - key.1) : Int) * observe (d, key.2))).sum

theorem standalone_valid_header_fmm_ssd_item_observation (n : Nat)
    (entry : (Nat × Nat) × Int) (table : StandaloneEverywhereDAGTable) (d : Nat)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSSDItem n entry table d) observe =
      weightedTableObservation table observe + entry.2 *
        ((Binomial (n - 1 - entry.1.1) (d - entry.1.1) : Int) * observe (d, entry.1.2)) := by
  unfold standaloneValidHeaderFMMSSDItem
  by_cases zero : Binomial (n - 1 - entry.1.1) (d - entry.1.1) = 0
  · simp only [zero, ite_true, Int.natCast_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
  · rw [ite_eq_right zero, weighted_table_insert_observation]
    exact congrArg (fun x => weightedTableObservation table observe + x) (Int.mul_assoc _ _ _)

theorem standalone_valid_header_fmm_ssd_degrees_observation (n : Nat)
    (entry : (Nat × Nat) × Int) (degrees : List Nat) (table : StandaloneEverywhereDAGTable)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSSDDegrees n entry degrees table) observe =
      weightedTableObservation table observe + entry.2 * (degrees.map (fun d =>
        (Binomial (n - 1 - entry.1.1) (d - entry.1.1) : Int) * observe (d, entry.1.2))).sum := by
  induction degrees generalizing table with
  | nil => simp [standaloneValidHeaderFMMSSDDegrees]
  | cons d degrees ih =>
    change weightedTableObservation (standaloneValidHeaderFMMSSDDegrees n entry degrees
      (standaloneValidHeaderFMMSSDItem n entry table d)) observe = _
    rw [ih, standalone_valid_header_fmm_ssd_item_observation]
    simp only [List.map_cons, List.sum_cons, Int.mul_add, Int.add_assoc]

theorem standalone_valid_header_fmm_ssd_rows_observation (n : Nat)
    (child table : StandaloneEverywhereDAGTable) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSSDRows n child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => standaloneValidHeaderFMMSSDDegreeObservation n key observe) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMSSDRows, weightedTableObservation]
  | cons entry child ih =>
    change weightedTableObservation (standaloneValidHeaderFMMSSDRows n child
      (standaloneValidHeaderFMMSSDDegrees n entry
        ((List.range (n - entry.1.1)).map (fun i => entry.1.1 + i)) table)) observe = _
    rw [ih, standalone_valid_header_fmm_ssd_degrees_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons,
      standaloneValidHeaderFMMSSDDegreeObservation, Int.add_assoc]

/-- The transformed child observation is a proved all-order DAG graph count.
It is not an assumed recurrence model; identification with the SSD native
coefficient table is the next arithmetic bridge. -/
def standaloneValidHeaderFMMSSDCountObservation (n : Nat) (observe : Nat × Nat → Int) : Int :=
  if n = 1 then observe (0, 1) else
    standaloneEverywhereDAGCountObservation (n - 1)
      (fun key => standaloneValidHeaderFMMSSDDegreeObservation n key observe)

def standaloneValidHeaderFMMSSDFresh (n : Nat) (state : StandaloneEverywhereDAGState) :
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState :=
  if n = 1 then ([((0, 1), 1)], state) else
    let child := standaloneEverywhereDAGSourceQuery (n - 1) state
    (standaloneValidHeaderFMMSSDRows n child.1 [], child.2)

theorem standalone_valid_header_fmm_ssd_fresh_observation (n : Nat)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSSDFresh n state).1 observe =
      standaloneValidHeaderFMMSSDCountObservation n observe ∧
    StandaloneEverywhereDAGCacheModels (standaloneValidHeaderFMMSSDFresh n state).2 := by
  by_cases one : n = 1
  · simp only [standaloneValidHeaderFMMSSDFresh, standaloneValidHeaderFMMSSDCountObservation,
      ite_eq_left one, weightedTableObservation, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero]
    exact ⟨True.intro, valid⟩
  · have child := standalone_everywhere_dag_source_query_count_models (n - 1) state valid
    simp only [standaloneValidHeaderFMMSSDFresh, standaloneValidHeaderFMMSSDCountObservation, ite_eq_right one]
    constructor
    · rw [standalone_valid_header_fmm_ssd_rows_observation, child.1]
      simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]
    · exact child.2

theorem standalone_valid_header_fmm_ssd_degree_native (n : Nat) (key : Nat × Nat)
    (bounded : key.1 ≤ n) (observe : Nat × Nat → Int) :
    standaloneValidHeaderFMMSSDDegreeObservation n key observe =
      IntPrefixSum n (fun d => (sourceCoverDegreeKernel (n - 1) key.1 d : Int) * observe (d, key.2)) := by
  have split : n = key.1 + (n - key.1) := by omega
  rw [split, int_prefix_sum_split]
  have low : IntPrefixSum key.1 (fun d =>
      (sourceCoverDegreeKernel (key.1 + (n - key.1) - 1) key.1 d : Int) * observe (d, key.2)) = 0 := by
    apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
    intro d bound
    simp only [sourceCoverDegreeKernel, ite_eq_right (show ¬ key.1 ≤ d by omega),
      Int.natCast_zero, Int.zero_mul]
  rw [low, Int.zero_add, standalone_cfg_prefix_as_range]
  unfold standaloneValidHeaderFMMSSDDegreeObservation
  simp only [List.map_map, Function.comp_def]
  rw [← split]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [sourceCoverDegreeKernel, ite_eq_left (Nat.le_add_right _ _)]

theorem standalone_valid_header_fmm_ssd_count_native (r : Nat) (observe : Nat × Nat → Int) :
    standaloneValidHeaderFMMSSDCountObservation (r + 2) observe =
      IntPrefixSum (r + 2) (fun d => IntPrefixSum (r + 2) (fun l =>
        singleSourceSinkTable (r + 2) d l * observe (d, l))) := by
  unfold standaloneValidHeaderFMMSSDCountObservation
  rw [ite_eq_right (show ¬ r + 2 = 1 by omega)]
  unfold standaloneEverywhereDAGCountObservation
  have childSize : r + 2 - 1 = r + 1 := by omega
  rw [childSize]
  have transform : IntPrefixSum (r + 1 + 1) (fun m => IntPrefixSum (r + 1 + 1) (fun l =>
      dagSourceSinkTable (r + 1) m l * standaloneValidHeaderFMMSSDDegreeObservation (r + 2) (m, l) observe)) =
      IntPrefixSum (r + 2) (fun m => IntPrefixSum (r + 2) (fun l => IntPrefixSum (r + 2) (fun d =>
        dagSourceSinkTable (r + 1) m l * (sourceCoverDegreeKernel (r + 1) m d : Int) * observe (d, l)))) := by
    apply int_prefix_sum_congr
    intro m mb
    apply int_prefix_sum_congr
    intro l _
    rw [standalone_valid_header_fmm_ssd_degree_native _ _ (by dsimp only; omega), ← int_prefix_sum_mul_left]
    apply int_prefix_sum_congr
    intro d _
    simp only [childSize, Int.mul_assoc]
  rw [transform]
  calc
    _ = IntPrefixSum (r + 2) (fun m => IntPrefixSum (r + 2) (fun d => IntPrefixSum (r + 2) (fun l =>
        dagSourceSinkTable (r + 1) m l * (sourceCoverDegreeKernel (r + 1) m d : Int) * observe (d, l)))) := by
      apply int_prefix_sum_congr
      intro m _
      exact int_prefix_sum_exchange _ _ _
    _ = IntPrefixSum (r + 2) (fun d => IntPrefixSum (r + 2) (fun m => IntPrefixSum (r + 2) (fun l =>
        dagSourceSinkTable (r + 1) m l * (sourceCoverDegreeKernel (r + 1) m d : Int) * observe (d, l)))) :=
      int_prefix_sum_exchange _ _ _
    _ = _ := by
      apply int_prefix_sum_congr
      intro d _
      rw [int_prefix_sum_exchange]
      apply int_prefix_sum_congr
      intro l _
      rw [int_prefix_sum_mul_right]
      rfl

theorem standalone_valid_header_fmm_ssd_item_stored (n : Nat)
    (entry : (Nat × Nat) × Int) (positive : 0 < entry.2)
    (childBounds : entry.1.1 ≤ n - 1 ∧ entry.1.2 ≤ n - 1)
    (table : StandaloneEverywhereDAGTable) (stored : StandaloneEverywhereDAGStored n table)
    (d : Nat) (degreeBounds : entry.1.1 ≤ d ∧ d < n) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMSSDItem n entry table d) := by
  unfold standaloneValidHeaderFMMSSDItem
  by_cases zero : Binomial (n - 1 - entry.1.1) (d - entry.1.1) = 0
  · rw [ite_eq_left zero]; exact stored
  · rw [ite_eq_right zero]
    have wPositive : 0 < (Binomial (n - 1 - entry.1.1) (d - entry.1.1) : Int) := by
      exact_mod_cast (binomial_positive_iff_bounded _ _).mpr (by omega)
    exact standalone_everywhere_dag_insert_stored n _ table stored (Int.mul_pos positive wPositive)
      ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem standalone_valid_header_fmm_ssd_degrees_stored (n : Nat)
    (entry : (Nat × Nat) × Int) (positive : 0 < entry.2)
    (childBounds : entry.1.1 ≤ n - 1 ∧ entry.1.2 ≤ n - 1)
    (degrees : List Nat) (bounds : ∀ d ∈ degrees, entry.1.1 ≤ d ∧ d < n)
    (table : StandaloneEverywhereDAGTable) (stored : StandaloneEverywhereDAGStored n table) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMSSDDegrees n entry degrees table) := by
  induction degrees generalizing table with
  | nil => exact stored
  | cons d degrees ih =>
    exact ih (fun k member => bounds k (List.mem_cons.mpr (Or.inr member))) _
      (standalone_valid_header_fmm_ssd_item_stored n entry positive childBounds table stored d
        (bounds d List.mem_cons_self))

theorem standalone_valid_header_fmm_ssd_rows_stored (n : Nat)
    (child table : StandaloneEverywhereDAGTable)
    (childStored : StandaloneEverywhereDAGStored (n - 1) child)
    (stored : StandaloneEverywhereDAGStored n table) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMSSDRows n child table) := by
  induction child generalizing table with
  | nil => exact stored
  | cons entry child ih =>
    have head := childStored.2 entry List.mem_cons_self
    have later : StandaloneEverywhereDAGStored (n - 1) child :=
      ⟨(List.nodup_cons.mp childStored.1).2,
        fun item member => childStored.2 item (List.mem_cons.mpr (Or.inr member))⟩
    exact ih _ later (standalone_valid_header_fmm_ssd_degrees_stored n entry head.1 head.2 _
      (fun d member => by
        obtain ⟨i, small, same⟩ := List.mem_map.mp member
        have bounded := List.mem_range.mp small
        subst d
        constructor <;> omega) table stored)

theorem standalone_valid_header_fmm_ssd_fresh_stored (n : Nat) (positive : 0 < n)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMSSDFresh n state).1 := by
  by_cases one : n = 1
  · subst n
    simp only [standaloneValidHeaderFMMSSDFresh, ite_true]
    exact ⟨by simp, fun entry member => by
      have same := List.mem_singleton.mp member
      subst entry
      exact ⟨by decide, by decide, by decide⟩⟩
  · simp only [standaloneValidHeaderFMMSSDFresh, ite_eq_right one]
    have direct := standalone_everywhere_dag_query_stored (n - 1 + 1) (n - 1) (by omega) state valid.1
    exact standalone_valid_header_fmm_ssd_rows_stored n _ [] direct.1
      ⟨List.nodup_nil, fun entry member => by cases member⟩

/-- Disjoint s/d cache projections of the source's shared dictionary. Other
FMM namespace projections are retained by the eventual packed-state adapter. -/
structure StandaloneValidHeaderFMMSSDState where
  dag : StandaloneEverywhereDAGState
  ssd : List (Nat × StandaloneEverywhereDAGTable)

def StandaloneValidHeaderFMMSSDCacheModels (state : StandaloneValidHeaderFMMSSDState) : Prop :=
  StandaloneEverywhereDAGCacheModels state.dag ∧ (state.ssd.map Prod.fst).Nodup ∧
    ∀ entry ∈ state.ssd, 0 < entry.1 ∧ StandaloneEverywhereDAGStored entry.1 entry.2 ∧
      ∀ observe, weightedTableObservation entry.2 observe = standaloneValidHeaderFMMSSDCountObservation entry.1 observe

def standaloneValidHeaderFMMSSDStore (n : Nat) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneValidHeaderFMMSSDState) : StandaloneValidHeaderFMMSSDState :=
  ⟨state.dag, (n, table) :: state.ssd.filter (fun entry => entry.1 != n)⟩

def standaloneValidHeaderFMMSSDQuery (n : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSSDState :=
  match state.ssd.lookup n with
  | some table => (table, state)
  | none =>
    let fresh := standaloneValidHeaderFMMSSDFresh n state.dag
    (fresh.1, standaloneValidHeaderFMMSSDStore n fresh.1 ⟨fresh.2, state.ssd⟩)

theorem standalone_valid_header_fmm_ssd_store_models (n : Nat) (positive : 0 < n)
    (table : StandaloneEverywhereDAGTable) (stored : StandaloneEverywhereDAGStored n table)
    (model : ∀ observe, weightedTableObservation table observe = standaloneValidHeaderFMMSSDCountObservation n observe)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSSDStore n table state) := by
  refine ⟨valid.1, ?_, ?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) valid.2.1
  · intro entry member
    rcases List.mem_cons.mp member with same | before
    · subst entry; exact ⟨positive, stored, model⟩
    · exact valid.2.2 entry (List.mem_filter.mp before).1

theorem standalone_valid_header_fmm_ssd_query_models (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMSSDQuery n state).1 ∧
      (∀ observe, weightedTableObservation (standaloneValidHeaderFMMSSDQuery n state).1 observe =
        standaloneValidHeaderFMMSSDCountObservation n observe) ∧
      StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSSDQuery n state).2 := by
  cases found : state.ssd.lookup n with
  | some table =>
    simp only [standaloneValidHeaderFMMSSDQuery, found]
    obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
    have counted := valid.2.2 (n, table) (by rw [equation]; simp)
    exact ⟨counted.2.1, counted.2.2, valid⟩
  | none =>
    simp only [standaloneValidHeaderFMMSSDQuery, found]
    have observations := fun observe => (standalone_valid_header_fmm_ssd_fresh_observation n state.dag valid.1 observe).1
    have dagValid := (standalone_valid_header_fmm_ssd_fresh_observation n state.dag valid.1 (fun _ => 0)).2
    have stored := standalone_valid_header_fmm_ssd_fresh_stored n positive state.dag valid.1
    exact ⟨stored, observations, standalone_valid_header_fmm_ssd_store_models n positive _ stored observations
      ⟨(standaloneValidHeaderFMMSSDFresh n state.dag).2, state.ssd⟩ ⟨dagValid, valid.2⟩⟩

theorem standalone_valid_header_fmm_ssd_empty_cache_models :
    StandaloneValidHeaderFMMSSDCacheModels ⟨[], []⟩ :=
  ⟨standalone_everywhere_dag_empty_cache_models, List.nodup_nil, fun entry member => by cases member⟩

theorem standalone_valid_header_fmm_ssd_native_outside (r d l : Nat)
    (outside : r + 2 ≤ d ∨ r + 2 ≤ l) : singleSourceSinkTable (r + 2) d l = 0 := by
  rw [singleSourceSinkTable]
  apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
  intro m bound
  rcases outside with degree | sinks
  · have lower : m ≤ d := by omega
    unfold sourceCoverDegreeKernel
    rw [ite_eq_left lower, binomial_above (r + 1 - m) (d - m) (by omega),
      Int.natCast_zero, Int.mul_zero]
  · rw [dag_source_sink_table_above_bound (r + 1) m l (Or.inr (by omega)), Int.zero_mul]

theorem standalone_valid_header_fmm_ssd_observation_lookup (n : Nat) (positive : 0 < n) (d l : Nat) :
    standaloneValidHeaderFMMSSDCountObservation n (fun key => if key = (d, l) then 1 else 0) =
      singleSourceSinkTable n d l := by
  cases n with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      simp only [standaloneValidHeaderFMMSSDCountObservation, ite_true, singleSourceSinkTable, Prod.mk.injEq]
      by_cases hit : d = 0 ∧ l = 1
      · have same : 0 = d ∧ 1 = l := by omega
        simp only [ite_eq_left hit, ite_eq_left same]
      · have different : ¬ (0 = d ∧ 1 = l) := by omega
        simp only [ite_eq_right hit, ite_eq_right different]
    | succ r =>
      rw [standalone_valid_header_fmm_ssd_count_native]
      by_cases bounds : d < r + 2 ∧ l < r + 2
      · have inner : ∀ i, IntPrefixSum (r + 2) (fun j => singleSourceSinkTable (r + 2) i j *
            (if (i, j) = (d, l) then 1 else 0)) =
            if i = d then singleSourceSinkTable (r + 2) i l else 0 := by
          intro i
          by_cases same : i = d
          · subst i
            simp only [Prod.mk.injEq, true_and, ite_true]
            have mask : (fun j => singleSourceSinkTable (r + 2) d j * (if j = l then (1 : Int) else 0)) =
                (fun j => if j = l then singleSourceSinkTable (r + 2) d j else 0) := by
              funext j
              by_cases same : j = l <;> simp only [same, ite_true, ite_false, Int.mul_one, Int.mul_zero]
            rw [mask]
            exact int_prefix_sum_single _ l bounds.2 _
          · have zero : ∀ j, singleSourceSinkTable (r + 2) i j *
                (if (i, j) = (d, l) then 1 else 0) = 0 := by
              intro j
              simp only [Prod.mk.injEq, same, false_and, ite_false, Int.mul_zero]
            simp only [zero, int_prefix_sum_constant_zero, ite_eq_right same]
        simp only [inner]
        exact int_prefix_sum_single _ d bounds.1 _
      · have outside : r + 2 ≤ d ∨ r + 2 ≤ l := by omega
        rw [standalone_valid_header_fmm_ssd_native_outside r d l outside]
        apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
        intro i ib
        apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
        intro j jb
        have different : (i, j) ≠ (d, l) := by
          intro same
          have coords := Prod.mk.inj same
          omega
        simp only [ite_eq_right different, Int.mul_zero]

theorem standalone_valid_header_fmm_ssd_query_native_lookup (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (d l : Nat) : weightedTableLookup (standaloneValidHeaderFMMSSDQuery n state).1 (d, l) =
      singleSourceSinkTable n d l := by
  unfold weightedTableLookup
  rw [(standalone_valid_header_fmm_ssd_query_models n positive state valid).2.1]
  exact standalone_valid_header_fmm_ssd_observation_lookup n positive d l

theorem standalone_valid_header_fmm_ssd_query_dictionary_native (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (d l : Nat) : ((standaloneValidHeaderFMMSSDQuery n state).1.lookup (d, l)).getD 0 =
      singleSourceSinkTable n d l := by
  rw [← standalone_everywhere_dag_dictionary_lookup _
    (standalone_valid_header_fmm_ssd_query_models n positive state valid).1.1]
  exact standalone_valid_header_fmm_ssd_query_native_lookup n positive state valid d l

theorem standalone_valid_header_fmm_ssd_query_literal_count (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (d l : Nat) : (((standaloneValidHeaderFMMSSDQuery n state).1.lookup (d, l)).getD 0).toNat =
      SingleSourceSinkNumber n d l := by
  rw [standalone_valid_header_fmm_ssd_query_dictionary_native n positive state valid d l,
    single_source_sink_table_exact, Int.toNat_natCast]

end ReducibleFlow.Formal

