module
public import StandaloneEverywhereDAGCountArithmetic

@[expose] public section

/-! Count truth for the actual ordered sparse DAG loops and persistent
memo. Child count premises follow from strict size descent, not controls. -/
namespace ReducibleFlow.Formal

def StandaloneEverywhereDAGCountModels (n : Nat) (table : StandaloneEverywhereDAGTable) : Prop :=
  ∀ observe, weightedTableObservation table observe = standaloneEverywhereDAGCountObservation n observe

def StandaloneEverywhereDAGCacheModels (state : StandaloneEverywhereDAGState) : Prop :=
  StandaloneEverywhereDAGCacheStored state ∧ ∀ entry ∈ state,
    StandaloneEverywhereDAGCountModels entry.1.2 entry.2

def StandaloneEverywhereDAGCallbackModels (bound : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState) : Prop :=
  ∀ m, m < bound → ∀ state, StandaloneEverywhereDAGCacheModels state →
    StandaloneEverywhereDAGCountModels m (query m state).1 ∧
      StandaloneEverywhereDAGCacheModels (query m state).2

theorem standalone_everywhere_dag_layer_count_models (n k : Nat) (positive : 0 < k) (bounded : k ≤ n)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackModels n query) (indices : List Nat)
    (table : StandaloneEverywhereDAGTable) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheModels state) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGLayer query n k indices table state).1 observe =
      weightedTableObservation table observe + (indices.map (fun i =>
        if standaloneEverywhereDAGSkip n k i then 0 else standaloneEverywhereDAGCountTerm n k i observe)).sum ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGLayer query n k indices table state).2 := by
  induction indices generalizing table state with
  | nil => exact ⟨by simp only [standaloneEverywhereDAGLayer, List.map_nil, List.sum_nil, Int.add_zero], valid⟩
  | cons i indices ih =>
    by_cases skipped : standaloneEverywhereDAGSkip n k i
    · simp only [standaloneEverywhereDAGLayer, skipped, ite_true]
      have later := ih table state valid
      exact ⟨by simpa only [List.map_cons, List.sum_cons, ite_eq_left skipped, Int.zero_add] using later.1, later.2⟩
    · have child := callback (n - k) (by omega) state valid
      have later := ih (standaloneEverywhereDAGRows n k i (query (n - k) state).1 table)
        (query (n - k) state).2 child.2
      simp only [standaloneEverywhereDAGLayer, skipped, ite_false]
      constructor
      · rw [later.1, standalone_everywhere_dag_rows_observation, child.1]
        simp only [List.map_cons, List.sum_cons, ite_eq_right skipped,
          standaloneEverywhereDAGCountTerm, Int.add_assoc]
      · exact later.2

theorem standalone_everywhere_dag_layers_count_models (n : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackModels n query) (sizes : List Nat)
    (sizeBounds : ∀ k ∈ sizes, 0 < k ∧ k ≤ n) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGLayers query n sizes table state).1 observe =
      weightedTableObservation table observe + (sizes.map (fun k => ((List.range (k + 1)).map
        (fun i => if standaloneEverywhereDAGSkip n k i then 0 else
          standaloneEverywhereDAGCountTerm n k i observe)).sum)).sum ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGLayers query n sizes table state).2 := by
  induction sizes generalizing table state with
  | nil => exact ⟨by simp only [standaloneEverywhereDAGLayers, List.map_nil, List.sum_nil, Int.add_zero], valid⟩
  | cons k sizes ih =>
    have bounds := sizeBounds k (by simp)
    have first := standalone_everywhere_dag_layer_count_models n k bounds.1 bounds.2 query callback
      (List.range (k + 1)) table state valid observe
    have later := ih (fun j member => sizeBounds j (by simp [member]))
      (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).1
      (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).2 first.2
    constructor
    · change weightedTableObservation (standaloneEverywhereDAGLayers query n sizes
        (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).1
        (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).2).1 observe = _
      rw [later.1, first.1]
      simp only [List.map_cons, List.sum_cons, Int.add_assoc]
    · exact later.2

theorem standalone_everywhere_dag_fresh_count_models (n : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackModels n query) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheModels state) :
    StandaloneEverywhereDAGCountModels n (standaloneEverywhereDAGFresh query n state).1 ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGFresh query n state).2 := by
  by_cases empty : n = 0
  · subst n
    simp only [standaloneEverywhereDAGFresh, ite_true]
    constructor
    · intro observe
      rw [standalone_everywhere_dag_count_zero]
      simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero, Int.one_mul]
    · exact valid
  · have bounds : ∀ k ∈ List.range' 1 n, 0 < k ∧ k ≤ n := by
      intro k member
      have small := List.mem_range'.mp member
      omega
    have result := standalone_everywhere_dag_layers_count_models n query callback (List.range' 1 n)
      bounds [] state valid
    simp only [standaloneEverywhereDAGFresh, empty, ite_false]
    constructor
    · intro observe
      have counted := (result observe).1
      simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add] at counted
      exact counted.trans (standalone_everywhere_dag_count_positive_sizes n (by omega) observe).symm
    · exact (result (fun _ => 0)).2

theorem standalone_everywhere_dag_store_count_models (n : Nat) (table : StandaloneEverywhereDAGTable)
    (stored : StandaloneEverywhereDAGStored n table) (counted : StandaloneEverywhereDAGCountModels n table)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state) :
    StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGStore n table state) := by
  constructor
  · exact standalone_everywhere_dag_store_stored n table stored state valid.1
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry
      exact counted
    · exact valid.2 entry (List.mem_filter.mp old).1

theorem standalone_everywhere_dag_query_count_models (fuel n : Nat) (enough : n < fuel)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state) :
    StandaloneEverywhereDAGCountModels n (standaloneEverywhereDAGQuery fuel n state).1 ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGQuery fuel n state).2 := by
  induction fuel generalizing n state with
  | zero => omega
  | succ fuel ih =>
    cases found : state.lookup ("d", n) with
    | some table =>
      simp only [standaloneEverywhereDAGQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have counted := valid.2 (("d", n), table) (by rw [equation]; simp)
      exact ⟨counted, valid⟩
    | none =>
      have callback : StandaloneEverywhereDAGCallbackModels n (standaloneEverywhereDAGQuery fuel) := by
        intro m smaller current currentValid
        exact ih m (by omega) current currentValid
      have fresh := standalone_everywhere_dag_fresh_count_models n (standaloneEverywhereDAGQuery fuel)
        callback state valid
      have storedCallback : StandaloneEverywhereDAGCallbackStored n (standaloneEverywhereDAGQuery fuel) := by
        intro m smaller current currentValid
        exact standalone_everywhere_dag_query_stored fuel m (by omega) current currentValid
      have stored := standalone_everywhere_dag_fresh_stored n (standaloneEverywhereDAGQuery fuel)
        storedCallback state valid.1
      simp only [standaloneEverywhereDAGQuery, found]
      exact ⟨fresh.1, standalone_everywhere_dag_store_count_models n _ stored.1 fresh.1 _ fresh.2⟩

theorem standalone_everywhere_dag_empty_cache_models : StandaloneEverywhereDAGCacheModels [] :=
  ⟨standalone_everywhere_dag_empty_cache_stored, fun entry member => by cases member⟩

theorem standalone_everywhere_dag_source_count_models (n : Nat) :
    StandaloneEverywhereDAGCountModels n (standaloneEverywhereDAGSourceQuery n []).1 ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGSourceQuery n []).2 :=
  standalone_everywhere_dag_query_count_models (n + 1) n (by omega) [] standalone_everywhere_dag_empty_cache_models

theorem standalone_everywhere_dag_source_query_count_models (n : Nat)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheModels state) :
    StandaloneEverywhereDAGCountModels n (standaloneEverywhereDAGSourceQuery n state).1 ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGSourceQuery n state).2 :=
  standalone_everywhere_dag_query_count_models (n + 1) n (by omega) state valid

theorem standalone_everywhere_dag_source_whole_observation (n : Nat) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGSourceQuery n []).1 observe =
      IntPrefixSum (n + 1) (fun k => IntPrefixSum (n + 1) (fun l =>
        (DAGSourceSinkNumber n k l : Int) * observe (k, l))) := by
  rw [(standalone_everywhere_dag_source_count_models n).1]
  unfold standaloneEverywhereDAGCountObservation
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  rw [dag_source_sink_table_exact]

theorem standalone_everywhere_dag_count_lookup (n : Nat) (table : StandaloneEverywhereDAGTable)
    (model : StandaloneEverywhereDAGCountModels n table) (k l : Nat) :
    weightedTableLookup table (k, l) = dagSourceSinkTable n k l := by
  rw [weightedTableLookup, model]
  have weighted := dag_source_sink_weighted_sum (finListing n)
    (fun a b => if (a, b) = (k, l) then (1 : Int) else 0)
  rw [fin_listing_length] at weighted
  have converted : standaloneEverywhereDAGCountObservation n
      (fun key => if key = (k, l) then (1 : Int) else 0) =
      ((acyclicGraphListing (finListing n)).elements.map (fun graph =>
        if (selectionSize (finListing n).elements (Source graph.val),
          selectionSize (finListing n).elements (Sink graph.val)) = (k, l) then (1 : Int) else 0)).sum := by
    refine (int_prefix_sum_congr (n + 1) _ _ (fun a _ => ?_)).trans weighted.symm
    apply int_prefix_sum_congr
    intro b _
    dsimp only
    rw [dag_source_sink_table_exact]
    rfl
  rw [converted, dag_source_sink_table_exact]
  simpa only [Prod.mk.injEq, DAGSourceSinkNumber] using dag_source_sink_indicator_count (finListing n) k l

theorem standalone_everywhere_dag_source_lookup (n k l : Nat) :
    weightedTableLookup (standaloneEverywhereDAGSourceQuery n []).1 (k, l) = dagSourceSinkTable n k l :=
  standalone_everywhere_dag_count_lookup n _ (standalone_everywhere_dag_source_count_models n).1 k l

theorem standalone_everywhere_dag_source_literal_count (n k l : Nat) :
    (weightedTableLookup (standaloneEverywhereDAGSourceQuery n []).1 (k, l)).toNat = DAGSourceSinkNumber n k l := by
  rw [standalone_everywhere_dag_source_lookup, dag_source_sink_table_exact, Int.toNat_natCast]

theorem standalone_everywhere_dag_dictionary_lookup (table : StandaloneEverywhereDAGTable)
    (unique : (table.map Prod.fst).Nodup) (key : Nat × Nat) :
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
              apply keys.1
              exact List.mem_map.mpr ⟨entry, member, equal.trans same⟩
            rw [ite_eq_right different, Int.mul_zero])
        exact (congrArg List.sum zero).trans (sum_map_zero_integer tail)
      rw [absent]
      simp only [same, ite_true, Int.mul_one, Int.add_zero,
        List.lookup_cons, beq_self_eq_true, Option.getD_some]
    · simp only [ite_eq_right (Ne.symm same), Int.mul_zero, Int.zero_add,
        List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact later

theorem standalone_everywhere_dag_source_dictionary_count (n k l : Nat) :
    ((standaloneEverywhereDAGSourceQuery n []).1.lookup (k, l)).getD 0 = dagSourceSinkTable n k l := by
  rw [← standalone_everywhere_dag_dictionary_lookup _
    (standalone_everywhere_dag_source_support n).1.1, standalone_everywhere_dag_source_lookup]

end ReducibleFlow.Formal

