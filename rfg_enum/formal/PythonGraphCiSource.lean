module
public import PythonPartitionProfiles

@[expose] public section

/-! Actual _graph_ci schedule over the now-proved literal _parts producer.
The permutation-count factor uses its full multiplicity factorial/power
quotient; zero multiplicities contribute1. The literal shift and earlier-
index gcd/loop exponent are retained. Every entire row/getter is native D. -/
namespace ReducibleFlow.Formal

def pythonCycleWordPermcount (word : List Nat) : Nat :=
  Factorial word.sum / ((uniqueTermKeys word).map (fun length =>
    length ^ word.count length * Factorial (word.count length))).prod

def pythonGraphCiWordCell (loops : Bool) (word : List Nat) : Int :=
  (pythonCycleWordPermcount word <<< unrestrictedGraphSourceExponent loops word : Nat)

def pythonGraphCiSourceLevel (loops : Bool) (n : Nat) : GgfWordTable :=
  (pythonPartsSource n).map (fun word => (word, pythonGraphCiWordCell loops word))

def pythonGraphCiSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  List.ofFn (fun n : Fin (bound + 1) => pythonGraphCiSourceLevel loops n.val)

theorem python_cycle_word_counter_denominator_whole_range (n : Nat) (word : List Nat) (member : word ∈ pythonPartsSource n) :
    ((uniqueTermKeys word).map (fun length => length ^ word.count length * Factorial (word.count length))).prod =
      ((List.finRange (n + 1)).map (fun length => length.val ^ word.count length.val * Factorial (word.count length.val))).prod := by
  let keys := (List.finRange (n + 1)).filter (fun index => decide (word.count index.val ≠ 0))
  have unique : (keys.map Fin.val).Nodup :=
    nodup_map_on (List.Pairwise.filter _ (List.nodup_finRange _))
      (fun _ _ _ _ same => Fin.ext same)
  have permutation : (uniqueTermKeys word).Perm (keys.map Fin.val) := by
    apply (List.perm_ext_iff_of_nodup (unique_term_keys_nodup word) unique).mpr
    intro value
    rw [mem_unique_term_keys]
    constructor
    · intro present
      let index : Fin (n + 1) := ⟨value, by have h := python_parts_source_value_bound n word member value present; omega⟩
      apply List.mem_map.mpr
      refine ⟨index, List.mem_filter.mpr ⟨List.mem_finRange index, ?_⟩, rfl⟩
      exact decide_eq_true_iff.mpr (Nat.ne_of_gt (List.count_pos_iff.mpr present))
    · intro present
      obtain ⟨index, included, same⟩ := List.mem_map.mp present
      have positive := decide_eq_true_iff.mp (List.mem_filter.mp included).2
      rw [same] at positive
      exact List.count_pos_iff.mp (Nat.pos_of_ne_zero positive)
  have moved := permutation_product_nat (permutation.map (fun length => length ^ word.count length * Factorial (word.count length)))
  rw [List.map_map] at moved
  have completed : ∀ indices : List (Fin (n + 1)),
      ((indices.filter (fun index => decide (word.count index.val ≠ 0))).map (fun length =>
        length.val ^ word.count length.val * Factorial (word.count length.val))).prod =
      (indices.map (fun length => length.val ^ word.count length.val * Factorial (word.count length.val))).prod := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index indices ih =>
      by_cases zero : word.count index.val = 0
      · simp only [List.filter_cons, zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, List.map_cons, List.prod_cons, Nat.pow_zero, Factorial, Nat.one_mul, ih]
      · simp only [List.filter_cons, zero, ne_eq, not_false_eq_true, decide_true, ite_true,
          List.map_cons, List.prod_cons, ih]
  exact moved.trans (completed _)

theorem python_graph_ci_source_word_permcount (n : Nat) (word : List Nat) (member : word ∈ pythonPartsSource n) :
    pythonCycleWordPermcount word = arithmeticCycleClassWeight (cyclePartitionNumericProfile n (pythonPartsAsCyclePartition n word member)) := by
  have raw := unrestricted_graph_source_permcount_model (cyclePartitionNumericProfile n (pythonPartsAsCyclePartition n word member))
  unfold unrestrictedGraphSourcePermcount at raw
  rw [python_parts_cycle_partition_word_roundtrip] at raw
  have mass := ((python_parts_source_support_iff n word).mp member).1
  unfold pythonCycleWordPermcount
  rw [python_cycle_word_counter_denominator_whole_range n word member]
  rw [mass] at raw ⊢
  exact raw

theorem python_graph_ci_source_word_whole_cell (n : Nat) (loops : Bool) (word : List Nat) (member : word ∈ pythonPartsSource n) :
    pythonGraphCiWordCell loops word =
      (unrestrictedGraphCICell loops (cyclePartitionNumericProfile n (pythonPartsAsCyclePartition n word member)) : Int) := by
  unfold pythonGraphCiWordCell unrestrictedGraphCICell
  rw [Nat.shiftLeft_eq, python_graph_ci_source_word_permcount n word member,
    python_parts_cycle_partition_word_roundtrip]

theorem python_graph_ci_source_level_unique (loops : Bool) (n : Nat) :
    ((pythonGraphCiSourceLevel loops n).map Prod.fst).Nodup := by
  unfold pythonGraphCiSourceLevel
  rw [List.map_map]
  change ((pythonPartsSource n).map id).Nodup
  rw [List.map_id]
  exact python_parts_source_nodup n

theorem python_graph_ci_source_level_whole_observation (loops : Bool) (n : Nat) (observe : List Nat → Int) :
    weightedTableObservation (pythonGraphCiSourceLevel loops n) observe =
      weightedTableObservation (ggfProfileTable (ggfUnrestrictedProfileSeries loops) n) observe := by
  have actual := weighted_sum_relabel_integer (pythonPartsWordListing n) (oeisArithmeticCyclePartitionListing n)
    (pythonPartsCyclePartitionLabels n)
    (fun word => pythonGraphCiWordCell loops word.val * observe word.val)
    (fun partition => (unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition) : Int) *
      observe (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition))) (by
        intro word
        dsimp only [pythonPartsCyclePartitionLabels]
        rw [python_graph_ci_source_word_whole_cell n loops word.val word.property,
          python_parts_cycle_partition_word_roundtrip]
)
  change (((pythonPartsSource n).attach).map (fun word => pythonGraphCiWordCell loops word.val * observe word.val)).sum = _ at actual
  have collapsed := congrArg List.sum (List.attach_map_val (l := pythonPartsSource n)
    (f := fun word => pythonGraphCiWordCell loops word * observe word))
  unfold weightedTableObservation pythonGraphCiSourceLevel ggfProfileTable ggfUnrestrictedProfileSeries
  simp only [List.map_map, Function.comp_def]
  exact collapsed.symm.trans actual

theorem python_graph_ci_source_level_whole_getter (loops : Bool) (n : Nat) (key : List Nat) :
    ggfDictionaryLookup (pythonGraphCiSourceLevel loops n) key =
      weightedTableLookup (ggfProfileTable (ggfUnrestrictedProfileSeries loops) n) key := by
  rw [ggf_dictionary_lookup_model _ key (python_graph_ci_source_level_unique loops n)]
  exact python_graph_ci_source_level_whole_observation loops n (fun word => if word = key then 1 else 0)

theorem python_graph_ci_source_length (loops : Bool) (bound : Nat) : (pythonGraphCiSource loops bound).length = bound + 1 :=
  List.length_ofFn

theorem python_graph_ci_source_row (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (pythonGraphCiSource loops bound).getD row [] = pythonGraphCiSourceLevel loops row := by
  rw [← List.getElem_eq_getD (h := by rw [python_graph_ci_source_length]; exact bounded)]
  exact List.getElem_ofFn _

theorem python_graph_ci_source_every_native_input_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonGraphCiSource loops bound).getD row []) key =
      weightedTableLookup ((ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)).getD row []) key := by
  rw [python_graph_ci_source_row loops bound row bounded, python_graph_ci_source_level_whole_getter,
    ggf_profile_levels_getter _ _ row bounded]

theorem python_graph_ci_source_output_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonGraphCiSource loops bound).getD row []).map Prod.fst).Nodup := by
  rw [python_graph_ci_source_row loops bound row bounded]
  exact python_graph_ci_source_level_unique loops row

end ReducibleFlow.Formal

