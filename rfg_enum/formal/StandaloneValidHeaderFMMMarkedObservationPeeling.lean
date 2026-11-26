module
public import StandaloneValidHeaderFMMMarkedRemainderCount
public import WeightedSelectionSieve

@[expose] public section

/-! Original marked DAG weighted observations split into the isolated
marked source and the non-source source-peeling formula. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_marked_original_observation {V : Type}
    (vertices : FiniteListing V) (r : V) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation vertices.elements.length observe =
      ((markedSinkDAGListing vertices r).elements.map (fun graph =>
        observe (selectionSize vertices.elements (Source graph.val.val),
          selectionSize vertices.elements (Sink graph.val.val),
          graphInDegree vertices graph.val.val r, graphMonopolyCount vertices graph.val.val r))).sum := by
  rw [marked_dag_source_sink_weighted_sum_by_size vertices r (fun k l d o => observe (k, l, d, o))]
  unfold standaloneValidHeaderFMMMarkedCountObservation
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro o _
  rw [marked_dag_source_sink_table_exact]

theorem standalone_valid_header_fmm_marked_original_positive_observation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation (n + 1)
      (fun key => if key.2.2.1 = 0 then 0 else observe key) =
      IntPrefixSum (n + 1) (fun k => (Binomial n k : Int) *
        markedSourceLayerNumericWeight k (n + 1 - k) (fun l d o => observe (k, l, d, o))) := by
  classical
  let vertices := optionListing (finListing n)
  have size : vertices.elements.length = n + 1 := by
    simp only [vertices, option_listing_size, fin_listing_length]
  rw [← size, standalone_valid_header_fmm_marked_original_observation vertices none]
  have weights : (fun graph : MarkedSinkDAG (Option (Fin n)) none =>
      if graphInDegree vertices graph.val.val none = 0 then (0 : Int) else
        observe (selectionSize vertices.elements (Source graph.val.val),
          selectionSize vertices.elements (Sink graph.val.val),
          graphInDegree vertices graph.val.val none, graphMonopolyCount vertices graph.val.val none)) =
      (fun graph => if ¬ Source graph.val.val none then
        observe (selectionSize vertices.elements (Source graph.val.val),
          selectionSize vertices.elements (Sink graph.val.val),
          graphInDegree vertices graph.val.val none, graphMonopolyCount vertices graph.val.val none) else 0) := by
    funext graph
    have same := graph_in_degree_zero_iff_source vertices graph.val.val none
    by_cases source : Source graph.val.val none
    · simp only [same.mpr source, ite_true, source, not_true_eq_false, ite_false]
    · have nonzero : graphInDegree vertices graph.val.val none ≠ 0 := fun zero => source (same.mp zero)
      simp only [ite_eq_right nonzero, source, not_false_eq_true, ite_true]
  rw [weights, non_source_marked_dag_weighted_peeling vertices none (fun k l d o => observe (k, l, d, o)), size, Nat.add_sub_cancel]

theorem standalone_valid_header_fmm_marked_original_zero_observation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation (n + 1)
      (fun key => if key.2.2.1 = 0 then observe key else 0) =
      standaloneEverywhereDAGCountObservation n (fun key => observe (key.1 + 1, key.2 + 1, 0, 0)) := by
  classical
  let vertices := finListing n
  let original := optionListing vertices
  have size : original.elements.length = n + 1 := by
    simp only [original, vertices, option_listing_size, fin_listing_length]
  rw [← size, standalone_valid_header_fmm_marked_original_observation original none]
  have weights : (fun graph : MarkedSinkDAG (Option (Fin n)) none =>
      if graphInDegree original graph.val.val none = 0 then
        observe (selectionSize original.elements (Source graph.val.val),
          selectionSize original.elements (Sink graph.val.val),
          graphInDegree original graph.val.val none, graphMonopolyCount original graph.val.val none) else 0) =
      (fun graph => if Source graph.val.val none then
        observe (selectionSize original.elements (Source graph.val.val),
          selectionSize original.elements (Sink graph.val.val), 0, 0) else 0) := by
    funext graph
    have same := graph_in_degree_zero_iff_source original graph.val.val none
    by_cases source : Source graph.val.val none
    · have zero := same.mpr source
      have monopoly := graph_monopoly_zero_at_source original graph.val.val none source
      simp only [zero, monopoly, ite_true, ite_eq_left source]
    · have nonzero : graphInDegree original graph.val.val none ≠ 0 := fun zero => source (same.mp zero)
      simp only [ite_eq_right nonzero, ite_eq_right source]
  rw [weights, ← weighted_subtype_sum_integer]
  change ((isolatedMarkedDAGListing vertices).elements.map (fun graph =>
    observe (selectionSize original.elements (Source graph.val.val.val),
      selectionSize original.elements (Sink graph.val.val.val), 0, 0))).sum = _
  have moved := weighted_sum_relabel_integer (isolatedMarkedDAGListing vertices)
    (acyclicGraphListing vertices) isolatedMarkedDAGLabels
    (fun graph => observe (selectionSize original.elements (Source graph.val.val.val),
      selectionSize original.elements (Sink graph.val.val.val), 0, 0))
    (fun graph => observe (selectionSize vertices.elements (Source graph.val) + 1,
      selectionSize vertices.elements (Sink graph.val) + 1, 0, 0)) (by
      intro graph
      have same := isolated_mark_relation_roundtrip graph.val.val.val graph.property graph.val.property
      change observe (selectionSize (optionListing vertices).elements (Source graph.val.val.val),
        selectionSize (optionListing vertices).elements (Sink graph.val.val.val), 0, 0) = _
      rw [← same, isolated_mark_source_count, isolated_mark_sink_count]
      simp only [removeIsolatedMarkedDAG, isolatedMarkedDAGLabels, Nat.add_comm])
  rw [moved, dag_source_sink_weighted_sum vertices (fun k l => observe (k + 1, l + 1, 0, 0))]
  have originalSize : vertices.elements.length = n := fin_listing_length n
  rw [originalSize]
  unfold standaloneEverywhereDAGCountObservation
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  rw [dag_source_sink_count_by_size, originalSize, dag_source_sink_table_exact]

theorem standalone_valid_header_fmm_marked_count_observation_add (n : Nat)
    (first second : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation n (fun key => first key + second key) =
      standaloneValidHeaderFMMMarkedCountObservation n first +
        standaloneValidHeaderFMMMarkedCountObservation n second := by
  unfold standaloneValidHeaderFMMMarkedCountObservation
  simp only [Int.mul_add, int_prefix_sum_add]

theorem standalone_valid_header_fmm_marked_fresh_count_observation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedFreshObservation n observe =
      standaloneValidHeaderFMMMarkedCountObservation n observe := by
  cases n with
  | zero =>
    simp only [standaloneValidHeaderFMMMarkedFreshObservation, Nat.zero_ne_one, ite_false,
      List.range_zero, List.map_nil, List.sum_nil, standaloneValidHeaderFMMMarkedCountObservation,
      marked_dag_source_sink_table_zero, Int.zero_mul, int_prefix_sum_constant_zero]
  | succ n =>
    let zeroWeight := fun key : StandaloneValidHeaderFMMMarkedKey =>
      if key.2.2.1 = 0 then observe key else 0
    let positiveWeight := fun key : StandaloneValidHeaderFMMMarkedKey =>
      if key.2.2.1 = 0 then 0 else observe key
    have splitWeight : observe = fun key => zeroWeight key + positiveWeight key := by
      funext key
      dsimp only [zeroWeight, positiveWeight]
      split <;> simp
    have nativeSplit : standaloneValidHeaderFMMMarkedCountObservation (n + 1) observe =
        standaloneEverywhereDAGCountObservation n (fun key => observe (key.1 + 1, key.2 + 1, 0, 0)) +
          IntPrefixSum (n + 1) (fun k => (Binomial n k : Int) *
            markedSourceLayerNumericWeight k (n + 1 - k) (fun l d o => observe (k, l, d, o))) := by
      calc
        _ = standaloneValidHeaderFMMMarkedCountObservation (n + 1) zeroWeight +
            standaloneValidHeaderFMMMarkedCountObservation (n + 1) positiveWeight := by
              conv => lhs; rw [splitWeight]
              exact standalone_valid_header_fmm_marked_count_observation_add (n + 1) zeroWeight positiveWeight
        _ = _ := by rw [standalone_valid_header_fmm_marked_original_zero_observation,
          standalone_valid_header_fmm_marked_original_positive_observation]
    by_cases one : n + 1 = 1
    · have noVertices : n = 0 := by omega
      subst n
      rw [nativeSplit]
      simp only [standaloneValidHeaderFMMMarkedFreshObservation, ite_true,
        standalone_everywhere_dag_count_zero, Nat.zero_add]
      have zeroLayer := standalone_valid_header_fmm_marked_remainder_layer_native 1 0 observe
      rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero,
        standalone_valid_header_fmm_marked_remainder_all_isolated_zero] at zeroLayer
      rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero, ← zeroLayer, Int.add_zero]
    · let layer := fun k => (Binomial n k : Int) *
        markedSourceLayerNumericWeight k (n + 1 - k) (fun l d o => observe (k, l, d, o))
      have initial : layer 0 = 0 := by
        have counted := standalone_valid_header_fmm_marked_remainder_layer_native (n + 1) 0 observe
        rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero,
          standalone_valid_header_fmm_marked_remainder_all_isolated_zero] at counted
        exact counted.symm
      have final : layer (n + 1) = 0 := by
        simp only [layer, Nat.sub_self, marked_source_layer_numeric_weight_zero_remainder, Int.mul_zero]
      have contribution (k : Nat) (bounded : k ≤ n + 1) :
          ((List.range (k + 1)).map (fun i =>
            if standaloneValidHeaderFMMMarkedSkip (n + 1) k i then 0 else
              if k < n + 1 then standaloneValidHeaderFMMMarkedCountObservation (n + 1 - k)
                (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation (n + 1) k i key observe)
              else 0)).sum = layer k := by
        by_cases smaller : k < n + 1
        · simp only [ite_eq_left smaller]
          exact standalone_valid_header_fmm_marked_remainder_guarded_layer_native (n + 1) k smaller observe
        · have same : k = n + 1 := by omega
          subst k
          simp only [ite_eq_right smaller]
          have empty : ((List.range (n + 1 + 1)).map (fun i =>
              if standaloneValidHeaderFMMMarkedSkip (n + 1) (n + 1) i then (0 : Int) else 0)).sum = 0 := by
            simp only [ite_self, sum_map_zero_integer]
          exact empty.trans final.symm
      have outerRemainder :
          (((List.range (n + 1)).map (fun k => k + 1)).map (fun k =>
            ((List.range (k + 1)).map (fun i =>
              if standaloneValidHeaderFMMMarkedSkip (n + 1) k i then 0 else
                if k < n + 1 then standaloneValidHeaderFMMMarkedCountObservation (n + 1 - k)
                  (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation (n + 1) k i key observe)
                else 0)).sum)).sum = IntPrefixSum (n + 1) layer := by
        have layers :
            (((List.range (n + 1)).map (fun k => k + 1)).map (fun k =>
              ((List.range (k + 1)).map (fun i =>
                if standaloneValidHeaderFMMMarkedSkip (n + 1) k i then 0 else
                  if k < n + 1 then standaloneValidHeaderFMMMarkedCountObservation (n + 1 - k)
                    (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation (n + 1) k i key observe)
                  else 0)).sum)).sum =
            (((List.range (n + 1)).map (fun k => k + 1)).map layer).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro k member
          obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
          have small := List.mem_range.mp inside
          exact contribution (j + 1) (by omega)
        rw [layers, List.map_map, standalone_everywhere_bell_range_fin_sum]
        change IntPrefixSum (n + 1) (fun k => layer (k + 1)) = IntPrefixSum (n + 1) layer
        rw [int_prefix_sum_succ, final, Int.add_zero, int_prefix_sum_head, initial, Int.zero_add]
      have stepSplit (k i : Nat) : standaloneValidHeaderFMMMarkedStepObservation (n + 1) k i observe =
          (if standaloneValidHeaderFMMMarkedSkip (n + 1) k i then 0 else
            if 1 ≤ i then standaloneValidHeaderFMMMarkedIsolatedObservation (n + 1) k i observe else 0) +
          (if standaloneValidHeaderFMMMarkedSkip (n + 1) k i then 0 else
            if k < n + 1 then standaloneValidHeaderFMMMarkedCountObservation (n + 1 - k)
              (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation (n + 1) k i key observe) else 0) := by
        unfold standaloneValidHeaderFMMMarkedStepObservation standaloneValidHeaderFMMMarkedIsolatedObservation
        by_cases skip : standaloneValidHeaderFMMMarkedSkip (n + 1) k i
        · simp only [ite_eq_left skip, Int.zero_add]
        · simp only [ite_eq_right skip]
      unfold standaloneValidHeaderFMMMarkedFreshObservation
      rw [ite_eq_right one]
      simp only [stepSplit, sum_map_add_integer]
      rw [standalone_valid_header_fmm_marked_isolated_whole_observation (n + 1) (by omega), outerRemainder]
      exact nativeSplit.symm

theorem standalone_valid_header_fmm_marked_fresh_count_truth {S : Type} (valid : S → Prop)
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S) (n : Nat)
    (dagModel : ∀ m < n, ∀ state, valid state →
      StandaloneEverywhereDAGCountModels m (dag m state).1 ∧ valid (dag m state).2)
    (markedModel : ∀ m < n, ∀ state, valid state →
      StandaloneValidHeaderFMMMarkedCountModels m (marked m state).1 ∧ valid (marked m state).2)
    (state : S) (stateValid : valid state) :
    (∀ observe, weightedTableObservation (standaloneValidHeaderFMMMarkedFresh dag marked n state).1 observe =
      standaloneValidHeaderFMMMarkedCountObservation n observe) ∧
    valid (standaloneValidHeaderFMMMarkedFresh dag marked n state).2 := by
  constructor
  · intro observe
    exact (standalone_valid_header_fmm_marked_fresh_native valid dag marked n dagModel markedModel
      state stateValid observe).1.trans (standalone_valid_header_fmm_marked_fresh_count_observation n observe)
  · exact (standalone_valid_header_fmm_marked_fresh_native valid dag marked n dagModel markedModel
      state stateValid (fun _ => 0)).2

end ReducibleFlow.Formal

