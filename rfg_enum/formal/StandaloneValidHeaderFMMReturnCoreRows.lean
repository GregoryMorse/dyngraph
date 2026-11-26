module
public import StandaloneValidHeaderFMMMarkedSharedRecovery

@[expose] public section

/-! Actual _fmm_FSP1core rows. q is FULL indegree, including the entry hit.
Only-R vertices' entry-return choices remain deferred to Is/M assembly,
exactly as the source states; a full return-core graph bijection is separate. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_marked_sink_monopoly_bound {V : Type}
    (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    selectionSize vertices.elements (Sink E) + graphMonopolyCount vertices E r ≤ vertices.elements.length := by
  have subset := selection_size_monotone vertices.elements (OnlyOutputNeighbor E r) (fun v => ¬ Sink E v)
    (fun a only sink => sink r only.1)
  have total := selection_size_complement vertices.elements (Sink E)
  unfold graphMonopolyCount
  omega

theorem standalone_valid_header_fmm_marked_sink_monopoly_invalid (n m l e o : Nat)
    (excess : n < l + o) : markedDAGSourceSinkTable n m l e o = 0 := by
  rw [marked_dag_source_sink_table_exact]
  cases n with
  | zero => rw [marked_dag_source_sink_number_zero]; rfl
  | succ n =>
    have empty : MarkedDAGSourceSinkCount (optionListing (finListing n)) none m l e o = 0 := by
      apply cardinality_empty
      intro graph
      have bound := standalone_valid_header_fmm_marked_sink_monopoly_bound
        (optionListing (finListing n)) graph.val.val.val none
      rw [graph.property.2.1, graph.property.2.2.2, option_listing_size, fin_listing_length] at bound
      omega
    change (MarkedDAGSourceSinkCount (optionListing (finListing n)) none m l e o : Int) = 0
    rw [empty]; rfl

theorem standalone_valid_header_fmm_return_core_signed_budgets (d : Nat)
    (key : StandaloneValidHeaderFMMMarkedKey)
    (positive : 0 < markedDAGSourceSinkTable d key.1 key.2.1 key.2.2.1 key.2.2.2) :
    (d : Int) - (key.2.1 : Int) - (key.2.2.2 : Int) = ((d - key.2.1 - key.2.2.2 : Nat) : Int) ∧
      (d : Int) - (key.1 : Int) = ((d - key.1 : Nat) : Int) ∧
      (key.2.2.1 ≠ 0 → (d : Int) - (key.1 : Int) - 1 = ((d - key.1 - 1 : Nat) : Int)) := by
  have source := standalone_valid_header_fmm_marked_native_source_bounds d
    key.1 key.2.1 key.2.2.1 key.2.2.2 positive
  have returned : key.2.1 + key.2.2.2 ≤ d := by
    by_cases bounded : key.2.1 + key.2.2.2 ≤ d
    · exact bounded
    · have zero := standalone_valid_header_fmm_marked_sink_monopoly_invalid d
        key.1 key.2.1 key.2.2.1 key.2.2.2 (by omega)
      omega
  refine ⟨by omega, by omega, ?_⟩
  intro notSource
  have strict := source.2.2 (by omega)
  omega

def standaloneValidHeaderFMMReturnCoreAdd (key : Nat × Nat) (weight : Int)
    (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  if weight = 0 then table else weightedTableInsert (key, weight) table

theorem standalone_valid_header_fmm_return_core_add_observation (key : Nat × Nat) (weight : Int)
    (table : StandaloneEverywhereDAGTable) (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreAdd key weight table) observe =
      weightedTableObservation table observe + weight * observe key := by
  by_cases zero : weight = 0
  · simp only [standaloneValidHeaderFMMReturnCoreAdd, zero, ite_true,
      Int.zero_mul, Int.add_zero]
  · rw [standaloneValidHeaderFMMReturnCoreAdd, ite_eq_right zero, weighted_table_insert_observation]

def standaloneValidHeaderFMMReturnCoreItem (c : Nat) (table : StandaloneEverywhereDAGTable)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) : StandaloneEverywhereDAGTable :=
  let d := c - 1
  let base := entry.2 * ((1 : Nat) <<< (d - entry.1.2.1 - entry.1.2.2.2) : Int)
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMReturnCoreAdd (1, entry.1.2.2.2)
      (base * ((1 : Nat) <<< (d - entry.1.1) : Int)) table
  else
    let weight := base * ((1 : Nat) <<< (d - entry.1.1 - 1) : Int)
    ([0, 1] : List Nat).foldl (fun current rS =>
      standaloneValidHeaderFMMReturnCoreAdd (entry.1.2.2.1 + rS, entry.1.2.2.2) weight current) table

def standaloneValidHeaderFMMReturnCoreRows (c : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  child.foldl (standaloneValidHeaderFMMReturnCoreItem c) table

def standaloneValidHeaderFMMReturnCoreWeight (c : Nat) (key : StandaloneValidHeaderFMMMarkedKey)
    (observe : Nat × Nat → Int) : Int :=
  (2 ^ (c - 1 - key.2.1 - key.2.2.2) : Nat) *
    (if key.2.2.1 = 0 then (2 ^ (c - 1 - key.1) : Nat) * observe (1, key.2.2.2)
      else (2 ^ (c - 1 - key.1 - 1) : Nat) *
        (observe (key.2.2.1, key.2.2.2) + observe (key.2.2.1 + 1, key.2.2.2)))

theorem standalone_valid_header_fmm_return_core_item_observation (c : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (table : StandaloneEverywhereDAGTable)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreItem c table entry) observe =
      weightedTableObservation table observe + entry.2 * standaloneValidHeaderFMMReturnCoreWeight c entry.1 observe := by
  unfold standaloneValidHeaderFMMReturnCoreItem standaloneValidHeaderFMMReturnCoreWeight
  dsimp only
  by_cases source : entry.1.2.2.1 = 0
  · rw [ite_eq_left source, ite_eq_left source, standalone_valid_header_fmm_return_core_add_observation]
    simp only [Nat.one_shiftLeft, Int.mul_assoc]
  · rw [ite_eq_right source, ite_eq_right source]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [standalone_valid_header_fmm_return_core_add_observation,
      standalone_valid_header_fmm_return_core_add_observation]
    simp only [Nat.one_shiftLeft, Nat.add_zero,
      Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem standalone_valid_header_fmm_return_core_rows_observation (c : Nat)
    (child : StandaloneValidHeaderFMMMarkedTable) (table : StandaloneEverywhereDAGTable)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreRows c child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMReturnCoreRows, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMReturnCoreRows c rest
      (standaloneValidHeaderFMMReturnCoreItem c table entry)) observe = _
    rw [ih, standalone_valid_header_fmm_return_core_item_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc]

def standaloneValidHeaderFMMReturnCoreQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let child := standaloneValidHeaderFMMSharedM3Query (c - 1) cache
  (standaloneValidHeaderFMMReturnCoreRows c child.1 [], child.2)

theorem standalone_valid_header_fmm_return_core_query_native {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1 observe =
      standaloneValidHeaderFMMMarkedCountObservation (c - 1)
        (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe) ∧
      StandaloneValidHeaderFMMSharedM3Models (standaloneValidHeaderFMMReturnCoreQuery c cache).2 := by
  have child := standalone_valid_header_fmm_shared_m3_complete_models (c - 1) cache valid
  constructor
  · unfold standaloneValidHeaderFMMReturnCoreQuery
    rw [standalone_valid_header_fmm_return_core_rows_observation, child.2.1.1]
    simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]
  · exact child.2.2

theorem standalone_valid_header_fmm_return_core_actual_signed_budgets {Other : Type} (c : Nat)
    (large : 2 ≤ c) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedM3Models cache) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (member : entry ∈ (standaloneValidHeaderFMMSharedM3Query (c - 1) cache).1) :
    (c : Int) - 1 = ((c - 1 : Nat) : Int) ∧
      ((c - 1 : Nat) : Int) - (entry.1.2.1 : Int) - (entry.1.2.2.2 : Int) =
        ((c - 1 - entry.1.2.1 - entry.1.2.2.2 : Nat) : Int) ∧
      ((c - 1 : Nat) : Int) - (entry.1.1 : Int) = ((c - 1 - entry.1.1 : Nat) : Int) ∧
      (entry.1.2.2.1 ≠ 0 → ((c - 1 : Nat) : Int) - (entry.1.1 : Int) - 1 =
        ((c - 1 - entry.1.1 - 1 : Nat) : Int)) := by
  have models := standalone_valid_header_fmm_shared_m3_complete_models (c - 1) cache valid
  exact ⟨by omega, standalone_valid_header_fmm_return_core_signed_budgets (c - 1) entry.1
    (models.2.1.2 entry member)⟩

theorem standalone_valid_header_fmm_return_core_query_original_dag_weight {Other V : Type} (c : Nat)
    (vertices : FiniteListing V) (r : V) (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1 observe =
      ((markedSinkDAGListing vertices r).elements.map (fun graph =>
        standaloneValidHeaderFMMReturnCoreWeight c
          (selectionSize vertices.elements (Source graph.val.val), selectionSize vertices.elements (Sink graph.val.val),
            graphInDegree vertices graph.val.val r, graphMonopolyCount vertices graph.val.val r) observe)).sum := by
  rw [(standalone_valid_header_fmm_return_core_query_native c cache valid observe).1, ← size]
  exact standalone_valid_header_fmm_marked_original_observation vertices r
    (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe)

end ReducibleFlow.Formal

