module
public import StandaloneValidHeaderFMMSingleSourceMarkedMemo
public import FlatMarkedConePortalBitCount
public import EndpointCutOrbitCounts

@[expose] public section

/-! Literal P2 sink/only-return shooter subsets on the original single-source
marked-sink DAG, including the source-only-return boundary and FULL indegree. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedP2ShooterListing {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) :=
  coverPredicateListing (sumListing unitListing vertices)
    (fun v => Sink graph.val.val.val v ∨ OnlyOutputNeighbor graph.val.val.val (.inr r) v)

public theorem p2SourceNotSink {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) : ¬ Sink graph.val.val.val (.inl ()) := by
  intro sink
  obtain ⟨a, source, reached⟩ := dag_source_reaches (sumListing unitListing vertices) graph.val.val.property (.inr r)
  have atRoot := (graph.val.property a).mp source
  rw [atRoot] at reached
  have impossible := reach_from_sink_eq sink reached
  cases impossible

public theorem p2NonSourceOnlyCount {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) :
    selectionSize (sumListing unitListing vertices).elements
      (fun v => v ≠ Sum.inl () ∧ OnlyOutputNeighbor graph.val.val.val (.inr r) v) =
      graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r := by
  have roundtrip := source_layer_relation_roundtrip graph.val.val.val (fun a => by
    cases a
    exact (graph.val.property (.inl ())).mpr rfl)
  have flags : (fun v => v ≠ Sum.inl () ∧ OnlyOutputNeighbor graph.val.val.val (.inr r) v) =
      Sum.elim (fun _ : Unit => False) (OnlyOutputNeighbor (fun a b => graph.val.val.val (.inr a) (.inr b)) r) := by
    funext v
    apply propext
    cases v with
    | inl a => cases a; simp
    | inr b =>
      simp only [Sum.elim_inr, ne_eq, Sum.inr_ne_inl, not_false_eq_true, true_and]
      rw [← roundtrip]
      exact source_layer_right_only_output _ _ r b
  rw [flags, selection_size_marked_sum]
  have empty : selectionSize unitListing.elements (fun _ : Unit => False) = 0 :=
    (selection_size_zero_iff_absent unitListing _).mpr (fun _ impossible => impossible)
  rw [empty, Nat.zero_add]
  rfl

public theorem p2WholeOnlyCount {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) :
    selectionSize (sumListing unitListing vertices).elements (OnlyOutputNeighbor graph.val.val.val (.inr r)) =
      bitValue (decide (OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ()))) +
        graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r := by
  have split := selection_size_test_partition (sumListing unitListing vertices).elements
    (OnlyOutputNeighbor graph.val.val.val (.inr r)) (fun v => v = Sum.inl ())
  rw [p2NonSourceOnlyCount, selection_size_at_point] at split
  exact split.trans (Nat.add_comm _ _)

theorem flat_marked_P2_forced_shooter_literal_count {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) :
    finiteCardinality ⟨flatMarkedP2ShooterListing vertices r graph⟩ =
      2 ^ ((sumListing unitListing vertices).elements.length -
        selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val) -
        graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r - 1) *
      (if OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ()) then 1 else 2) := by
  let all := sumListing unitListing vertices
  let E := graph.val.val.val
  let sinks := selectionSize all.elements (Sink E)
  let onlyR := graphMonopolyCount vertices (fun a b => E (.inr a) (.inr b)) r
  let base := fun v => Sink E v ∨ (v ≠ Sum.inl () ∧ OnlyOutputNeighbor E (.inr r) v)
  have disjoint : ∀ v, Sink E v → ¬ OnlyOutputNeighbor E (.inr r) v := fun v sink only => sink (.inr r) only.1
  have baseSize : selectionSize all.elements base = sinks + onlyR :=
    (endpoint_disjoint_selection_union all.elements (Sink E)
      (fun v => v ≠ Sum.inl () ∧ OnlyOutputNeighbor E (.inr r) v)
      (fun v sink only => disjoint v sink only.2)).trans
      (congrArg (fun value => sinks + value) (p2NonSourceOnlyCount vertices r graph))
  have absent : ¬ base (.inl ()) := by
    rintro (sink | only)
    · exact p2SourceNotSink vertices r graph sink
    · exact only.1 rfl
  have freePositive := (selection_size_positive_iff_exists all (fun v => ¬ base v)).mpr ⟨.inl (), absent⟩
  have budget := selection_size_complement all.elements base
  have small : sinks + onlyR < all.elements.length := by omega
  have wholeSize := endpoint_disjoint_selection_union all.elements (Sink E) (OnlyOutputNeighbor E (.inr r)) disjoint
  rw [p2WholeOnlyCount vertices r graph] at wholeSize
  change selectionSize all.elements (fun v => Sink E v ∨ OnlyOutputNeighbor E (.inr r) v) =
    sinks + (bitValue (decide (OnlyOutputNeighbor E (.inr r) (.inl ()))) + onlyR) at wholeSize
  change finiteCardinality ⟨coverPredicateListing all (fun v => Sink E v ∨ OnlyOutputNeighbor E (.inr r) v)⟩ =
    2 ^ (all.elements.length - sinks - onlyR - 1) * (if OnlyOutputNeighbor E (.inr r) (.inl ()) then 1 else 2)
  rw [cover_predicate_count, wholeSize]
  by_cases mandatory : OnlyOutputNeighbor E (.inr r) (.inl ())
  · simp only [bit_value_decide, ite_eq_left mandatory, Nat.mul_one]
    congr 1
    omega
  · simp only [bit_value_decide, ite_eq_right mandatory, Nat.zero_add]
    have exponent : all.elements.length - (sinks + onlyR) =
        (all.elements.length - sinks - onlyR - 1) + 1 := by omega
    rw [exponent, Nat.pow_succ]

theorem flat_marked_P2_return_FULL_indegree {V : Type u} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) :
    graphInDegree (sumListing unitListing vertices) graph.val.val.val (.inr r) =
      graphInDegree vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r +
        bitValue (decide (graph.val.val.val (.inl ()) (.inr r))) := by
  have flags : (fun v => graph.val.val.val v (.inr r)) =
      Sum.elim (fun _ : Unit => graph.val.val.val (.inl ()) (.inr r))
        (fun a => graph.val.val.val (.inr a) (.inr r)) := by
    funext v
    cases v with
    | inl a => cases a; rfl
    | inr a => rfl
  unfold graphInDegree
  rw [flags, selection_size_marked_sum]
  have singleton : selectionSize unitListing.elements (fun _ : Unit => graph.val.val.val (.inl ()) (.inr r)) =
      bitValue (decide (graph.val.val.val (.inl ()) (.inr r))) := by
    by_cases hit : graph.val.val.val (.inl ()) (.inr r) <;> simp [unitListing, selectionSize, bitValue, hit]
  rw [singleton, Nat.add_comm]

def standaloneValidHeaderFMMP2Weight (m : Nat) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : Nat :=
  2 ^ (m - key.2.1 - key.2.2.2.2.1 - 1) * (if key.2.2.2.2.2 then 1 else 2)

def standaloneValidHeaderFMMP2Item (m : Nat) (table : FiniteWeightedTable Nat)
    (entry : StandaloneValidHeaderFMMSingleSourceMarkedKey × Int) : FiniteWeightedTable Nat :=
  weightedTableInsert (entry.1.2.2.1 + bitValue entry.1.2.2.2.1,
    entry.2 * (standaloneValidHeaderFMMP2Weight m entry.1 : Int)) table

def standaloneValidHeaderFMMP2Rows (m : Nat) (child : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (standaloneValidHeaderFMMP2Item m) table

theorem standalone_valid_header_fmm_P2_rows_literal_observation (m : Nat)
    (child : StandaloneValidHeaderFMMSingleSourceMarkedTable) (table : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2Rows m child table) observe =
      weightedTableObservation table observe + weightedTableObservation child
        (fun key => (standaloneValidHeaderFMMP2Weight m key : Int) * observe (key.2.2.1 + bitValue key.2.2.2.1)) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMP2Rows, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMP2Rows m rest (standaloneValidHeaderFMMP2Item m table entry)) observe = _
    rw [ih]
    unfold standaloneValidHeaderFMMP2Item
    rw [weighted_table_insert_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.mul_assoc, Int.add_assoc]

def standaloneValidHeaderFMMP2Query {Other : Type} (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let child := standaloneValidHeaderFMMSMQuery m cache
  (standaloneValidHeaderFMMP2Rows m child.1 [], child.2)

theorem standalone_valid_header_fmm_P2_actual_sm3_query_native_observation {Other : Type}
    (m : Nat) (positive : 0 < m) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2Query m cache).1 observe =
      standaloneValidHeaderFMMSingleSourceMarkedCountObservation m
        (fun key => (standaloneValidHeaderFMMP2Weight m key : Int) * observe (key.2.2.1 + bitValue key.2.2.2.1)) ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2Query m cache).2 := by
  have child := standalone_valid_header_fmm_sm3_memo_query_models m positive cache valid
  refine ⟨?_,child.2⟩
  change weightedTableObservation (standaloneValidHeaderFMMP2Rows m (standaloneValidHeaderFMMSMQuery m cache).1 []) observe = _
  rw [standalone_valid_header_fmm_P2_rows_literal_observation, child.1.2.1]
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]

theorem standalone_valid_header_fmm_P2_actual_foreign_lookup {Other : Type}
    (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMP2Query m cache).2.lookup key = cache.lookup key :=
  standalone_valid_header_fmm_sm3_memo_foreign_lookup m cache key notD notM notSM

end ReducibleFlow.Formal

