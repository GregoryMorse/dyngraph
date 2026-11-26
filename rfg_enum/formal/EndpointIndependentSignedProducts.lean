module
public import EndpointRestrictedOrbitCounts

@[expose] public section

/-! Whole signed independent graph factors. The source and sink weights
are the actual SCC-permutation-orbit signs; all free matrices stay positive. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def endpointSinkGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation)
    (graph : EndpointSinkCutFixedGraph permutation loops selected) : Int :=
  AlternatingSign (endpointSelectedSccOrbitCount vertices permutation graph.val.val.val graph.val.property selected)

theorem endpoint_sink_whole_signed_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) :
    ((endpointSinkCutFixedGraphListing vertices permutation loops selected).elements.map
      (endpointSinkGraphSign vertices permutation loops selected)).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (sccSourceLoopFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (invariantSubsetPermutation permutation selected)⟩ : Int) := by
  let one := rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected)
  let other := rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (invariantSubsetPermutation permutation selected)
  let sign := fun graph : StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops =>
    AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) graph.val.val graph.property)
  have transported := weighted_sum_relabel_integer (endpointSinkCutFixedGraphListing vertices permutation loops selected)
    (endpointSinkGraphDataListing vertices permutation loops selected) (endpointSinkGraphLabels permutation loops selected)
    (endpointSinkGraphSign vertices permutation loops selected) (fun data => sign data.fst) (fun _ => rfl)
  change _ = ((productListing one (productListing other cross)).elements.map (fun data => sign data.fst)).sum at transported
  rw [weighted_product_sum_integer] at transported
  have rows := congrArg List.sum (List.map_congr_left (l := one.elements) (fun graph _ =>
    (finite_listing_constant_integer (productListing other cross) (sign graph)).trans
      (congrArg (fun n : Nat => sign graph * (n : Int)) (cardinality_product ⟨other⟩ ⟨cross⟩ ⟨productListing other cross⟩))))
  exact transported.trans (rows.trans (by
    rw [sum_map_mul_right_integer, Int.natCast_mul]
    exact (Int.mul_assoc _ _ _).symm))

theorem endpoint_source_sink_actual_split_sign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) (disjoint : ∀ v, source.val v → ¬ sink.val v)
    (graph : EndpointSourceSinkFixedGraph permutation loops source sink) :
    endpointSourceSinkGraphSign vertices permutation loops source sink graph =
      AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source)
        (endpointSourceSinkGraphSplit disjoint graph).fst.val.val (endpointSourceSinkGraphSplit disjoint graph).fst.property) *
      endpointSinkGraphSign (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
        (endpointSinkInSourceComplement permutation source sink) (endpointSourceSinkGraphSplit disjoint graph).snd.fst := by
  unfold endpointSourceSinkGraphSign endpointSinkGraphSign
  rw [endpoint_selected_orbit_count_complement vertices permutation graph.val.val.val graph.val.property source sink disjoint]
  rfl

theorem endpoint_source_sink_whole_signed_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) (disjoint : ∀ v, source.val v → ¬ sink.val v) :
    ((endpointSourceSinkFixedGraphListing vertices permutation loops source sink).elements.map
      (endpointSourceSinkGraphSign vertices permutation loops source sink)).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source) loops *
      (((endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
        (endpointSinkInSourceComplement permutation source sink)).elements.map
          (endpointSinkGraphSign (subtypeListing vertices (fun v => ¬ source.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
            (endpointSinkInSourceComplement permutation source sink))).sum) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩ : Int) := by
  let one := rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation source)
  let other := endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops (endpointSinkInSourceComplement permutation source sink)
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
  let oneSign := fun graph : StrongSetFixedGraph (invariantSubsetPermutation permutation source) loops =>
    AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source) graph.val.val graph.property)
  let otherSign := endpointSinkGraphSign (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops (endpointSinkInSourceComplement permutation source sink)
  have transported := weighted_sum_relabel_integer (endpointSourceSinkFixedGraphListing vertices permutation loops source sink)
    (endpointSourceSinkGraphDataListing vertices permutation loops source sink) (endpointSourceSinkGraphLabels permutation loops source sink disjoint)
    (endpointSourceSinkGraphSign vertices permutation loops source sink) (fun data => oneSign data.fst * otherSign data.snd.fst)
    (endpoint_source_sink_actual_split_sign vertices permutation loops source sink disjoint)
  change _ = ((productListing one (productListing other cross)).elements.map (fun data => oneSign data.fst * otherSign data.snd.fst)).sum at transported
  rw [weighted_product_sum_integer] at transported
  have rows : ∀ graph, ((productListing other cross).elements.map (fun data => oneSign graph * otherSign data.fst)).sum =
      oneSign graph * ((other.elements.map otherSign).sum * (finiteCardinality ⟨cross⟩ : Int)) := by
    intro graph
    rw [weighted_product_sum_integer]
    have inner := congrArg List.sum (List.map_congr_left (l := other.elements) (fun sinkGraph _ =>
      finite_listing_constant_integer cross (oneSign graph * otherSign sinkGraph)))
    exact inner.trans (by simp only [Int.mul_assoc]; rw [sum_map_mul_left_integer, sum_map_mul_right_integer])
  have allRows := congrArg List.sum (List.map_congr_left (l := one.elements) (fun graph _ => rows graph))
  exact transported.trans (allRows.trans (by rw [sum_map_mul_right_integer]; exact (Int.mul_assoc _ _ _).symm))

end ReducibleFlow.Formal

