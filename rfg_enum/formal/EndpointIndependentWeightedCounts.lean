module
public import DegreeEndpointDoubleSingletons
public import EndpointFrameIndependentCounts

@[expose] public section

/-! ENTIRE existing graph products with arbitrary internal integer
weights. This preserves the literal degree masks on each independent
factor, while every unrestricted graph and free edge matrix stays intact. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def endpointSinkWeightedIndependentCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation)
    (weight : StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops → Int) : Int :=
  ((rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected)).elements.map weight).sum *
    (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (sccSourceLoopFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int) *
    (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (invariantSubsetPermutation permutation selected)⟩ : Int)

theorem endpoint_sink_entire_weighted_independent_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation)
    (weight : StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops → Int) :
    ((endpointSinkCutFixedGraphListing vertices permutation loops selected).elements.map
      (fun graph => weight (endpointSinkGraphSplit graph).fst)).sum =
      endpointSinkWeightedIndependentCount vertices permutation loops selected weight := by
  let one := rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected)
  let other := rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (invariantSubsetPermutation permutation selected)
  have transported := weighted_sum_relabel_integer (endpointSinkCutFixedGraphListing vertices permutation loops selected)
    (endpointSinkGraphDataListing vertices permutation loops selected) (endpointSinkGraphLabels permutation loops selected)
    (fun graph => weight (endpointSinkGraphSplit graph).fst) (fun data => weight data.fst) (fun _ => rfl)
  change _ = ((productListing one (productListing other cross)).elements.map (fun data => weight data.fst)).sum at transported
  rw [weighted_product_sum_integer] at transported
  have rows := congrArg List.sum (List.map_congr_left (l := one.elements) (fun graph _ =>
    (finite_listing_constant_integer (productListing other cross) (weight graph)).trans
      (congrArg (fun n : Nat => weight graph * (n : Int))
        (cardinality_product ⟨other⟩ ⟨cross⟩ ⟨productListing other cross⟩))))
  exact transported.trans (rows.trans (by
    rw [sum_map_mul_right_integer, Int.natCast_mul]
    exact (Int.mul_assoc _ _ _).symm))

noncomputable def endpointSourceSinkWeightedIndependentCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation)
    (sourceWeight : StrongSetFixedGraph (invariantSubsetPermutation permutation source) loops → Int)
    (sinkWeight : StrongSetFixedGraph
      (invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
        (endpointSinkInSourceComplement permutation source sink)) loops → Int) : Int :=
  ((rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation source)).elements.map sourceWeight).sum *
    endpointSinkWeightedIndependentCount (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
      (endpointSinkInSourceComplement permutation source sink) sinkWeight *
    (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val)
      (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation source)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩ : Int)

theorem endpoint_source_sink_entire_weighted_independent_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation)
    (disjoint : ∀ v, source.val v → ¬ sink.val v)
    (sourceWeight : StrongSetFixedGraph (invariantSubsetPermutation permutation source) loops → Int)
    (sinkWeight : StrongSetFixedGraph
      (invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
        (endpointSinkInSourceComplement permutation source sink)) loops → Int) :
    ((endpointSourceSinkFixedGraphListing vertices permutation loops source sink).elements.map (fun graph =>
      sourceWeight (endpointSourceSinkGraphSplit disjoint graph).fst *
        sinkWeight (endpointSinkGraphSplit (endpointSourceSinkGraphSplit disjoint graph).snd.fst).fst)).sum =
      endpointSourceSinkWeightedIndependentCount vertices permutation loops source sink sourceWeight sinkWeight := by
  let one := rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation source)
  let other := endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
    (endpointSinkInSourceComplement permutation source sink)
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
  let otherWeight := fun graph => sinkWeight (endpointSinkGraphSplit graph).fst
  have transported := weighted_sum_relabel_integer (endpointSourceSinkFixedGraphListing vertices permutation loops source sink)
    (endpointSourceSinkGraphDataListing vertices permutation loops source sink) (endpointSourceSinkGraphLabels permutation loops source sink disjoint)
    (fun graph => sourceWeight (endpointSourceSinkGraphSplit disjoint graph).fst *
      otherWeight (endpointSourceSinkGraphSplit disjoint graph).snd.fst)
    (fun data => sourceWeight data.fst * otherWeight data.snd.fst) (fun _ => rfl)
  change _ = ((productListing one (productListing other cross)).elements.map
    (fun data => sourceWeight data.fst * otherWeight data.snd.fst)).sum at transported
  rw [weighted_product_sum_integer] at transported
  have rows : ∀ graph, ((productListing other cross).elements.map (fun data => sourceWeight graph * otherWeight data.fst)).sum =
      sourceWeight graph * ((other.elements.map otherWeight).sum * (finiteCardinality ⟨cross⟩ : Int)) := by
    intro graph
    rw [weighted_product_sum_integer]
    have inner := congrArg List.sum (List.map_congr_left (l := other.elements) (fun sinkGraph _ =>
      finite_listing_constant_integer cross (sourceWeight graph * otherWeight sinkGraph)))
    exact inner.trans (by simp only [Int.mul_assoc]; rw [sum_map_mul_left_integer, sum_map_mul_right_integer]; rfl)
  have allRows := congrArg List.sum (List.map_congr_left (l := one.elements) (fun graph _ => rows graph))
  have first := transported.trans (allRows.trans (sum_map_mul_right_integer one.elements
    ((other.elements.map otherWeight).sum * (finiteCardinality ⟨cross⟩ : Int)) sourceWeight))
  have sinkModel := endpoint_sink_entire_weighted_independent_count (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
    (endpointSinkInSourceComplement permutation source sink) sinkWeight
  change (other.elements.map otherWeight).sum = _ at sinkModel
  refine first.trans ?_
  change (one.elements.map sourceWeight).sum * ((other.elements.map otherWeight).sum * (finiteCardinality ⟨cross⟩ : Int)) =
    (one.elements.map sourceWeight).sum *
      endpointSinkWeightedIndependentCount (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
        (endpointSinkInSourceComplement permutation source sink) sinkWeight * (finiteCardinality ⟨cross⟩ : Int)
  rw [sinkModel]
  exact (Int.mul_assoc _ _ _).symm

variable (permutation : LabelIso V V) (loops : Bool) (entry exit : V)
  (frame : EndpointRegionFrame permutation entry exit)
local notation "restPerm" => invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
local notation "restSource" => endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
local notation "restSink" => endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
local notation "sourcePerm" => invariantSubsetPermutation restPerm restSource
local notation "sinkPerm" => invariantSubsetPermutation
  (invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm restSource))
  (endpointSinkInSourceComplement restPerm restSource restSink)

theorem endpoint_frame_entire_weighted_independent_count (vertices : FiniteListing V)
    (isolatedWeight : StrongSetFixedGraph (invariantSubsetPermutation permutation frame.isolated) loops → Int)
    (sourceWeight : StrongSetFixedGraph sourcePerm loops → Int)
    (sinkWeight : StrongSetFixedGraph sinkPerm loops → Int) :
    ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
      (fun graph =>
        let parts := endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph
        let source := endpointSourceSinkGraphSplit (fun v one two => frame.sourceSinkDisjoint v.val one two) parts.snd
        isolatedWeight parts.fst * (sourceWeight source.fst * sinkWeight (endpointSinkGraphSplit source.snd.fst).fst))).sum =
      ((rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation frame.isolated)).elements.map isolatedWeight).sum *
      endpointSourceSinkWeightedIndependentCount (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
        restPerm loops restSource restSink sourceWeight sinkWeight := by
  let one := rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation frame.isolated)
  let other := endpointSourceSinkFixedGraphListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    restPerm loops restSource restSink
  let otherWeight := fun graph =>
    let source := endpointSourceSinkGraphSplit (fun v one two => frame.sourceSinkDisjoint v.val one two) graph
    sourceWeight source.fst * sinkWeight (endpointSinkGraphSplit source.snd.fst).fst
  have transported := weighted_sum_relabel_integer
    (endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated)
    (endpointFourRegionDataListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated)
    (endpointFourRegionLabels permutation loops frame.sourceOnly frame.sinkOnly frame.isolated
      frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint)
    (fun graph => isolatedWeight (endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph).fst *
      otherWeight (endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph).snd)
    (fun data => isolatedWeight data.fst * otherWeight data.snd) (fun _ => rfl)
  change _ = ((productListing one other).elements.map (fun data => isolatedWeight data.fst * otherWeight data.snd)).sum at transported
  rw [weighted_product_sum_integer] at transported
  have rows := congrArg List.sum (List.map_congr_left (l := one.elements)
    (fun graph _ => sum_map_mul_left_integer other.elements (isolatedWeight graph) otherWeight))
  have first := transported.trans (rows.trans (sum_map_mul_right_integer one.elements _ isolatedWeight))
  exact first.trans (congrArg (fun n : Int => (one.elements.map isolatedWeight).sum * n)
    (endpoint_source_sink_entire_weighted_independent_count (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      restPerm loops restSource restSink (fun v one two => frame.sourceSinkDisjoint v.val one two) sourceWeight sinkWeight))

end ReducibleFlow.Formal

