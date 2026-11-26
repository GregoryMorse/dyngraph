module
public import EndpointProfileInverseIdentities

@[expose] public section

/-! BOTH entire Strong SET/source-cut and two independent Strong SET
population maps. No cross edge survives, and actual signed side is retained. -/
namespace ReducibleFlow.Formal

variable {V : Type}

abbrev StrongSetSourceCutPopulation (permutation : LabelIso V V) (loops : Bool) :=
  (graph : StrongSetFixedGraph permutation loops) × SccSourceInvariantCut permutation graph.val.val

abbrev StrongSetSplitPopulation (permutation : LabelIso V V) (loops : Bool) :=
  (selected : InvariantPredicate permutation) ×
    (StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops ×
      StrongSetFixedGraph (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops)

theorem strong_set_source_cut_population_ext (first second : StrongSetSourceCutPopulation permutation loops)
    (graphSame : first.fst.val.val = second.fst.val.val) (selectedSame : first.snd.val = second.snd.val) : first = second := by
  rcases first with ⟨graph, cut⟩
  rcases second with ⟨other, otherCut⟩
  have same : graph = other := Subtype.ext (Subtype.ext graphSame)
  cases same
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext selectedSame))

theorem strong_set_source_cut_no_exit {E : V → V → Prop} (discrete : SccDiscrete E)
    {selected : V → Prop} (cut : SccSourceCut E selected) : ∀ a b, selected a → ¬ selected b → ¬ E a b := by
  intro a b inside outside edge
  exact outside (scc_source_cut_backward_reach cut.2 (discrete a b edge).2 inside)

def strongSetSourceCutSplit {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetSourceCutPopulation permutation loops) : StrongSetSplitPopulation permutation loops := by
  classical
  let selected := data.snd.val
  have noExit := strong_set_source_cut_no_exit data.fst.val.property.2 data.snd.property
  have complementDiscrete : SccDiscrete (inducedRelation data.fst.val.val (fun v => ¬ selected.val v)) := by
    intro a b edge
    exact (scc_source_cut_induced_scc_iff (fun x y first last => noExit x y (Classical.byContradiction (fun outside => first outside)) last) a b).mpr
      (data.fst.val.property.2 a.val b.val edge)
  refine ⟨selected,
    ⟨⟨inducedRelation data.fst.val.val selected.val,
      ((scc_source_loop_family_cut_iff loops data.fst.val.val selected.val).mp data.fst.val.property.1).1,
      data.snd.property.1⟩, sccSourceInducedInvariant data.fst.property selected⟩,
    ⟨⟨inducedRelation data.fst.val.val (fun v => ¬ selected.val v),
      ((scc_source_loop_family_cut_iff loops data.fst.val.val selected.val).mp data.fst.val.property.1).2,
      complementDiscrete⟩, sccSourceInducedInvariant data.fst.property (complementInvariantPredicate permutation selected)⟩⟩

noncomputable def strongSetSourceCutJoin {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetSplitPopulation permutation loops) : StrongSetSourceCutPopulation permutation loops := by
  let joined := endpointIsolatedGraphJoin (data.snd.fst,
    ⟨⟨data.snd.snd.val.val, data.snd.snd.val.property.1⟩, data.snd.snd.property⟩)
  have leftEdges : inducedRelation joined.val.val.val data.fst.val = data.snd.fst.val.val :=
    ggf_cut_join_left (ggfInvariantCutForget (endpointIsolatedGraphGgfData
      (data.snd.fst, ⟨⟨data.snd.snd.val.val, data.snd.snd.val.property.1⟩, data.snd.snd.property⟩)))
  have rightEdges : inducedRelation joined.val.val.val (fun v => ¬ data.fst.val v) = data.snd.snd.val.val :=
    ggf_cut_join_right (ggfInvariantCutForget (endpointIsolatedGraphGgfData
      (data.snd.fst, ⟨⟨data.snd.snd.val.val, data.snd.snd.val.property.1⟩, data.snd.snd.property⟩)))
  have leftDiscrete : SccDiscrete (inducedRelation joined.val.val.val data.fst.val) := by
    rw [leftEdges]
    exact data.snd.fst.val.property.2
  have rightDiscrete : SccDiscrete (inducedRelation joined.val.val.val (fun v => ¬ data.fst.val v)) := by
    rw [rightEdges]
    exact data.snd.snd.val.property.2
  have discrete : SccDiscrete joined.val.val.val := by
    classical
    intro a b edge
    by_cases first : data.fst.val a
    · have last : data.fst.val b := Classical.byContradiction (fun outside => joined.property.2.2 a b first outside edge)
      have internal := leftDiscrete ⟨a, first⟩ ⟨b, last⟩ edge
      exact ⟨reach_map Subtype.val (fun _ _ arc => arc) internal.1,
        reach_map Subtype.val (fun _ _ arc => arc) internal.2⟩
    · have last : ¬ data.fst.val b := fun inside => joined.property.1.2 a b first inside edge
      have internal := rightDiscrete ⟨a, first⟩ ⟨b, last⟩ edge
      exact ⟨reach_map Subtype.val (fun _ _ arc => arc) internal.1,
        reach_map Subtype.val (fun _ _ arc => arc) internal.2⟩
  exact ⟨⟨⟨joined.val.val.val, joined.val.val.property, discrete⟩, joined.val.property⟩,
    ⟨data.fst, joined.property.1⟩⟩

theorem strong_set_source_cut_join_split {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetSourceCutPopulation permutation loops) : strongSetSourceCutJoin (strongSetSourceCutSplit data) = data := by
  let original : EndpointIsolatedFixedGraph permutation loops data.snd.val :=
    ⟨⟨⟨data.fst.val.val, data.fst.val.property.1⟩, data.fst.property⟩,
      data.snd.property, data.snd.property.1,
      strong_set_source_cut_no_exit data.fst.val.property.2 data.snd.property⟩
  have inverse := endpoint_isolated_graph_join_split original
  exact strong_set_source_cut_population_ext _ _ (congrArg (fun graph => graph.val.val.val) inverse) rfl

theorem strong_set_source_cut_split_join {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetSplitPopulation permutation loops) : strongSetSourceCutSplit (strongSetSourceCutJoin data) = data := by
  refine Sigma.ext (show (strongSetSourceCutSplit (strongSetSourceCutJoin data)).fst = data.fst from rfl) ?_
  apply heq_of_eq
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact ggf_cut_join_left (ggfInvariantCutForget (endpointIsolatedGraphGgfData
      (data.snd.fst, ⟨⟨data.snd.snd.val.val, data.snd.snd.val.property.1⟩, data.snd.snd.property⟩)))
  · apply Subtype.ext
    apply Subtype.ext
    exact ggf_cut_join_right (ggfInvariantCutForget (endpointIsolatedGraphGgfData
      (data.snd.fst, ⟨⟨data.snd.snd.val.val, data.snd.snd.val.property.1⟩, data.snd.snd.property⟩)))

noncomputable def strongSetSourceCutLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (StrongSetSourceCutPopulation permutation loops) (StrongSetSplitPopulation permutation loops) where
  forward := strongSetSourceCutSplit
  backward := strongSetSourceCutJoin
  left_inverse := strong_set_source_cut_join_split
  right_inverse := strong_set_source_cut_split_join

noncomputable def strongSetSourceCutPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (StrongSetSourceCutPopulation permutation loops) :=
  sigmaListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation)
    (fun graph => sccSourceInvariantCutListing vertices permutation graph.val.val)

noncomputable def strongSetSplitPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    FiniteListing (StrongSetSplitPopulation permutation loops) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    productListing (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
      (invariantSubsetPermutation permutation selected))
      (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))

end ReducibleFlow.Formal

