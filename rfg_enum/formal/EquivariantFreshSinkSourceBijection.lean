module
public import FreshSinkSourceBijection
public import EquivariantRootRegionBijection
public import GraphInvariantInventoryClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sink_split_marks_permutation_invariant (permutation : LabelIso V V) {h : V}
    (fixed : permutation.forward h = h) (bits : RootComplement h → Prop) (direct : Bool)
    (invariant : ∀ v, bits v ↔ bits ((fixedRootComplementPermutation permutation h fixed).forward v)) :
    ∀ v, sinkSplitMarks bits direct v ↔ sinkSplitMarks bits direct (permutation.forward v) := by
  intro v
  by_cases same : v = h
  · subst v
    rw [fixed]
  · have nextDifferent := ((fixedRootComplementPredicate permutation h fixed).property v).mp same
    exact (sink_split_marks_proper bits direct ⟨v, same⟩).trans
      ((invariant ⟨v, same⟩).trans (sink_split_marks_proper bits direct ⟨permutation.forward v, nextDifferent⟩).symm)

theorem fresh_sink_relation_permutation_invariant_iff (permutation : LabelIso V V)
    (edges : V → V → Prop) (marks : V → Prop) :
    PermutationInvariant (protectedOptionLabels permutation) (freshSinkRelation edges marks) ↔
      PermutationInvariant permutation edges ∧ (∀ v, marks v ↔ marks (permutation.forward v)) := by
  constructor
  · intro invariant
    exact ⟨fun a b => invariant (some a) (some b), fun v => invariant (some v) none⟩
  · rintro ⟨edgeInvariant, markInvariant⟩ a b
    cases a with
    | none => exact Iff.rfl
    | some a => cases b with
      | none => exact markInvariant a
      | some b => exact edgeInvariant a b

abbrev EquivariantFreshSourceSinkGraph (permutation : LabelIso V V) (h : V) :=
  {graph : FreshSourceSinkGraph V h // PermutationInvariant (protectedOptionLabels permutation) graph.val}

noncomputable def equivariantFreshSourceSinkGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantFreshSourceSinkGraph permutation h) :=
  subtypeListing (freshSourceSinkGraphListing vertices h) _

noncomputable def equivariantFreshSinkGraphToReturnData (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (graph : EquivariantFreshSourceSinkGraph permutation h) :
    EquivariantRootRegionData permutation h fixed × Bool :=
  (⟨(freshSinkGraphToRootReturnData vertices graph.val).fst,
    (fun a b => graph.property (some a) (some b)),
    (fun v => graph.property (some v.val) none)⟩,
    (freshSinkGraphToRootReturnData vertices graph.val).snd)

noncomputable def equivariantReturnDataToFreshSinkGraph (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) (data : EquivariantRootRegionData permutation h fixed × Bool) :
    EquivariantFreshSourceSinkGraph permutation h :=
  ⟨rootReturnDataToFreshSinkGraph vertices nontrivial (data.fst.val, data.snd),
    (fresh_sink_relation_permutation_invariant_iff permutation _ _).mpr
      ⟨data.fst.property.1, sink_split_marks_permutation_invariant permutation fixed
        data.fst.val.val.snd data.snd data.fst.property.2⟩⟩

theorem equivariant_fresh_sink_graph_data_graph (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) (graph : EquivariantFreshSourceSinkGraph permutation h) :
    equivariantReturnDataToFreshSinkGraph vertices permutation fixed nontrivial
      (equivariantFreshSinkGraphToReturnData vertices permutation fixed graph) = graph :=
  Subtype.ext (fresh_sink_graph_data_graph vertices nontrivial graph.val)

theorem equivariant_fresh_sink_data_graph_data (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) (data : EquivariantRootRegionData permutation h fixed × Bool) :
    equivariantFreshSinkGraphToReturnData vertices permutation fixed
      (equivariantReturnDataToFreshSinkGraph vertices permutation fixed nontrivial data) = data := by
  have original := fresh_sink_data_graph_data vertices nontrivial (data.fst.val, data.snd)
  exact Prod.ext (Subtype.ext (congrArg (fun pair : RootRegionData V h × Bool => pair.fst) original))
    (congrArg (fun pair : RootRegionData V h × Bool => pair.snd) original)

noncomputable def equivariantFreshSourceSinkReturnLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) :
    LabelIso (EquivariantFreshSourceSinkGraph permutation h)
      (EquivariantRootRegionData permutation h fixed × Bool) :=
  ⟨equivariantFreshSinkGraphToReturnData vertices permutation fixed,
    equivariantReturnDataToFreshSinkGraph vertices permutation fixed nontrivial,
    equivariant_fresh_sink_graph_data_graph vertices permutation fixed nontrivial,
    equivariant_fresh_sink_data_graph_data vertices permutation fixed nontrivial⟩

theorem equivariant_fresh_source_sink_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) :
    finiteCardinality ⟨equivariantFreshSourceSinkGraphListing vertices permutation h⟩ =
      2 * finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ := by
  let labels := equivariantFreshSourceSinkReturnLabels vertices permutation fixed nontrivial
  have counted := cardinality_bijection ⟨equivariantFreshSourceSinkGraphListing vertices permutation h⟩
    ⟨productListing (equivariantRootRegionDataListing vertices permutation h fixed) boolListing⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨equivariantRootRegionDataListing vertices permutation h fixed⟩ ⟨boolListing⟩,
    cardinality_from_listing ⟨boolListing⟩ boolListing,
    ← equivariant_root_region_data_count vertices permutation h fixed] at counted
  exact counted.trans (Nat.mul_comm _ _)

/-- For a nonempty middle part the direct source-to-sink edge is one
free invariant bit, independent of the invariant W-region data. -/
theorem actual_fresh_source_sink_fixed_region_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (nontrivial : ∃ v, v ≠ h) :
    (rootedGraphInvariantListing (optionListing vertices)
      (fun edges => Loopless edges ∧ RootedSourceSink (some h) none edges)
      (protectedOptionLabels permutation)).elements.length =
      2 * finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ :=
  (cardinality_from_listing ⟨equivariantFreshSourceSinkGraphListing vertices permutation h⟩
    (rootedGraphInvariantListing (optionListing vertices)
      (fun edges => Loopless edges ∧ RootedSourceSink (some h) none edges)
      (protectedOptionLabels permutation))).symm.trans
    (equivariant_fresh_source_sink_count vertices permutation h fixed nontrivial)

end ReducibleFlow.Formal

