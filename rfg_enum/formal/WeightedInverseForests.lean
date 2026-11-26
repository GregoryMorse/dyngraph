module
public import GraphMassWeights

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def expandedEdgeSplit {selected : V → Prop} (data : RawInverseForest V selected)
    (edge : DirectedEdge (expandedForest data)) : Sum {v // selected v} (DirectedEdge data.optional) := by
  classical
  exact if chosen : selected edge.val.2 then Sum.inl ⟨edge.val.2, chosen⟩ else
    Sum.inr ⟨edge.val, edge.property.resolve_left (fun forced => chosen forced.1)⟩

def expandedEdgeMerge {selected : V → Prop} (data : RawInverseForest V selected) :
    Sum {v // selected v} (DirectedEdge data.optional) → DirectedEdge (expandedForest data)
  | .inl v => ⟨(data.forest.parent v.val, v.val), Or.inl ⟨v.property, rfl⟩⟩
  | .inr edge => ⟨edge.val, Or.inr edge.property⟩

theorem expanded_edge_merge_split {selected : V → Prop} (data : RawInverseForest V selected)
    (edge : DirectedEdge (expandedForest data)) : expandedEdgeMerge data (expandedEdgeSplit data edge) = edge := by
  classical
  by_cases chosen : selected edge.val.2
  · have forced := (expanded_forest_compatible data _ _ chosen).mp edge.property
    apply Subtype.ext
    simp only [expandedEdgeSplit, dif_pos chosen, expandedEdgeMerge]
    exact Prod.ext forced.2.symm rfl
  · simp only [expandedEdgeSplit, dif_neg chosen, expandedEdgeMerge]

theorem expanded_edge_split_merge {selected : V → Prop} (data : RawInverseForest V selected)
    (edge : Sum {v // selected v} (DirectedEdge data.optional)) :
    expandedEdgeSplit data (expandedEdgeMerge data edge) = edge := by
  classical
  cases edge with
  | inl v => simp [expandedEdgeMerge, expandedEdgeSplit, v.property]
  | inr edge =>
      have root := (data.rootTargets _ _ edge.property).1
      simp [expandedEdgeMerge, expandedEdgeSplit, root]

noncomputable def expandedEdgeLabels {selected : V → Prop} (data : RawInverseForest V selected) :
    LabelIso (DirectedEdge (expandedForest data)) (Sum {v // selected v} (DirectedEdge data.optional)) :=
  ⟨expandedEdgeSplit data, expandedEdgeMerge data, expanded_edge_merge_split data, expanded_edge_split_merge data⟩

noncomputable def forcedParentWeight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) : Nat :=
  ((subtypeListing vertices selected).elements.map (fun v => capacity (forest.parent v.val))).prod

/-- The forced-arc factor is exactly one capacity of the prescribed
parent per selected nonroot, even when many children share a parent. -/
theorem expanded_forest_edge_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (data : RawInverseForest V selected) :
    graphEdgeWeight vertices capacity (expandedForest data) =
      forcedParentWeight vertices capacity data.forest * graphEdgeWeight vertices capacity data.optional := by
  classical
  let targetWeight : Sum {v // selected v} (DirectedEdge data.optional) → Nat := fun value => match value with
    | .inl v => capacity (data.forest.parent v.val)
    | .inr edge => capacity edge.val.1
  have products := weighted_product_relabel (edgeListing vertices (expandedForest data))
    (sumListing (subtypeListing vertices selected) (edgeListing vertices data.optional))
    (expandedEdgeLabels data) (fun edge => capacity edge.val.1) targetWeight (by
      intro edge
      by_cases chosen : selected edge.val.2
      · have forced := (expanded_forest_compatible data _ _ chosen).mp edge.property
        change capacity edge.val.1 = targetWeight (expandedEdgeSplit data edge)
        simp only [expandedEdgeSplit, dif_pos chosen, targetWeight]
        exact congrArg capacity forced.2
      · change capacity edge.val.1 = targetWeight (expandedEdgeSplit data edge)
        simp only [expandedEdgeSplit, dif_neg chosen, targetWeight])
  change graphEdgeWeight vertices capacity (expandedForest data) = _ at products
  rw [products]
  simp only [sumListing, List.map_append, List.map_map, List.prod_append]
  rfl

theorem expanded_forest_mass_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (data : RawInverseForest V selected) :
    graphMassWeight vertices capacity (expandedForest data) =
      forcedParentWeight vertices capacity data.forest * graphMassWeight vertices capacity data.optional := by
  rw [graph_mass_weight_edges, graph_mass_weight_edges]
  exact expanded_forest_edge_weight vertices capacity data

theorem inverse_forest_header_iff (vertices : FiniteListing V) {selected : V → Prop}
    (data : InverseForestFamily vertices selected) :
    HasUnpointedHeader (expandedForest data.val) ↔
      HasUnpointedHeader (ForestRootGraph (expandedForest data.val) (resolveForestOwners data.val.forest vertices)) :=
  compatible_forest_header_iff vertices data.val.forest (resolveForestOwners data.val.forest vertices)
    (expanded_forest_compatible data.val) (expanded_forest_loopless data.val)
    (compileInverseForest vertices data).property.2.1

def SelectedHeaderGraph (V : Type u) (selected : V → Prop) :=
  {graph : SelectedStrongGraph V selected // HasUnpointedHeader graph.val}

def HeaderInverseForest (vertices : FiniteListing V) (selected : V → Prop) :=
  {data : InverseForestFamily vertices selected //
    HasUnpointedHeader (ForestRootGraph (expandedForest data.val)
      (resolveForestOwners data.val.forest vertices))}

def compileHeaderInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    (data : HeaderInverseForest vertices selected) : SelectedHeaderGraph V selected :=
  ⟨compileInverseForest vertices data.val, (inverse_forest_header_iff vertices data.val).mpr data.property⟩

noncomputable def extractHeaderInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (graph : SelectedHeaderGraph V selected) :
    HeaderInverseForest vertices selected := by
  let data := extractInverseForest vertices proper graph.val
  have original : HasUnpointedHeader (expandedForest data.val) := by
    change HasUnpointedHeader (compileInverseForest vertices data).val
    rw [compile_extract_inverse_forest]
    exact graph.property
  exact ⟨data, (inverse_forest_header_iff vertices data).mp original⟩

theorem compile_extract_header_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (graph : SelectedHeaderGraph V selected) :
    compileHeaderInverseForest vertices (extractHeaderInverseForest vertices proper graph) = graph :=
  Subtype.ext (compile_extract_inverse_forest vertices proper graph.val)

theorem extract_compile_header_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    (proper : ∃ root, ¬ selected root) (data : HeaderInverseForest vertices selected) :
    extractHeaderInverseForest vertices proper (compileHeaderInverseForest vertices data) = data :=
  Subtype.ext (extract_compile_inverse_forest vertices proper data.val)

noncomputable def selectedHeaderGraphListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (SelectedHeaderGraph V selected) := subtypeListing (selectedStrongGraphListing vertices selected) _

noncomputable def headerInverseForestListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (HeaderInverseForest vertices selected) :=
  subtypeListing (inverseForestListing vertices selected proper) _

theorem selected_header_inverse_forest_count (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) :
    finiteCardinality ⟨selectedHeaderGraphListing vertices selected⟩ =
      finiteCardinality ⟨headerInverseForestListing vertices selected proper⟩ :=
  cardinality_bijection _ _ (extractHeaderInverseForest vertices proper) (compileHeaderInverseForest vertices)
    (compile_extract_header_inverse_forest vertices proper) (extract_compile_header_inverse_forest vertices proper)

/-- Exact weighted transport for every proper selected set. This is the
unaggregated inverse-forest side of the paper's mass recurrence. The
Pruefer tree evaluation and leaf-row sieve are separate next obligations. -/
theorem selected_header_inverse_forest_mass (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    ((selectedHeaderGraphListing vertices selected).elements.map
      (fun graph => graphMassWeight vertices capacity graph.val.val)).sum =
      ((headerInverseForestListing vertices selected proper).elements.map (fun data =>
        forcedParentWeight vertices capacity data.val.val.forest *
          graphMassWeight vertices capacity data.val.val.optional)).sum := by
  let labels : LabelIso (SelectedHeaderGraph V selected) (HeaderInverseForest vertices selected) :=
    ⟨extractHeaderInverseForest vertices proper, compileHeaderInverseForest vertices,
      compile_extract_header_inverse_forest vertices proper, extract_compile_header_inverse_forest vertices proper⟩
  apply weighted_sum_relabel _ _ labels
  intro graph
  change graphMassWeight vertices capacity graph.val.val =
    forcedParentWeight vertices capacity (extractRawInverseForest proper graph.val).forest *
      graphMassWeight vertices capacity (extractRawInverseForest proper graph.val).optional
  rw [← extract_expand_graph proper graph.val]
  exact expanded_forest_mass_weight vertices capacity (extractRawInverseForest proper graph.val)

end ReducibleFlow.Formal

