module
public import TerminalPortMass
public import MassGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sourceEdgeLabels (E : V → V → Prop) (p : V) :
    LabelIso {edge : DirectedEdge E // edge.val.1 = p} {q : V // E p q} where
  forward := fun edge => ⟨edge.val.val.2,
    Eq.mp (congrArg (fun source => E source edge.val.val.2) edge.property) edge.val.property⟩
  backward := fun q => ⟨⟨(p, q.val), q.property⟩, rfl⟩
  left_inverse := fun edge => Subtype.ext (Subtype.ext (Prod.ext edge.property.symm rfl))
  right_inverse := fun _ => rfl

theorem graph_outdegree_row_count (vertices : FiniteListing V) (E : V → V → Prop) (p : V) :
    graphOutDegree vertices E p = (subtypeListing vertices (E p)).elements.length := by
  change selectionSize (edgeListing vertices E).elements (fun edge => edge.val.1 = p) = _
  rw [← selection_size_listing]
  exact bijection_listing_length _ _ (sourceEdgeLabels E p).forward (sourceEdgeLabels E p).backward
    (sourceEdgeLabels E p).left_inverse (sourceEdgeLabels E p).right_inverse

theorem graph_outdegree_unique (vertices : FiniteListing V) (E : V → V → Prop) (p q : V)
    (edge : E p q) (only : ∀ r, E p r → r = q) : graphOutDegree vertices E p = 1 := by
  let labels : LabelIso {r : V // E p r} Unit :=
    ⟨fun _ => (), fun _ => ⟨q, edge⟩,
      fun r => Subtype.ext (only r.val r.property).symm, fun value => by cases value; rfl⟩
  rw [graph_outdegree_row_count]
  exact bijection_listing_length _ unitListing labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem strong_outgoing_to_other {E : V → V → Prop} (strong : Strong E) (p q : V) (different : p ≠ q) :
    ∃ r, E p r := by
  obtain ⟨xs, walk⟩ := reach_has_walk (strong p q)
  cases walk with
  | nil => exact False.elim (different rfl)
  | @cons _ r _ _ edge _ => exact ⟨r, edge⟩

def fanHubTargetLabels (xs : List V) (z : V) :
    LabelIso {q : Option V // fanRelation xs z none q} V where
  forward := fun q => match q with
    | ⟨none, edge⟩ => False.elim edge
    | ⟨some q, _⟩ => q
  backward := fun q => ⟨some q, True.intro⟩
  left_inverse := fun q => by rcases q with ⟨q, edge⟩; cases q with
    | none => exact False.elim edge
    | some q => rfl
  right_inverse := fun _ => rfl

theorem fan_hub_outdegree (vertices : FiniteListing V) (xs : List V) (z : V) :
    graphOutDegree (optionVertexListing vertices) (fanRelation xs z) none = vertices.elements.length := by
  rw [graph_outdegree_row_count]
  exact bijection_listing_length _ vertices (fanHubTargetLabels xs z).forward (fanHubTargetLabels xs z).backward
    (fanHubTargetLabels xs z).left_inverse (fanHubTargetLabels xs z).right_inverse

theorem fan_nonhub_outdegree (vertices : FiniteListing V) {xs : List V} {z : V}
    (order : (xs ++ [z]).Perm vertices.elements) (v : V) :
    graphOutDegree (optionVertexListing vertices) (fanRelation xs z) (some v) = 1 := by
  obtain ⟨q, edge⟩ := strong_outgoing_to_other (fan_relation_strong vertices order) (some v) none (by simp)
  exact graph_outdegree_unique (optionVertexListing vertices) (fanRelation xs z) (some v) q edge
    (fun r other => fan_relation_nonhub_outgoing (order.symm.nodup vertices.nodup) v r q other edge)

/-- The flat fan's source-capacity product is independent of its
Hamiltonian order: the hub has one outgoing edge per old vertex and
every old vertex has exactly one outgoing edge. -/
theorem fan_graph_mass_weight (vertices : FiniteListing V) {xs : List V} {z : V}
    (order : (xs ++ [z]).Perm vertices.elements) (hubWeight : Nat) (weight : V → Nat) :
    graphMassWeight (optionVertexListing vertices) (protectedMass hubWeight weight) (fanRelation xs z) =
      hubWeight ^ vertices.elements.length * (vertices.elements.map weight).prod := by
  have terms : (fun v : Option V => protectedMass hubWeight weight v ^
      graphOutDegree (optionVertexListing vertices) (fanRelation xs z) v) =
      protectedMass (hubWeight ^ vertices.elements.length) weight := by
    funext v
    cases v with
    | none => rw [fan_hub_outdegree]; rfl
    | some v => rw [fan_nonhub_outdegree vertices order v]; exact Nat.pow_one _
  unfold graphMassWeight
  rw [terms]
  have products := weighted_product_relabel (optionVertexListing vertices) (protectedBlockVertices vertices)
    (⟨id, id, fun _ => rfl, fun _ => rfl⟩ : LabelIso (Option V) (Option V))
    (protectedMass (hubWeight ^ vertices.elements.length) weight)
    (protectedMass (hubWeight ^ vertices.elements.length) weight) (fun _ => rfl)
  exact products.trans (by simp only [protectedBlockVertices, List.map_cons, List.map_map,
    List.prod_cons, Function.comp_def, protectedMass])

theorem flat_hub_terminal_graph_weight (vertices : FiniteListing V) (b : V)
    (hubWeight : Nat) (weight : V → Nat) (graph : FlatHubTerminal V b) :
    graphMassWeight (optionVertexListing vertices) (protectedMass hubWeight weight) graph.val =
      hubWeight ^ vertices.elements.length * (vertices.elements.map weight).prod := by
  obtain ⟨order, same⟩ := ordered_fan_graph_surjective vertices b graph
  rw [← same]
  exact fan_graph_mass_weight vertices (ordered_fan_permutation vertices b order) hubWeight weight

/-- The weighted flat part is an actual graph-family sum, evaluated by
the proved Hamiltonian-order bijection and the common fan weight. -/
theorem flat_hub_terminal_mass (vertices : FiniteListing V) (b : V) (hubWeight : Nat) (weight : V → Nat) :
    ((flatHubTerminalListing vertices b).elements.map (fun graph =>
      graphMassWeight (optionVertexListing vertices) (protectedMass hubWeight weight) graph.val)).sum =
      Factorial (vertices.elements.length - 1) *
        (hubWeight ^ vertices.elements.length * (vertices.elements.map weight).prod) := by
  have weights : ((flatHubTerminalListing vertices b).elements.map (fun graph =>
      graphMassWeight (optionVertexListing vertices) (protectedMass hubWeight weight) graph.val)).sum =
      ((flatHubTerminalListing vertices b).elements.map (fun _ =>
        hubWeight ^ vertices.elements.length * (vertices.elements.map weight).prod)).sum :=
    congrArg List.sum (List.map_congr_left (fun graph _ => flat_hub_terminal_graph_weight vertices b hubWeight weight graph))
  rw [weights, sum_map_constant]
  have size := flat_terminal_fan_factorial vertices b
  rw [cardinality_from_listing _ (flatHubTerminalListing vertices b)] at size
  rw [size]

theorem flat_terminal_graph_weight (vertices : FiniteListing V) (weight : V → Nat) {a b : V}
    (graph : FlatTerminalGraph V a b) :
    graphMassWeight vertices weight graph.val = weight a ^ (vertices.elements.length - 1) *
      ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod := by
  classical
  let old := subtypeListing vertices (fun v => v ≠ a)
  have transported := graph_mass_relabel vertices (optionVertexListing old)
    (transportedRelationIso (splitRootLabels a) graph.val) weight
    (protectedMass (weight a) (fun v => weight v.val)) (by
      intro v
      by_cases different : v ≠ a
      · simp [transportedRelationIso, splitRootLabels, splitRootForward, different, protectedMass]
      · have same : v = a := Classical.byContradiction different
        subst v
        simp [transportedRelationIso, splitRootLabels, splitRootForward, protectedMass])
  have factor := flat_hub_terminal_graph_weight old ⟨b, Ne.symm graph.property.1.distinct⟩
    (weight a) (fun v => weight v.val) (flatTerminalForward vertices (Ne.symm graph.property.1.distinct) graph)
  change graphMassWeight (optionVertexListing old) (protectedMass (weight a) (fun v => weight v.val))
    (transportedRelation (splitRootLabels a) graph.val) = _ at factor
  exact transported.trans (factor.trans (by rw [split_root_complement_size]))

theorem flat_terminal_graph_mass_sum (vertices : FiniteListing V) (weight : V → Nat) {a b : V} (away : b ≠ a) :
    ((flatTerminalGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices weight graph.val)).sum =
      Factorial (vertices.elements.length - 2) *
        (weight a ^ (vertices.elements.length - 1) *
          ((subtypeListing vertices (fun v => v ≠ a)).elements.map (fun v => weight v.val)).prod) := by
  have weights := congrArg List.sum (List.map_congr_left (l := (flatTerminalGraphListing vertices a b).elements)
    (fun graph _ => flat_terminal_graph_weight vertices weight graph))
  rw [weights, sum_map_constant]
  have size := flat_terminal_graph_factorial vertices away
  rw [cardinality_from_listing _ (flatTerminalGraphListing vertices a b)] at size
  rw [size]

end ReducibleFlow.Formal

