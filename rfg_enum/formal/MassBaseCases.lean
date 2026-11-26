module
public import OuterForestSieve
public import RootedPrueferEncoding
public import OptionalQuotientAggregation

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def singletonSomewhereGraph (root : V) (single : ∀ v, v = root) : SomewhereStrongGraph V :=
  ⟨⟨fun _ _ => False, fun a b => (single a).symm ▸ (single b).symm ▸ Reach.refl,
    fun _ impossible => impossible⟩, root, T1T2Collapse.terminal single (fun _ _ impossible => impossible)⟩

theorem singleton_somewhere_graph_unique (root : V) (single : ∀ v, v = root)
    (graph : SomewhereStrongGraph V) : graph = singletonSomewhereGraph root single := by
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro edge
    have same : a = b := (single a).trans (single b).symm
    exact graph.val.property.2 b (same ▸ edge)
  · exact False.elim

theorem empty_relation_mass_one (vertices : FiniteListing V) (capacity : V → Nat) :
    graphMassWeight vertices capacity (fun _ _ => False) = 1 := by
  classical
  rw [graph_mass_weight_pair_indicator]
  simp only [if_false, product_map_ones]

theorem singleton_header_mass (vertices : FiniteListing V) (size : vertices.elements.length = 1)
    (capacity : V → Nat) : unpointedHeaderMass vertices capacity = 1 := by
  obtain ⟨root, labels⟩ := List.length_eq_one_iff.mp size
  have single : ∀ v, v = root := by
    intro v
    have member := vertices.complete v
    rw [labels] at member
    exact List.mem_singleton.mp member
  let graph := singletonSomewhereGraph root single
  let iso : LabelIso (SomewhereStrongGraph V) Unit :=
    ⟨fun _ => (), fun _ => graph, fun g => (singleton_somewhere_graph_unique root single g).symm,
      fun value => by cases value; rfl⟩
  have transported := weighted_sum_relabel (somewhereStrongGraphListing vertices) unitListing iso
    (fun g => graphMassWeight vertices capacity g.val.val) (fun _ => 1) (by
      intro g
      rw [singleton_somewhere_graph_unique root single g]
      exact empty_relation_mass_one vertices capacity)
  exact transported

theorem unit_capacity_graph_mass (vertices : FiniteListing V) (E : V → V → Prop) :
    graphMassWeight vertices (fun _ => 1) E = 1 := by
  rw [graph_mass_weight_edges]
  exact product_map_ones _

theorem unit_input_existential_count (n : Nat) :
    unpointedHeaderMass (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) = SomewhereStrongNumber n := by
  have weights : ∀ graph : SomewhereStrongGraph (Fin n),
      graphMassWeight (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) graph.val.val = 1 :=
    fun graph => unit_capacity_graph_mass (finListing n) graph.val.val
  unfold unpointedHeaderMass
  rw [show ((somewhereStrongGraphListing (finListing n)).elements.map (fun graph =>
      graphMassWeight (finListing n) (fun _ => 2 ^ (1 : Nat) - 1) graph.val.val)).sum =
      ((somewhereStrongGraphListing (finListing n)).elements.map (fun _ => 1)).sum
      from congrArg List.sum (List.map_congr_left (fun graph _ => weights graph))]
  rw [sum_map_constant, Nat.mul_one]
  exact (cardinality_from_listing _ (somewhereStrongGraphListing (finListing n))).symm

end ReducibleFlow.Formal

