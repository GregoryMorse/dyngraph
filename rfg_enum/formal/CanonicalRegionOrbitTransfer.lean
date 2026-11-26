module
public import DAGOrbitTransfer
public import RegionAutomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def componentListing (vertices : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (Component E) := quotientListing vertices (sccSetoid E)

theorem condensation_orbit_acyclic_iff (vertices : FiniteListing V) {E : V → V → Prop}
    (iso : GraphIso E E) :
    Acyclic (PermutationOrbitRelation (Condensation E) iso.condensation.labels) ↔
      Acyclic (Condensation E) :=
  permutation_orbit_acyclic_iff (componentListing vertices E) iso.condensation

theorem condensation_orbit_acyclic (vertices : FiniteListing V) {E : V → V → Prop}
    (iso : GraphIso E E) :
    Acyclic (PermutationOrbitRelation (Condensation E) iso.condensation.labels) :=
  (condensation_orbit_acyclic_iff vertices iso).mpr (condensation_acyclic E)

theorem region_orbit_no_cross_edge (vertices : FiniteListing V) {E : V → V → Prop}
    (iso : GraphIso E E) {a b : V}
    (different : componentOf E a ≠ componentOf E b)
    (sameOrbit : SamePermutationOrbit iso.condensation.labels (componentOf E a) (componentOf E b)) :
    ¬ E a b := by
  intro edge
  exact acyclic_no_edge_within_permutation_orbit (componentListing vertices E)
    (condensation_acyclic E) iso.condensation sameOrbit ⟨different, a, b, rfl, rfl, edge⟩

theorem condensation_orbit_reachable_iff {E : V → V → Prop} {root : V}
    (iso : GraphIso E E) (fixed : iso.forward root = root) (C : Component E) :
    Reach (PermutationOrbitRelation (Condensation E) iso.condensation.labels)
      (permutationOrbitOf iso.condensation.labels (componentOf E root))
      (permutationOrbitOf iso.condensation.labels C) ↔
        Reach (Condensation E) (componentOf E root) C :=
  permutation_orbit_root_reach_iff iso.condensation (automorphism_root_component_fixed iso fixed)

theorem condensation_orbit_flow {E : V → V → Prop} {root : V}
    (iso : GraphIso E E) (flow : Flow E root) :
    Flow (PermutationOrbitRelation (Condensation E) iso.condensation.labels)
      (permutationOrbitOf iso.condensation.labels (componentOf E root)) := by
  intro orbit
  induction orbit using Quotient.inductionOn with
  | h C => exact reach_projects_permutation_orbits iso.condensation.labels (flow_condensation flow C)

/-- The first four clauses of orbit transfer, on literal SCCs and
literal induced-region return maps. The phase-count clause is separate. -/
theorem canonical_region_orbit_structural_transfer {root : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible root)) (iso : GraphIso graph.val graph.val)
    (fixed : iso.forward root = root) :
    (∀ v, iso.forward ((rootedGraphHeaderPartition vertices graph).owner v) =
      (rootedGraphHeaderPartition vertices graph).owner (iso.forward v)) ∧
    (∀ a b, componentOf graph.val a ≠ componentOf graph.val b →
      SamePermutationOrbit iso.condensation.labels (componentOf graph.val a) (componentOf graph.val b) →
        ¬ graph.val a b) ∧
    (∀ length t, (returns : componentOf graph.val t = componentOf graph.val ((iso.power length).forward t)) →
      (sccReturnAutomorphism (iso.power length) (component_eq_iff.mp returns)).forward
        ⟨(rootedGraphHeaderPartition vertices graph).owner t,
          (assembly_region_at vertices (rooted_graph_canonical_assembly vertices graph) t).member⟩ =
        ⟨(rootedGraphHeaderPartition vertices graph).owner t,
          (assembly_region_at vertices (rooted_graph_canonical_assembly vertices graph) t).member⟩) ∧
    (Acyclic (PermutationOrbitRelation (Condensation graph.val) iso.condensation.labels) ↔
      Acyclic (Condensation graph.val)) ∧
    (∀ C, Reach (PermutationOrbitRelation (Condensation graph.val) iso.condensation.labels)
      (permutationOrbitOf iso.condensation.labels (componentOf graph.val root))
      (permutationOrbitOf iso.condensation.labels C) ↔
        Reach (Condensation graph.val) (componentOf graph.val root) C) := by
  refine ⟨rooted_graph_header_automorphism vertices graph iso fixed,
    fun a b different same => region_orbit_no_cross_edge vertices iso different same,
    ?_, condensation_orbit_acyclic_iff vertices iso,
    condensation_orbit_reachable_iff iso fixed⟩
  intro length t returns
  exact scc_return_automorphism_header_fixed vertices (rooted_graph_canonical_assembly vertices graph)
    (iso.power length) (automorphism_power_root_fixed iso fixed length) (component_eq_iff.mp returns)

end ReducibleFlow.Formal

