module
public import DegreeEndpointSignedFactorCounts

@[expose] public section

/-! EVERY actual isolated-factor sum: no marks, entry only, exit only,
two distinct ordered marks, or coincident marks. The positive Strong SET
retains all ordinary loops while mandatory physical atoms are loopless. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
  (frame : EndpointRegionFrame permutation entry exit) (vertices : FiniteListing V)
local notation "isolatedPerm" => invariantSubsetPermutation permutation frame.isolated
local notation "isolatedVertices" => subtypeListing vertices frame.isolated.val

noncomputable def degreeEndpointIsolatedFactorSum : Int :=
  ((rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm).elements.map
    (degreeEndpointIsolatedFactorWeight frame)).sum

theorem degree_endpoint_isolated_factor_predicate_count
    (predicate : StrongSetFixedGraph isolatedPerm loops → Prop)
    (equivalent : ∀ graph, degreeEndpointIsolatedFactorGuard frame graph ↔ predicate graph) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (finiteCardinality ⟨subtypeListing
        (rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm) predicate⟩ : Int) := by
  classical
  let graphs := rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm
  have masks : degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (graphs.elements.map (fun graph => if predicate graph then (1 : Int) else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases valid : predicate graph
    · have guard := (equivalent graph).mpr valid
      rw [degreeEndpointIsolatedFactorWeight, ite_eq_left guard]
      exact (ite_eq_left valid).symm
    · have guard : ¬ degreeEndpointIsolatedFactorGuard frame graph := fun witness => valid ((equivalent graph).mp witness)
      rw [degreeEndpointIsolatedFactorWeight, ite_eq_right guard]
      exact (ite_eq_right valid).symm
  exact masks.trans ((weighted_subtype_sum_integer graphs predicate (fun _ => (1 : Int))).symm.trans
    (finite_listing_ones_integer (subtypeListing graphs predicate)))

theorem degree_endpoint_isolated_factor_no_atoms (entryAbsent : ¬ frame.isolated.val entry)
    (exitAbsent : ¬ frame.isolated.val exit) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (finiteCardinality ⟨rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm⟩ : Int) := by
  classical
  have all : ∀ graph : StrongSetFixedGraph isolatedPerm loops, degreeEndpointIsolatedFactorGuard frame graph :=
    fun _ => ⟨fun inside => False.elim (entryAbsent inside), fun inside => False.elim (exitAbsent inside)⟩
  have weights := congrArg List.sum (List.map_congr_left
    (l := (rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm).elements)
    (fun graph _ => (ite_eq_left (all graph) : degreeEndpointIsolatedFactorWeight frame graph = 1)))
  exact weights.trans (finite_listing_ones_integer _)

theorem degree_endpoint_isolated_factor_entry_atom (inside : frame.isolated.val entry)
    (exitAbsent : ¬ frame.isolated.val exit) (fixed : permutation.forward entry = entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing isolatedVertices (fun v => v ≠ ⟨entry, inside⟩)) (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation isolatedPerm ⟨entry, inside⟩ (Subtype.ext fixed))⟩ : Int) := by
  let root : {v // frame.isolated.val v} := ⟨entry, inside⟩
  have guardIff : ∀ graph : StrongSetFixedGraph isolatedPerm loops,
      degreeEndpointIsolatedFactorGuard frame graph ↔ Source graph.val.val root :=
    fun _ => ⟨fun guard => guard.1 inside,
      fun source => ⟨fun _ => source, fun selected => False.elim (exitAbsent selected)⟩⟩
  exact (degree_endpoint_isolated_factor_predicate_count frame vertices (fun graph => Source graph.val.val root) guardIff).trans
    (congrArg (fun n : Nat => (n : Int))
      (degree_discrete_endpoint_whole_graph_count isolatedVertices isolatedPerm loops root (Subtype.ext fixed)))

theorem degree_endpoint_isolated_factor_exit_atom (inside : frame.isolated.val exit)
    (entryAbsent : ¬ frame.isolated.val entry) (fixed : permutation.forward exit = exit) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing isolatedVertices (fun v => v ≠ ⟨exit, inside⟩)) (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation isolatedPerm ⟨exit, inside⟩ (Subtype.ext fixed))⟩ : Int) := by
  let root : {v // frame.isolated.val v} := ⟨exit, inside⟩
  have guardIff : ∀ graph : StrongSetFixedGraph isolatedPerm loops,
      degreeEndpointIsolatedFactorGuard frame graph ↔ Sink graph.val.val root :=
    fun _ => ⟨fun guard => guard.2 inside,
      fun sink => ⟨fun selected => False.elim (entryAbsent selected), fun _ => sink⟩⟩
  exact (degree_endpoint_isolated_factor_predicate_count frame vertices (fun graph => Sink graph.val.val root) guardIff).trans
    (congrArg (fun n : Nat => (n : Int))
      (degree_discrete_sink_whole_graph_count isolatedVertices isolatedPerm loops root (Subtype.ext fixed)))

theorem degree_endpoint_isolated_factor_two_ordered_atoms
    (entryInside : frame.isolated.val entry) (exitInside : frame.isolated.val exit)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) (different : exit ≠ entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      let first : {v // frame.isolated.val v} := ⟨entry, entryInside⟩
      let last : {v // frame.isolated.val v} := ⟨exit, exitInside⟩
      let apart : last ≠ first := fun same => different (congrArg Subtype.val same)
      (finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing (subtypeListing isolatedVertices (fun v => v ≠ first))
          (fun v => v ≠ (⟨last, apart⟩ : RootComplement first))) (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation (fixedRootComplementPermutation isolatedPerm first (Subtype.ext entryFixed))
          ⟨last, apart⟩ (Subtype.ext (Subtype.ext exitFixed)))⟩ : Int) := by
  let first : {v // frame.isolated.val v} := ⟨entry, entryInside⟩
  let last : {v // frame.isolated.val v} := ⟨exit, exitInside⟩
  have apart : last ≠ first := fun same => different (congrArg Subtype.val same)
  have guardIff : ∀ graph : StrongSetFixedGraph isolatedPerm loops,
      degreeEndpointIsolatedFactorGuard frame graph ↔ Source graph.val.val first ∧ Sink graph.val.val last :=
    fun _ => ⟨fun guard => ⟨guard.1 entryInside, guard.2 exitInside⟩,
      fun degrees => ⟨fun _ => degrees.1, fun _ => degrees.2⟩⟩
  exact (degree_endpoint_isolated_factor_predicate_count frame vertices
    (fun graph => Source graph.val.val first ∧ Sink graph.val.val last) guardIff).trans
      (congrArg (fun n : Nat => (n : Int))
        (degree_discrete_two_endpoint_whole_positive_count isolatedVertices isolatedPerm loops first last
          (Subtype.ext entryFixed) (Subtype.ext exitFixed) apart))

theorem degree_endpoint_isolated_factor_coincident_atom (inside : frame.isolated.val entry)
    (same : exit = entry) (fixed : permutation.forward entry = entry) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      (finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing isolatedVertices (fun v => v ≠ ⟨entry, inside⟩)) (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation isolatedPerm ⟨entry, inside⟩ (Subtype.ext fixed))⟩ : Int) := by
  let root : {v // frame.isolated.val v} := ⟨entry, inside⟩
  have guardIff : ∀ graph : StrongSetFixedGraph isolatedPerm loops,
      degreeEndpointIsolatedFactorGuard frame graph ↔ Source graph.val.val root := by
    intro graph
    refine ⟨fun guard => guard.1 inside, fun source => ⟨fun _ => source, ?_⟩⟩
    intro selected
    have rootSame : (⟨exit, selected⟩ : {v // frame.isolated.val v}) = root := Subtype.ext same
    rw [rootSame]
    exact degree_discrete_source_is_sink graph.val.property.2 source
  exact (degree_endpoint_isolated_factor_predicate_count frame vertices (fun graph => Source graph.val.val root) guardIff).trans
    (congrArg (fun n : Nat => (n : Int))
      (degree_discrete_endpoint_whole_graph_count isolatedVertices isolatedPerm loops root (Subtype.ext fixed)))

end ReducibleFlow.Formal

