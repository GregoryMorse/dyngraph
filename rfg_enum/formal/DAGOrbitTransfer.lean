module
public import PermutationOrbits
public import DAGLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem iso_walk {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {a b : V} {xs : List V} (walk : Walk E a xs b) :
    Walk F (iso.forward a) (xs.map iso.forward) (iso.forward b) := by
  induction walk with
  | nil => exact Walk.nil
  | cons edge before ih => exact Walk.cons ((iso.edge_iff _ _).mp edge) ih

/-- A longest incoming path exists even without a designated source. -/
theorem dag_depth_attained_from_somewhere (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (target : V) :
    ∃ a xs, Walk E a xs target ∧ xs.length = DAGDepth vertices acyclic target := by
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction target
  intro v ih
  by_cases zero : DAGDepth vertices acyclic v = 0
  · exact ⟨v, [], Walk.nil, zero.symm⟩
  · have positive : 0 < DAGDepth vertices acyclic v := by omega
    obtain ⟨p, edge, depth⟩ := dag_depth_positive_predecessor vertices acyclic positive
    obtain ⟨a, xs, walk, length⟩ := ih p edge
    refine ⟨a, xs ++ [p], walk_append walk (Walk.cons edge Walk.nil), ?_⟩
    simp only [List.length_append, List.length_singleton, length]
    exact depth.symm

theorem dag_depth_automorphism (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (iso : GraphIso E E) (v : V) :
    DAGDepth vertices acyclic (iso.forward v) = DAGDepth vertices acyclic v := by
  obtain ⟨a, xs, longest, length⟩ := dag_depth_attained_from_somewhere vertices acyclic v
  have first := dag_walk_depth_bound vertices acyclic (iso_walk iso longest)
  simp only [List.length_map, length] at first
  obtain ⟨b, ys, other, otherLength⟩ :=
    dag_depth_attained_from_somewhere vertices acyclic (iso.forward v)
  have back := iso_walk iso.symm other
  simp only [GraphIso.symm, iso.left_inverse] at back
  have second := dag_walk_depth_bound vertices acyclic back
  simp only [List.length_map, otherLength] at second
  omega

theorem dag_depth_constant_on_orbit (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (iso : GraphIso E E) {a b : V}
    (same : SamePermutationOrbit iso.labels a b) :
    DAGDepth vertices acyclic a = DAGDepth vertices acyclic b := by
  induction same with
  | refl => rfl
  | @tail p q before step ih =>
    rcases step with next | previous
    · exact ih.trans (next ▸ (dag_depth_automorphism vertices acyclic iso p).symm)
    · exact ih.trans ((congrArg (DAGDepth vertices acyclic) previous).trans
        (dag_depth_automorphism vertices acyclic iso q))

noncomputable def permutationOrbitDepth (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (iso : GraphIso E E) :
    PermutationOrbit iso.labels → Nat :=
  Quotient.lift (DAGDepth vertices acyclic)
    (fun _ _ same => dag_depth_constant_on_orbit vertices acyclic iso same)

theorem permutation_orbit_depth_increases (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (iso : GraphIso E E)
    {C D : PermutationOrbit iso.labels} (edge : PermutationOrbitRelation E iso.labels C D) :
    permutationOrbitDepth vertices acyclic iso C < permutationOrbitDepth vertices acyclic iso D := by
  obtain ⟨a, b, first, second, ab⟩ := edge
  rw [← first, ← second]
  exact dag_depth_edge vertices acyclic ab

theorem permutation_orbit_reach_depth (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (iso : GraphIso E E)
    {C D : PermutationOrbit iso.labels} (path : Reach (PermutationOrbitRelation E iso.labels) C D) :
    permutationOrbitDepth vertices acyclic iso C ≤ permutationOrbitDepth vertices acyclic iso D := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail before edge ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (permutation_orbit_depth_increases vertices acyclic iso edge))

theorem acyclic_implies_orbit_acyclic (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (iso : GraphIso E E) :
    Acyclic (PermutationOrbitRelation E iso.labels) := by
  intro C D edge back
  have increases := permutation_orbit_depth_increases vertices acyclic iso edge
  have returns := permutation_orbit_reach_depth vertices acyclic iso back
  omega

theorem permutation_orbit_acyclic_iff (vertices : FiniteListing V)
    {E : V → V → Prop} (iso : GraphIso E E) :
    Acyclic (PermutationOrbitRelation E iso.labels) ↔ Acyclic E :=
  ⟨orbit_acyclic_implies_acyclic iso.labels,
    fun acyclic => acyclic_implies_orbit_acyclic vertices acyclic iso⟩

theorem acyclic_no_edge_within_permutation_orbit (vertices : FiniteListing V)
    {E : V → V → Prop} (acyclic : Acyclic E) (iso : GraphIso E E)
    {a b : V} (same : SamePermutationOrbit iso.labels a b) : ¬ E a b := by
  intro edge
  have equal := dag_depth_constant_on_orbit vertices acyclic iso same
  have increases := dag_depth_edge vertices acyclic edge
  omega

end ReducibleFlow.Formal

