module
public import SccSourceCutLocalSign

@[expose] public section

/-! Actual root reachability is exactly one source SCC containing the
root. A fixed root makes that SCC a SINGLE fixed permutation orbit. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def UniqueRootSourceComponent (E : V → V → Prop) (root : V) : Prop :=
  Source (Condensation E) (componentOf E root) ∧
    ∀ component, Source (Condensation E) component → component = componentOf E root

theorem source_reachable_start_equal {E : V → V → Prop} {a b : V}
    (source : Source E b) (path : Reach E a b) : a = b := by
  cases path with
  | refl => rfl
  | tail _ edge => exact False.elim (source _ edge)

theorem finite_root_flow_unique_source_component (vertices : FiniteListing V) (E : V → V → Prop) (root : V) :
    Flow E root ↔ UniqueRootSourceComponent E root := by
  constructor
  · intro flow
    have quotientFlow := flow_condensation flow
    refine ⟨?_, fun component source => (source_reachable_start_equal source (quotientFlow component)).symm⟩
    intro component incoming
    exact condensation_acyclic E _ _ incoming (quotientFlow component)
  · intro unique
    apply condensation_flow_lift
    intro component
    obtain ⟨source, sourceValid, reaches⟩ := finite_acyclic_source_reaches (quotientListing vertices (sccSetoid E))
      (condensation_acyclic E) component
    rw [unique.2 source sourceValid] at reaches
    exact reaches

theorem fixed_permutation_orbit_singleton (permutation : LabelIso V V) (root vertex : V)
    (fixed : permutation.forward root = root) :
    permutationOrbitOf permutation vertex = permutationOrbitOf permutation root ↔ vertex = root := by
  constructor
  · intro same
    have path := same_permutation_orbit_symm (permutation_orbit_eq_iff.mp same)
    clear same
    induction path with
    | refl => rfl
    | @tail before next _ step ih =>
      rcases step with nextForward | previousForward
      · exact nextForward.trans ((congrArg permutation.forward ih).trans fixed)
      · apply label_iso_injective permutation
        exact (previousForward.symm.trans ih).trans fixed.symm
  · intro same
    exact congrArg (permutationOrbitOf permutation) same

theorem marked_source_component_fixed (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (root : V) (fixed : permutation.forward root = root) :
    (sccSourceComponentPermutation permutation E invariant).forward (componentOf E root) = componentOf E root := by
  change componentOf E (permutation.forward root) = componentOf E root
  rw [fixed]

theorem marked_source_orbit_component_iff (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (root : V) (fixed : permutation.forward root = root)
    (component : Component E) :
    permutationOrbitOf (sccSourceComponentPermutation permutation E invariant) component =
      sccSourceVertexOrbit permutation E invariant root ↔ component = componentOf E root :=
  fixed_permutation_orbit_singleton _ _ _ (marked_source_component_fixed permutation E invariant root fixed)

theorem marked_source_unique_orbit_reachability (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (fixed : permutation.forward root = root) :
    Flow E root ↔
      Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))
        (sccSourceVertexOrbit permutation E invariant root) ∧
      ∀ orbit, Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant)) orbit →
        orbit = sccSourceVertexOrbit permutation E invariant root := by
  rw [finite_root_flow_unique_source_component vertices E root]
  constructor
  · intro unique
    refine ⟨(permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant) _).mpr unique.1, ?_⟩
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component =>
      intro source
      exact (marked_source_orbit_component_iff permutation E invariant root fixed component).mpr
        (unique.2 component ((permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant) component).mp source))
  · intro unique
    refine ⟨(permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant) _).mp unique.1, ?_⟩
    intro component source
    exact (marked_source_orbit_component_iff permutation E invariant root fixed component).mp
      (unique.2 _ ((permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant) component).mpr source))

end ReducibleFlow.Formal

