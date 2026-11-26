module
public import MarkedSourceCutSigns

@[expose] public section

/-! The ENTIRE marked source-SCC cut sum is the actual Flow indicator.
The root-not-source and multiple-source cases genuinely cancel; no graph
family or finite-order prefix is assumed in the arithmetic sieve. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem marked_source_cut_whole_reach_indicator (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (fixed : permutation.forward root = root) :
    ((markedSccSourceCutListing vertices permutation E root).elements.map
      (markedSccSourceCutSign vertices permutation E invariant root)).sum =
      @ite Int (Flow E root) (Classical.propDecidable _) 1 0 := by
  classical
  rw [marked_source_whole_signed_choices, marked_source_choices_whole_guarded_sieve]
  let source := Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))
  let others := otherSccSourceOrbitListing vertices permutation E invariant root
  have iffFlow := marked_source_unique_orbit_reachability vertices permutation E invariant root fixed
  by_cases flow : Flow E root
  · have unique := iffFlow.mp flow
    have noOther : ¬ SomeHit others.elements (fun orbit => source orbit.val) := by
      intro ⟨orbit, _, valid⟩
      exact orbit.property (unique.2 orbit.val valid)
    rw [ite_eq_left flow, ite_eq_left unique.1, signed_contained_sieve others.nodup, ite_eq_right noOther]
  · rw [ite_eq_right flow]
    by_cases rootSource : source (sccSourceVertexOrbit permutation E invariant root)
    · have another : SomeHit others.elements (fun orbit => source orbit.val) := by
        apply Classical.byContradiction
        intro missing
        apply flow
        apply iffFlow.mpr
        refine ⟨rootSource, ?_⟩
        intro orbit sourceValid
        apply Classical.byContradiction
        intro different
        exact missing ⟨⟨orbit, different⟩, others.complete _, sourceValid⟩
      rw [ite_eq_left rootSource, signed_contained_sieve others.nodup, ite_eq_left another]
    · rw [ite_eq_right rootSource]

end ReducibleFlow.Formal

