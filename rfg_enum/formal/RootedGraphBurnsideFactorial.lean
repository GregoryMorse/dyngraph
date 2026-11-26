module
public import RootedSourceIsomorphism
public import FixedRootPermutationRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_graph_family_burnside_factorial_average (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (rootedGraphFamilyOrbitListing vertices root family).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum /
          Factorial (vertices.elements.length - 1) := by
  simpa only [root_fixing_label_iso_listing_factorial] using
    rooted_graph_family_burnside_average vertices root family stable

theorem actual_simple_reducible_burnside_factorial_average (vertices : FiniteListing V) (root : V) :
    finiteCardinality (simple_orbits_finite vertices.elements vertices.complete root) =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible root edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by
  simpa only [root_fixing_label_iso_listing_factorial] using
    actual_simple_reducible_burnside_average vertices root

theorem actual_loopless_source_burnside_factorial_average (vertices : FiniteListing V) (root : V) :
    (rootedGraphFamilyOrbitListing vertices root (fun edges => Loopless edges ∧ RootedSource root edges)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by
  simpa only [root_fixing_label_iso_listing_factorial] using
    actual_loopless_source_burnside_average vertices root

theorem actual_strong_rooted_burnside_factorial_average (vertices : FiniteListing V) (root : V) :
    (rootedGraphFamilyOrbitListing vertices root
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges root)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by
  simpa only [root_fixing_label_iso_listing_factorial] using
    actual_strong_rooted_burnside_average vertices root

theorem actual_loopless_source_plain_burnside_factorial_average (vertices : FiniteListing V) (root : V) :
    (graphFamilyPlainOrbitListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
          labels.val).elements.length)).sum / Factorial (vertices.elements.length - 1) := by
  simpa only [root_fixing_label_iso_listing_factorial] using
    actual_loopless_source_plain_burnside_average vertices root

end ReducibleFlow.Formal


