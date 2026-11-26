module
public import PhysicalCorePresentationCode

@[expose] public section

/-! The ENTIRE original marked strong graph count as the independent
finite sum over actual surviving-label cores and exact owner frames.
Every term is the proved literal W/nonempty-outgoing-subset product. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def originalMarkedStrongGraphListing (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    FiniteListing (OriginalMarkedStrongGraph V h marks) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

theorem inflation_data_degree_count {core : MarkedStrongState.{u}} {W : Type u}
    (frame : CanonicalCoreInflationFrame core W) :
    finiteCardinality ⟨inflationDataListing frame⟩ =
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationPhysicalCellListing frame q).elements.length *
        (2 ^ (inflationPhysicalCellListing frame q).elements.length - 1) ^
          graphOutDegree core.vertices core.relation q)).prod := by
  let labels := canonicalInflationFiberDataLabels frame
  have same := cardinality_bijection ⟨canonicalInflationFiberListing frame⟩ ⟨inflationDataListing frame⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact same.symm.trans (canonical_inflation_fiber_degree_count frame)

/-- Independent indexing count before expanding each cell fiber. Both
whole graph/presentation maps and both presentation/index maps are used. -/
theorem original_marked_strong_independent_code_count (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    finiteCardinality ⟨originalMarkedStrongGraphListing vertices h marks⟩ =
      finiteCardinality ⟨physicalCorePresentationCodeListing vertices h marks⟩ := by
  exact cardinality_bijection ⟨originalMarkedStrongGraphListing vertices h marks⟩
    ⟨physicalCorePresentationCodeListing vertices h marks⟩
    (fun graph => physicalCorePresentationToCode (originalPhysicalCorePresentation vertices h marks graph))
    (fun code => physicalCorePresentationGraph (physicalCorePresentationFromCode code))
    (by intro graph; rw [physical_core_presentation_code_roundtrip, original_physical_core_presentation_graph_roundtrip])
    (by intro code; rw [physical_core_family_presentation_roundtrip, physical_core_presentation_from_code_roundtrip])

/-- Complete original-family core reduction count. The physical header
and every mark survive; no original graph or frame is counted twice. -/
theorem original_marked_strong_physical_core_sum (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    finiteCardinality ⟨originalMarkedStrongGraphListing vertices h marks⟩ =
      ((physicalCoreDescriptorListing vertices h marks).elements.map (fun core =>
        ((physicalCoreOwnerListing core).elements.map (fun owner =>
          (core.state.vertices.elements.map (fun q =>
            StrongRootNumber (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length *
            (2 ^ (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length - 1) ^
              graphOutDegree core.state.vertices core.state.relation q)).prod)).sum)).sum := by
  have whole := original_marked_strong_independent_code_count vertices h marks
  have outer := cardinality_sigma (physicalCoreDescriptorListing vertices h marks)
    (fun core => ⟨sigmaListing (physicalCoreOwnerListing core)
      (fun owner => inflationDataListing (physicalCoreOwnerFrame core owner))⟩)
    ⟨physicalCorePresentationCodeListing vertices h marks⟩
  apply whole.trans (outer.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  have inner := cardinality_sigma (physicalCoreOwnerListing core)
    (fun owner => ⟨inflationDataListing (physicalCoreOwnerFrame core owner)⟩)
    ⟨sigmaListing (physicalCoreOwnerListing core)
      (fun owner => inflationDataListing (physicalCoreOwnerFrame core owner))⟩
  apply inner.trans
  exact congrArg List.sum (List.map_congr_left (fun owner _ => inflation_data_degree_count
    (physicalCoreOwnerFrame core owner)))

end ReducibleFlow.Formal

