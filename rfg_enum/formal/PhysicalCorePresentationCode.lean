module
public import PhysicalCoreDescriptorListings

@[expose] public section

/-! Whole presentation ↔ independent finite core/owner/cell indices.
This exposes the exact Sigma cardinality sum without extra frame choices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PhysicalCorePresentationCode (vertices : FiniteListing V) (h : V) (marks : V → Prop) :=
  Sigma (fun core : PhysicalCoreDescriptor vertices h marks =>
    Sigma (fun owner : PhysicalCoreOwner core =>
      SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label
        (physicalCoreOwnerFrame core owner).entry))

def physicalCoreFrameOwner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : PhysicalCoreOwner presentation.core :=
  ⟨presentation.frame.label, (by
    intro q
    have sectionEq := presentation.frame.entry_in q
    rw [presentation.entryEq] at sectionEq
    exact sectionEq), (by
    intro q absent a same
    have singleton := presentation.frame.noninflatable_singleton q absent a same
    rw [presentation.entryEq] at singleton
    exact singleton)⟩

theorem physical_core_owner_frame_reconstructs {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    physicalCoreOwnerFrame presentation.core (physicalCoreFrameOwner presentation) = presentation.frame := by
  cases presentation with
  | mk core frame verticesEq entryEq cells =>
    cases frame with
    | mk otherVertices label entry entryIn singleton loopless shape =>
      dsimp only at verticesEq entryEq
      cases verticesEq
      cases entryEq
      rfl

noncomputable def physicalCorePresentationToCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : PhysicalCorePresentationCode vertices h marks := by
  refine ⟨presentation.core, physicalCoreFrameOwner presentation, ?_⟩
  rw [physical_core_owner_frame_reconstructs]
  exact presentation.cells

noncomputable def physicalCorePresentationFromCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCorePresentationCode vertices h marks) : PhysicalCoreFamilyPresentation vertices h marks :=
  ⟨code.fst, physicalCoreOwnerFrame code.fst code.snd.fst, rfl, rfl, code.snd.snd⟩

theorem physical_core_presentation_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    physicalCorePresentationFromCode (physicalCorePresentationToCode presentation) = presentation := by
  cases presentation with
  | mk core frame verticesEq entryEq cells =>
    cases frame with
    | mk otherVertices label entry entryIn singleton loopless shape =>
      dsimp only at verticesEq entryEq
      cases verticesEq
      cases entryEq
      rfl

theorem physical_core_presentation_from_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCorePresentationCode vertices h marks) :
    physicalCorePresentationToCode (physicalCorePresentationFromCode code) = code := by
  rcases code with ⟨core, ⟨label, fixes, singleton⟩, cells⟩
  rfl

noncomputable def physicalCorePresentationCodeListing (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    FiniteListing (PhysicalCorePresentationCode vertices h marks) :=
  sigmaListing (physicalCoreDescriptorListing vertices h marks) (fun core =>
    sigmaListing (physicalCoreOwnerListing core) (fun owner => inflationDataListing (physicalCoreOwnerFrame core owner)))

end ReducibleFlow.Formal

