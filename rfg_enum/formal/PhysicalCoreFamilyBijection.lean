module
public import PhysicalCorePresentationRecovery

@[expose] public section

/-! BOTH entire fixed-header/physical-mark graph-presentation inverse
maps. The canonical geometry makes the surviving-label core, owner and
every independent inflation coordinate unique. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem physical_core_presentation_core_relation {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    presentation.core.state.relation =
      quotientRelation (physicalCorePresentationGraph presentation).val presentation.frame.label :=
  (single_entry_inflation_quotient presentation.cells presentation.frame.entry_in
    presentation.frame.core_loopless).symm

theorem physical_core_presentation_graph_injective {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (first second : PhysicalCoreFamilyPresentation vertices h marks)
    (same : physicalCorePresentationGraph first = physicalCorePresentationGraph second) : first = second := by
  have recovered := physical_core_presentation_survivors_owner_unique first second same
  have firstRelation := physical_core_presentation_core_relation first
  have secondRelation := physical_core_presentation_core_relation second
  have sameGraph := congrArg Subtype.val same
  cases first with
  | mk core frame verticesEq entryEq cells =>
    cases second with
    | mk other otherFrame otherVerticesEq otherEntryEq otherCells =>
      cases core with
      | mk survivors headerIn marksIn graph markedValid shape =>
        cases other with
        | mk otherSurvivors otherHeaderIn otherMarksIn otherGraph otherMarkedValid otherShape =>
          dsimp only at recovered
          have sameSurvivors := recovered.1
          subst otherSurvivors
          have sameLabel : frame.label = otherFrame.label := funext (fun a => Subtype.ext (recovered.2 a))
          change singleEntryInflationRelation cells = singleEntryInflationRelation otherCells at sameGraph
          have sameQuotient : quotientRelation (singleEntryInflationRelation cells) frame.label =
              quotientRelation (singleEntryInflationRelation otherCells) otherFrame.label := by
            rw [sameGraph, sameLabel]
            rfl
          have sameCoreRelation := firstRelation.trans (sameQuotient.trans secondRelation.symm)
          change graph.val = otherGraph.val at sameCoreRelation
          have sameCore : graph = otherGraph := Subtype.ext sameCoreRelation
          subst otherGraph
          have frameExt : ∀ (core : MarkedStrongState.{u})
              (left right : CanonicalCoreInflationFrame core V),
              left.vertices = right.vertices → left.label = right.label → left.entry = right.entry → left = right := by
            intro core left right sameVertices labels entries
            cases left
            cases right
            cases sameVertices
            cases labels
            cases entries
            rfl
          have sameFrame : frame = otherFrame := frameExt _ frame otherFrame
            (verticesEq.trans otherVerticesEq.symm) sameLabel (entryEq.trans otherEntryEq.symm)
          subst otherFrame
          change singleEntryInflationRelation cells = singleEntryInflationRelation otherCells at sameGraph
          have interfaces : singleEntryInflationDataToGraph frame.entry_in frame.core_loopless cells =
              singleEntryInflationDataToGraph frame.entry_in frame.core_loopless otherCells := Subtype.ext sameGraph
          have sameCells := (single_entry_inflation_data_roundtrip frame.entry_in frame.core_loopless cells).symm.trans
            ((congrArg (singleEntryInflationGraphToData frame.entry_in) interfaces).trans
              (single_entry_inflation_data_roundtrip frame.entry_in frame.core_loopless otherCells))
          subst otherCells
          rfl

theorem physical_core_family_presentation_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    originalPhysicalCorePresentation vertices h marks (physicalCorePresentationGraph presentation) = presentation :=
  physical_core_presentation_graph_injective _ _
    (original_physical_core_presentation_graph_roundtrip vertices h marks (physicalCorePresentationGraph presentation))

noncomputable def physicalCoreFamilyPresentationLabels (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    LabelIso (OriginalMarkedStrongGraph V h marks) (PhysicalCoreFamilyPresentation vertices h marks) where
  forward := originalPhysicalCorePresentation vertices h marks
  backward := physicalCorePresentationGraph
  left_inverse := original_physical_core_presentation_graph_roundtrip vertices h marks
  right_inverse := physical_core_family_presentation_roundtrip

end ReducibleFlow.Formal

