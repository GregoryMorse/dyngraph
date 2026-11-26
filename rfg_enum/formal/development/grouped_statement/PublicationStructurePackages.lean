module
public import PublicationStructureModels
public import CardinalStructurePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem publication_structure_scope_iff : CardinalStructureSpecification ↔
    PublicationStructureSpecification ∧ StructuralSupportingSpecification := by
  constructor
  · intro h
    constructor
    · exact {
        everyRootGeometry := h.everyRootGeometry
        singleEntryAndReversal := h.singleEntryAndReversal
        edgeBoundAndWitnesses := h.edgeBoundAndWitnesses
        ordinarySpecies := h.ordinarySpecies
        uniqueEntrySpecies := h.uniqueEntrySpecies
        support := h.support
        rootedCycleIndex := h.rootedCycleIndex
        closedUnpointedCycleIndex := h.closedUnpointedCycleIndex
      }
    · exact {
        rootedStructure := h.rootedStructure
        decoratedOrbitTransfer := h.decoratedOrbitTransfer
        finiteNetworkRecognition := h.finiteNetworkRecognition
      }
  · rintro ⟨principal, support⟩
    exact {
      rootedStructure := support.rootedStructure
      everyRootGeometry := principal.everyRootGeometry
      singleEntryAndReversal := principal.singleEntryAndReversal
      edgeBoundAndWitnesses := principal.edgeBoundAndWitnesses
      decoratedOrbitTransfer := support.decoratedOrbitTransfer
      ordinarySpecies := principal.ordinarySpecies
      uniqueEntrySpecies := principal.uniqueEntrySpecies
      support := principal.support
      finiteNetworkRecognition := support.finiteNetworkRecognition
      rootedCycleIndex := principal.rootedCycleIndex
      closedUnpointedCycleIndex := principal.closedUnpointedCycleIndex
    }

theorem publication_structure_package : PublicationStructureSpecification :=
  (publication_structure_scope_iff.mp cardinal_structure_package).1

theorem structural_supporting_package : StructuralSupportingSpecification :=
  (publication_structure_scope_iff.mp cardinal_structure_package).2

end ReducibleFlow.Statement
