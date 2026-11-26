module
public import CharacterizedStructureModels
public import CharacterizedCyclePackages
public import CardinalStructurePackages

@[expose] public section
namespace ReducibleFlow.Statement

theorem characterized_structure_specification_iff :
    CharacterizedStructureSpecification ↔ CardinalStructureSpecification := by
  constructor
  · intro h
    exact ⟨h.rootedStructure,h.everyRootGeometry,h.singleEntryAndReversal,h.edgeBoundAndWitnesses,
      h.decoratedOrbitTransfer,h.ordinarySpecies,h.uniqueEntrySpecies,h.support,h.finiteNetworkRecognition,
      stock_cardinal_cycle_iff.mp (characterized_cycle_specification_iff.mp h.rootedCycleIndex),h.closedUnpointedCycleIndex⟩
  · intro h
    exact ⟨h.rootedStructure,h.everyRootGeometry,h.singleEntryAndReversal,h.edgeBoundAndWitnesses,
      h.decoratedOrbitTransfer,h.ordinarySpecies,h.uniqueEntrySpecies,h.support,h.finiteNetworkRecognition,
      characterized_cycle_specification_iff.mpr (stock_cardinal_cycle_iff.mpr h.rootedCycleIndex),h.closedUnpointedCycleIndex⟩

theorem characterized_structure_package : CharacterizedStructureSpecification :=
  characterized_structure_specification_iff.mpr cardinal_structure_package

end ReducibleFlow.Statement
