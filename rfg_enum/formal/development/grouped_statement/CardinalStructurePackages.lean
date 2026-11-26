module
public import CardinalStructureModels
public import CardinalCyclePackages
public import CompactStructurePackages

@[expose] public section
namespace ReducibleFlow.Statement

/-- The normalization preserves every field of the complete subject. -/
theorem cardinal_structure_specification_iff :
    CardinalStructureSpecification ↔ CompactStructureSpecification := by
  constructor
  · intro h
    exact ⟨h.rootedStructure, h.everyRootGeometry, h.singleEntryAndReversal,
      h.edgeBoundAndWitnesses, h.decoratedOrbitTransfer, h.ordinarySpecies,
      h.uniqueEntrySpecies, h.support, h.finiteNetworkRecognition,
      cardinal_cycle_specification_iff.mp h.rootedCycleIndex,
      cardinal_bare_unpointed_specification_iff.mp h.closedUnpointedCycleIndex⟩
  · intro h
    exact ⟨h.rootedStructure, h.everyRootGeometry, h.singleEntryAndReversal,
      h.edgeBoundAndWitnesses, h.decoratedOrbitTransfer, h.ordinarySpecies,
      h.uniqueEntrySpecies, h.support, h.finiteNetworkRecognition,
      cardinal_cycle_specification_iff.mpr h.rootedCycleIndex,
      cardinal_bare_unpointed_specification_iff.mpr h.closedUnpointedCycleIndex⟩

theorem cardinal_structure_package : CardinalStructureSpecification :=
  cardinal_structure_specification_iff.mpr compact_structure_package

end ReducibleFlow.Statement
