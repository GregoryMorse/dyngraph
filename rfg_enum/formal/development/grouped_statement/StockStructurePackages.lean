module
public import StockStructureModels
public import CycleStockPackages
public import CardinalStructurePackages

@[expose] public section
namespace ReducibleFlow.Statement

theorem stock_structure_specification_iff : StockStructureSpecification ↔ CardinalStructureSpecification := by
  constructor
  · intro h
    exact ⟨h.rootedStructure,h.everyRootGeometry,h.singleEntryAndReversal,h.edgeBoundAndWitnesses,
      h.decoratedOrbitTransfer,h.ordinarySpecies,h.uniqueEntrySpecies,h.support,h.finiteNetworkRecognition,
      stock_cardinal_cycle_iff.mp h.rootedCycleIndex,h.closedUnpointedCycleIndex⟩
  · intro h
    exact ⟨h.rootedStructure,h.everyRootGeometry,h.singleEntryAndReversal,h.edgeBoundAndWitnesses,
      h.decoratedOrbitTransfer,h.ordinarySpecies,h.uniqueEntrySpecies,h.support,h.finiteNetworkRecognition,
      stock_cardinal_cycle_iff.mpr h.rootedCycleIndex,h.closedUnpointedCycleIndex⟩

theorem stock_structure_package : StockStructureSpecification :=
  stock_structure_specification_iff.mpr cardinal_structure_package

end ReducibleFlow.Statement
