module
public import CharacterizedCycleModels
public import CycleStockCharacterization

@[expose] public section
namespace ReducibleFlow.Statement

theorem characterized_cycle_specification_iff :
    CharacterizedCardinalCycleSpecification ↔ StockCardinalCycleSpecification := by
  constructor
  · intro h
    exact ⟨stock_cardinal_cycle_package.equations,
      h.normalization stockOperands stock_complete_equations⟩
  · intro h
    refine ⟨stock_complete_equations_exists_unique,?_⟩
    intro producer equations
    have equal := stock_producer_characterization producer |>.mp equations
    subst producer
    exact h.normalization

theorem characterized_cycle_package : CharacterizedCardinalCycleSpecification :=
  characterized_cycle_specification_iff.mpr stock_cardinal_cycle_package

end ReducibleFlow.Statement
