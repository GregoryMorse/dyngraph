module
public import TowerRecursiveModels
public import RecursiveLevelSpecification

@[expose] public section
namespace ReducibleFlow.Statement
universe u

theorem tower_level_marginal_native dimension marks children returned selected :
    towerLevelMarginal dimension marks children returned selected=
      recursiveLevelMarginal dimension marks children returned selected := by
  simp only [towerLevelMarginal,recursiveLevelMarginal,tower_level_fuel_eq,recursiveLevelValue]

/-- Whole-contract equivalence: every arbitrary-input physical count,
named coefficient, exact orbit division and recursion/rank law survives. -/
theorem tower_recursive_specification_iff :
    TowerRecursiveSpecification.{u} ↔ RecursiveLevelSpecification.{u} := by
  have values : towerLevelValue=recursiveLevelValue := by
    funext dimension marks children returned target
    exact tower_level_value_eq dimension marks children returned target
  constructor
  · intro h
    constructor
    · simpa only [values,tower_level_step_eq] using h.recurrence
    · simpa only [tower_level_step_eq] using h.smaller
    · simpa only [tower_level_fuel_eq,values] using h.fuel
    · simpa only [values] using h.invalid
    · intro V listing entry marks children ret colors target
      simpa only [values] using h.graph listing colors target
    · simpa only [tower_named_coefficient_eq] using h.named
    · simpa only [tower_root_level_coefficient_eq] using h.root
    · exact h.orbit_positive
    · simpa only [tower_level_marginal_native] using h.exact_division
  · intro h
    constructor
    · simpa only [values,tower_level_step_eq] using h.recurrence
    · simpa only [tower_level_step_eq] using h.smaller
    · simpa only [tower_level_fuel_eq,values] using h.fuel
    · simpa only [values] using h.invalid
    · intro V listing entry marks children ret colors target
      simpa only [values] using h.graph listing colors target
    · simpa only [tower_named_coefficient_eq] using h.named
    · simpa only [tower_root_level_coefficient_eq] using h.root
    · exact h.orbit_positive
    · simpa only [tower_level_marginal_native] using h.exact_division

theorem tower_recursive_package : TowerRecursiveSpecification.{u} :=
  tower_recursive_specification_iff.mpr recursive_level_package

end ReducibleFlow.Statement
