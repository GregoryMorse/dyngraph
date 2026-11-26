module
public import PopulationClosedTowerPackages
public import ClosedTowerPackages

@[expose] public section
namespace ReducibleFlow.Statement

/-- Every one of the original six closed-tower clauses survives the
shared population arithmetic, not merely the final core sequence. -/
theorem population_closed_tower_specification_iff :
    PopulationClosedTowerSpecification ↔ ClosedTowerSpecification := by
  have stock : populationClosedTowerW=closedTowerW :=
    population_closed_tower_W_eq.trans closed_tower_W_eq.symm
  have fuel : populationClosedTowerFuel=closedTowerFuel := by
    funext n
    exact (population_closed_tower_fuel_eq n).trans (closed_tower_fuel_eq n).symm
  have step : populationClosedTowerStep=closedTowerStep := by
    funext table size marks entry depth hist
    exact (population_closed_tower_step_eq table size marks entry depth hist).trans
      (closed_tower_step_eq table size marks entry depth hist).symm
  have core : populationClosedTowerCore=closedTowerCore := by
    funext plain proper
    exact (population_closed_tower_core_eq plain proper).trans (closed_tower_core_eq plain proper).symm
  have numerator : populationClosedTowerRootNumerator=closedTowerRootNumerator := by
    funext plain proper sigma arity sing
    exact (population_closed_tower_root_numerator_eq plain proper sigma arity sing).trans
      (closed_tower_root_numerator_eq plain proper sigma arity sing).symm
  constructor
  · intro h
    constructor
    · simpa only [stock,step] using h.recurrence
    · simpa only [stock,fuel] using h.fuel
    · exact h.smaller
    · intro C vertices entry marks depth hist
      simpa only [stock] using h.returned vertices entry marks depth hist
    · intro C vertices header marks
      simpa only [core] using h.core vertices header marks
    · intro C vertices header marks sigma arity sing
      simpa only [numerator] using h.rootDivisible vertices header marks sigma arity sing
  · intro h
    constructor
    · simpa only [stock,step] using h.recurrence
    · simpa only [stock,fuel] using h.fuel
    · exact h.smaller
    · intro C vertices entry marks depth hist
      simpa only [stock] using h.returned vertices entry marks depth hist
    · intro C vertices header marks
      simpa only [core] using h.core vertices header marks
    · intro C vertices header marks sigma arity sing
      simpa only [numerator] using h.rootDivisible vertices header marks sigma arity sing

end ReducibleFlow.Statement
