module
public import PopulationRecursivePackages

/-! A unique mathematical specification for the complete level evaluator.
The specification retains every dimension, color budget, return flag and
finite degree/return key. It is not a finite-prefix or output-only test.
The existing implementation is a proved witness, not a supplied count oracle. -/
@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def CompleteLevelRecurrence (values : RecursiveLevelLookup) : Prop :=
  ∀ dimension marks children returned target,
    values dimension marks children returned target =
      populationTowerLevelStep values dimension marks children returned target

theorem complete_level_recurrence_native :
    CompleteLevelRecurrence populationTowerLevelValue :=
  population_tower_recursive_package.{0}.recurrence

theorem complete_level_recurrence_unique (values : RecursiveLevelLookup)
    (equations : CompleteLevelRecurrence values) : values = populationTowerLevelValue := by
  have same (dimension : Nat) : ∀ marks children returned target,
      values dimension marks children returned target =
        populationTowerLevelValue dimension marks children returned target := by
    induction dimension using Nat.strong_induction_on with
    | h dimension ih =>
      intro marks children returned target
      calc
        values dimension marks children returned target =
            populationTowerLevelStep values dimension marks children returned target :=
          equations dimension marks children returned target
        _ = populationTowerLevelStep populationTowerLevelValue dimension marks children returned target :=
          population_tower_recursive_package.{0}.smaller dimension marks children returned target
            values populationTowerLevelValue (by
              intro size smaller a b flag key
              exact ih size smaller a b flag key)
        _ = populationTowerLevelValue dimension marks children returned target :=
          (population_tower_recursive_package.{0}.recurrence dimension marks children returned target).symm
  funext dimension marks children returned target
  exact same dimension marks children returned target

theorem complete_level_recurrence_characterization (values : RecursiveLevelLookup) :
    CompleteLevelRecurrence values ↔ values = populationTowerLevelValue := by
  constructor
  · exact complete_level_recurrence_unique values
  · intro same
    subst values
    exact complete_level_recurrence_native

theorem complete_level_recurrence_exists_unique :
    ∃! values : RecursiveLevelLookup, CompleteLevelRecurrence values :=
  ⟨populationTowerLevelValue, complete_level_recurrence_native,
    fun candidate equations => complete_level_recurrence_unique candidate equations⟩

end ReducibleFlow.Statement
