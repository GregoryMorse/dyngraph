module
public import ClosedTowerModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

theorem closed_tower_children_eq plain marks :
    closedTowerChildren plain marks=markedTowerReturnedArithmeticChildCandidates plain marks := rfl

theorem closed_tower_key_eq {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) free proper depth hist :
    closedTowerKey table loop free proper depth hist=towerNumericKeyCoefficient table loop free proper depth hist := by
  simp only [closedTowerKey,towerNumericKeyCoefficient,tower_named_coefficient_eq,recursive_named_graph_count]

theorem closed_tower_term_eq table size marks entry loop depth hist :
    closedTowerTerm table size marks entry loop depth hist=towerNumericTerm table size marks entry loop depth hist := by
  simp only [closedTowerTerm,towerNumericTerm,closed_tower_key_eq]

theorem closed_tower_raw_eq table size marks entry code depth hist :
    closedTowerRaw table size marks entry code depth hist=towerNumericRawTerm table size marks entry code depth hist := by
  simp only [closedTowerRaw,towerNumericRawTerm,closed_tower_term_eq]

theorem closed_tower_numerator_eq table size marks entry sigma arity sing depth hist :
    closedTowerNumerator table size marks entry sigma arity sing depth hist=
      towerNumericNumerator table size marks entry sigma arity sing depth hist := by
  simp only [closedTowerNumerator,towerNumericNumerator,closed_tower_children_eq,
    towerNumericRawTerm,closed_tower_term_eq]

theorem closed_tower_step_eq table size marks entry depth hist :
    closedTowerStep table size marks entry depth hist=towerNumericStep table size marks entry depth hist := by
  simp only [closedTowerStep,towerNumericStep,closed_tower_numerator_eq]

theorem closed_tower_fuel_eq (fuel : Nat) : closedTowerFuel fuel=towerNumericFuel fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change closedTowerStep (closedTowerFuel fuel)=towerNumericStep (towerNumericFuel fuel)
    rw [ih]
    funext size marks entry depth hist
    exact closed_tower_step_eq _ _ _ _ _ _

theorem closed_tower_W_eq : closedTowerW=towerNumericW := by
  funext size marks entry depth hist
  simp only [closedTowerW,towerNumericW,closed_tower_fuel_eq]

theorem closed_tower_root_coefficient_eq {plain proper : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain proper) :
    closedTowerRootCoefficient loop=towerNumericRootCoefficient loop := by
  simp only [closedTowerRootCoefficient,towerNumericRootCoefficient,tower_root_level_coefficient_eq,
    recursive_root_graph_count,closed_tower_W_eq]

theorem closed_tower_root_numerator_eq plain proper sigma arity sing :
    closedTowerRootNumerator plain proper sigma arity sing=towerNumericRootNumerator plain proper sigma arity sing := by
  unfold closedTowerRootNumerator towerNumericRootNumerator
  rw [closed_tower_children_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  have validIff : MarkedTowerReturnedArithmeticLoopCandidateValid (plain+1) proper (sing,sigma,rows) ↔
      MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) := by
    unfold MarkedTowerReturnedArithmeticLoopCandidateValid MarkedTowerRootArithmeticLoopCandidateValid
    dsimp only
    constructor <;> rintro ⟨total,rest⟩ <;> exact ⟨by omega,rest⟩
  by_cases valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows)
  · have returned := validIff.mpr valid
    simp only [returned,valid,dite_true]
    have same : markedTowerReturnedArithmeticLoopFromRaw ⟨(sing,sigma,rows),returned⟩=
        markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩ := rfl
    rw [same,closed_tower_root_coefficient_eq]
  · have returned : ¬ MarkedTowerReturnedArithmeticLoopCandidateValid (plain+1) proper (sing,sigma,rows) :=
      fun accepted => valid (validIff.mp accepted)
    simp only [returned,valid,dite_false]

theorem closed_tower_core_eq plain proper : closedTowerCore plain proper=towerNumericCore plain proper := by
  simp only [closedTowerCore,towerNumericCore,closed_tower_root_numerator_eq]

theorem closed_tower_package : ClosedTowerSpecification := by
  constructor
  · intro size marks entry depth hist
    rw [closed_tower_W_eq,closed_tower_step_eq]
    exact tower_numeric_package.recurrence _ _ _ _ _
  · intro fuel size marks entry depth hist enough
    rw [closed_tower_fuel_eq,closed_tower_W_eq]
    exact tower_numeric_package.fuel _ _ _ _ _ _ enough
  · exact tower_numeric_package.smaller
  · intro C vertices entry marks depth hist
    rw [closed_tower_stock_card,closed_tower_W_eq]
    exact tower_numeric_package.returned vertices entry marks depth hist
  · intro C vertices header marks
    rw [closed_tower_core_eq,closed_tower_pool_native,closed_tower_pool_native]
    exact tower_numeric_package.core vertices header marks
  · intro C vertices header marks sigma arity sing
    dsimp only
    simp only [closed_tower_pool_native]
    intro sigmaBound arityBound singBound
    rw [closed_tower_root_numerator_eq]
    exact tower_numeric_package.rootDivisible vertices header marks sigma arity sing sigmaBound arityBound singBound

end ReducibleFlow.Statement
