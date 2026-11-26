module
public import CycleFunctionalModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem c_zero_bridge : cZero = electionRationalCycleObservation [] := by rfl
theorem c_one_bridge : cOne = electionRationalCycleObservation electionRationalCycleOne := by
  funext observe
  simp only [cOne, electionRationalCycleObservation, electionRationalCycleOne,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.one_mul, Rat.add_zero]
theorem c_x_bridge : cX = electionRationalCycleObservation electionRationalCycleX := by
  funext observe
  simp only [cX, electionRationalCycleObservation, electionRationalCycleX,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.one_mul, Rat.add_zero]

theorem c_add_bridge (bound : Nat) (tables : List ElectionRationalCycleTable) :
    cAdd bound (tables.map electionRationalCycleObservation) =
      electionRationalCycleObservation (electionRationalCycleAdd bound tables) := by
  funext observe
  rw [election_rational_cycle_ENTIRE_add_observation]
  simp only [cAdd, List.map_map, Function.comp_def]
theorem c_scale_bridge (bound : Nat) (scalar : Rat) (table : ElectionRationalCycleTable) :
    cScale bound scalar (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRationalCycleScale bound table scalar) := by
  funext observe
  exact (election_rational_cycle_ENTIRE_scale_observation bound table scalar observe).symm
theorem c_mul_bridge (bound : Nat) (left right : ElectionRationalCycleTable) :
    cMul bound (electionRationalCycleObservation left) (electionRationalCycleObservation right) =
      electionRationalCycleObservation (electionRationalCycleMul bound left right) := by
  funext observe
  exact (election_rational_cycle_ENTIRE_mul_observation bound left right observe).symm
theorem c_power_bridge (bound : Nat) (table : ElectionRationalCycleTable) (k : Nat) :
    cPower bound (electionRationalCycleObservation table) k =
      electionRationalCycleObservation (electionRationalCyclePower bound table k) := by
  induction k with
  | zero => exact c_one_bridge
  | succ k ih =>
    change cMul bound (cPower bound (electionRationalCycleObservation table) k)
      (electionRationalCycleObservation table) = _
    rw [ih, c_mul_bridge]
    rfl
theorem c_exp_bridge (bound : Nat) (table : ElectionRationalCycleTable) :
    cExp bound (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRationalCycleExp0 bound table) := by
  funext observe
  rw [election_rational_cycle_ENTIRE_literal_exp0_factorial_observation]
  unfold cExp
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [c_power_bridge, native_factorial_eq]
theorem c_adams_bridge (bound period : Nat) (table : ElectionRationalCycleTable) :
    cAdams bound period (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRationalCycleAdams bound table period) := by
  funext observe
  exact (election_rational_cycle_ENTIRE_Adams_observation bound table period observe).symm
theorem c_set_exponent_bridge (bound : Nat) (table : ElectionRationalCycleTable) (k : Nat) :
    cSetExponent bound (electionRationalCycleObservation table) k =
      electionRationalCycleObservation (electionRationalCycleMsetExponentState bound table k) := by
  induction k with
  | zero => exact c_zero_bridge
  | succ k ih =>
    change cAdd bound [cSetExponent bound (electionRationalCycleObservation table) k,
      cScale bound (mkRat 1 (k+1)) (cAdams bound (k+1) (electionRationalCycleObservation table))] = _
    rw [ih, c_adams_bridge, c_scale_bridge]
    change cAdd bound (([_, _] : List ElectionRationalCycleTable).map electionRationalCycleObservation) = _
    rw [c_add_bridge]
    rfl
theorem c_set_bridge (bound : Nat) (table : ElectionRationalCycleTable) :
    cSet bound (electionRationalCycleObservation table) =
      electionRationalCycleObservation (electionRationalCycleMset bound table) := by
  rw [cSet, c_set_exponent_bridge, c_exp_bridge]
  rfl
theorem c_prefix_bridge (bound : Nat) (table : ElectionRationalCycleTable) (word : List Nat) :
    cPrefix bound (electionRationalCycleObservation table) word =
      electionRationalCycleObservation (electionRationalCyclePrefixProduct bound table word) := by
  have run (word : List Nat) (initial : ElectionRationalCycleTable) :
      word.foldl (fun accumulator period =>
        cMul bound accumulator (cAdams bound period (electionRationalCycleObservation table)))
        (electionRationalCycleObservation initial) =
      electionRationalCycleObservation (electionRationalCyclePrefixRun bound
        (fun period => electionRationalCycleAdams bound table period) initial word) := by
    induction word generalizing initial with
    | nil => rfl
    | cons period rest ih =>
      simp only [List.foldl_cons, c_adams_bridge, c_mul_bridge]
      simpa only [electionRationalCyclePrefixRun, List.foldl_cons, c_adams_bridge] using
        ih (electionRationalCycleMul bound initial (electionRationalCycleAdams bound table period))
  unfold cPrefix electionRationalCyclePrefixProduct
  rw [c_one_bridge]
  exact run word _
theorem c_compose_bridge (bound : Nat) (outer inner : ElectionRationalCycleTable) :
    cCompose bound (electionRationalCycleObservation outer) (electionRationalCycleObservation inner) =
      electionRationalCycleObservation (electionRationalCycleCompose bound outer inner) := by
  funext observe
  rw [election_rational_cycle_ENTIRE_compose_observation]
  unfold cCompose
  apply congrArg (electionRationalCycleObservation outer)
  funext word
  rw [c_prefix_bridge]

#print axioms c_compose_bridge
end ReducibleFlow.Statement
