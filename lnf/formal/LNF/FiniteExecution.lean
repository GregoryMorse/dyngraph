module

public import LNF.Reducible.Collapse

public section

/-! Kernel-reducible execution of finite programs. The recursive worklist
is evaluated with its proved length bound; equality with the actual
well-founded program is a theorem, rather than a testing assumption. -/

set_option autoImplicit false
namespace LNF
open Reducible
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def checkedWorklistFuel : Nat → (V → V → Bool) → (V → Bool) →
    List V → (V → Bool) → Option (List V)
  | 0, _, _, remaining, pending =>
    if (remaining.filter pending).isEmpty then some [] else none
  | fuel + 1, step, check, remaining, pending =>
    match remaining.filter pending with
    | [] => some []
    | v :: _ =>
      if check v then
        (checkedWorklistFuel fuel step check (without remaining v)
          (addPredecessors step pending v)).map (fun output => v :: output)
      else none

theorem checkedWorklist_eq_fuel (fuel : Nat) (step : V → V → Bool)
    (check : V → Bool) (remaining : List V) (pending : V → Bool)
    (bound : remaining.length ≤ fuel) :
    checkedWorklist step check remaining pending =
      checkedWorklistFuel fuel step check remaining pending := by
  induction fuel generalizing remaining pending with
  | zero =>
    have empty : remaining = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst remaining
    rw [checkedWorklist, checkedWorklistFuel]
    rfl
  | succ fuel ih =>
    rw [checkedWorklist, checkedWorklistFuel]
    cases choice : remaining.filter pending with
    | nil => rfl
    | cons v rest =>
      have present : v ∈ remaining :=
        (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1
      have shorter := without_length_lt remaining v present
      have nextBound : (without remaining v).length ≤ fuel := by omega
      dsimp only
      rw [ih _ _ nextBound]

@[expose] def collectValidateFuel (I : CollectInputs V) : Option (List V) :=
  if allImplies I.vertices I.seeds I.allowed then
    checkedWorklistFuel I.vertices.length (expand I) (checkAt I) I.vertices I.seeds
  else none

theorem collectValidate_eq_fuel (I : CollectInputs V) :
    collectValidate I = collectValidateFuel I := by
  rw [collectValidate, collectValidateFuel, checkedWorklist_eq_fuel]
  exact Nat.le_refl _

@[expose] def collapseStepFuel (I : CollapseInputs V) (state : CollapseState V) (head : V) :
    Option (CollapseState V) :=
  if I.vertices.any (staticSeeds I state head) then
    (collectValidateFuel (staticCollection I state head)).map (captureBody state head)
  else some (markSeedless I state head)

theorem collapseStep_eq_fuel (I : CollapseInputs V) (state : CollapseState V) (head : V) :
    collapseStep I state head = collapseStepFuel I state head := by
  rw [collapseStep, collapseStepFuel, collectValidate_eq_fuel]

@[expose] def collapseStagesFuel (I : CollapseInputs V) : List V → CollapseState V → Option (CollapseState V)
  | [], state => some state
  | head :: rest, state =>
    match collapseStepFuel I state head with
    | none => none
    | some next => collapseStagesFuel I rest next

theorem collapseStages_eq_fuel (I : CollapseInputs V) (order : List V) (state : CollapseState V) :
    collapseStages I order state = collapseStagesFuel I order state := by
  induction order generalizing state with
  | nil => rfl
  | cons head rest ih =>
    rw [collapseStages, collapseStagesFuel, collapseStep_eq_fuel]
    cases collapseStepFuel I state head with
    | none => rfl
    | some next => exact ih next

end LNF
