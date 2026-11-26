module

public import LNF.Reducible.RepairQueryTrace
public import LNF.Reducible.FiniteRepairExecution

public section

/-! Kernel evaluation of the SAME query/body trace with DERIVED rank and
remaining-length fuel. These are execution equalities for all valid before
states, not alternative repair semantics, desired output certificates or
claims that timestamp distances are runtime cost parameters. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def checkedWorklistTraceFuel : Nat → (V → V → Bool) → (V → Bool) → List V → (V → Bool) → List V × Option (List V)
  | 0, _, _, remaining, pending => if (remaining.filter pending).isEmpty then ([], some []) else ([], none)
  | fuel + 1, step, check, remaining, pending =>
    match remaining.filter pending with
    | [] => ([], some [])
    | node :: _ =>
      if check node then
        let tail := checkedWorklistTraceFuel fuel step check (without remaining node) (addPredecessors step pending node)
        (node :: tail.1, tail.2.map (fun output => node :: output))
      else ([node], none)

theorem checkedWorklistTrace_eq_fuel (fuel : Nat) (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) (bound : remaining.length ≤ fuel) :
    checkedWorklistTrace step check remaining pending = checkedWorklistTraceFuel fuel step check remaining pending := by
  induction fuel generalizing remaining pending with
  | zero =>
    have empty : remaining = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
    subst remaining
    rw [checkedWorklistTrace, checkedWorklistTraceFuel]
    rfl
  | succ fuel ih =>
    rw [checkedWorklistTrace, checkedWorklistTraceFuel]
    cases choice : remaining.filter pending with
    | nil => rfl
    | cons node rest =>
      by_cases passes : check node = true
      · simp only [if_pos passes]
        have shortened := without_length_lt remaining node ((List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1)
        have tail := ih (without remaining node) (addPredecessors step pending node) (by omega)
        rw [tail]
      · simp only [if_neg passes]

@[expose] def collectAttemptTraceFuel (I : CollectInputs V) : List V × Option (List V) :=
  if allImplies I.vertices I.seeds I.allowed then
    checkedWorklistTraceFuel I.vertices.length (expand I) (checkAt I) I.vertices I.seeds
  else ([], none)

theorem collectAttemptTrace_eq_fuel (I : CollectInputs V) : collectAttemptTrace I = collectAttemptTraceFuel I := by
  unfold collectAttemptTrace collectAttemptTraceFuel
  by_cases allowed : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos allowed]
    exact checkedWorklistTrace_eq_fuel _ _ _ _ _ (Nat.le_refl _)
  · simp only [if_neg allowed]

@[expose] def repairQueryTraceFuel (I : CollapseInputs V) (headers : V → Option V) :
    List V → Overlay V → List (Option V × List V) × Option (Overlay V)
  | [], overlay => ([], some overlay)
  | head :: rest, overlay =>
    if I.vertices.any (repairSeedsFuel I headers overlay head) then
      let collection := dynamicCollectionFuel I headers overlay head (repairSeedsFuel I headers overlay head)
      let popped := (collectAttemptTraceFuel collection).1
      match collectValidateFuel collection with
      | none => ([(some head, popped)], none)
      | some body =>
        let tail := repairQueryTraceFuel I headers rest (writeBody overlay head body)
        ((some head, popped) :: tail.1, tail.2)
    else
      let tail := repairQueryTraceFuel I headers rest overlay
      ((some head, []) :: tail.1, tail.2)

theorem repairQueryTrace_eq_fuel (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) :
    repairQueryTrace I registered headers candidates overlay proper = repairQueryTraceFuel I headers candidates overlay := by
  induction candidates generalizing overlay with
  | nil => rfl
  | cons head rest ih =>
    have seeds : repairSeeds I headers overlay proper head = repairSeedsFuel I headers overlay head :=
      funext (repairSeeds_eq_fuel I headers overlay proper head)
    have collection : repairCollection I headers overlay proper head =
        dynamicCollectionFuel I headers overlay head (repairSeedsFuel I headers overlay head) := by
      change dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head) = _
      rw [dynamicCollection_eq_fuel, seeds]
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairQueryTrace_rejected I registered headers head rest overlay proper seeded collected, repairQueryTraceFuel]
        rw [← seeds, if_pos seeded]
        dsimp only
        have status : collectValidateFuel (dynamicCollectionFuel I headers overlay head (repairSeeds I headers overlay proper head)) = none := by
          rw [← collectValidate_eq_fuel, ← dynamicCollection_eq_fuel I headers overlay proper head (repairSeeds I headers overlay proper head)]
          exact collected
        rw [status]
        rw [collectAttemptTrace_eq_fuel, collection, ← seeds]
      | some body =>
        rw [repairQueryTrace_collected I registered headers head rest overlay proper seeded body collected, repairQueryTraceFuel]
        rw [← seeds, if_pos seeded]
        dsimp only
        have status : collectValidateFuel (dynamicCollectionFuel I headers overlay head (repairSeeds I headers overlay proper head)) = some body := by
          rw [← collectValidate_eq_fuel, ← dynamicCollection_eq_fuel I headers overlay proper head (repairSeeds I headers overlay proper head)]
          exact collected
        rw [status]
        have pops : (collectAttemptTraceFuel
            (dynamicCollectionFuel I headers overlay head (repairSeeds I headers overlay proper head))).1 = body := by
          rw [← collectAttemptTrace_eq_fuel, ← dynamicCollection_eq_fuel I headers overlay proper head (repairSeeds I headers overlay proper head)]
          exact collectAttemptTrace_success_pops _ collected
        rw [pops]
        have tail := ih (writeBody overlay head body) (dynamic_collect_preserves_proper I registered headers overlay proper head collected)
        rw [tail]
    · rw [repairQueryTrace_seedless I registered headers head rest overlay proper seeded, repairQueryTraceFuel, ← seeds, if_neg seeded]
      rw [ih overlay proper]

end LNF.Reducible
