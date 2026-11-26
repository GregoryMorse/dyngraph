module
public import WordHashCommonBackendCPULookupRound

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFuelLoop

def run {State : Type} (step : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).1.2=true → measure (step state).1.1<measure state)
    (state : State) : State × Nat :=
  let checked:=step state
  if checked.1.2 then (checked.1.1,checked.2)
  else
    let returned:=run step measure decreases checked.1.1
    (returned.1,checked.2+returned.2)
termination_by measure state
decreasing_by exact decreases state (by assumption)

theorem equation {State : Type} (step : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).1.2=true → measure (step state).1.1<measure state)
    (state : State) :
    run step measure decreases state=
      let checked:=step state
      if checked.1.2 then (checked.1.1,checked.2)
      else
        let returned:=run step measure decreases checked.1.1
        (returned.1,checked.2+returned.2) := by rw [run]

theorem unique {State : Type} (step : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).1.2=true → measure (step state).1.1<measure state)
    (candidate : State → State × Nat)
    (agrees : ∀ state, candidate state=
      let checked:=step state
      if checked.1.2 then (checked.1.1,checked.2)
      else
        let returned:=candidate checked.1.1
        (returned.1,checked.2+returned.2)) : candidate=run step measure decreases := by
  funext state
  generalize bound : measure state=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    rw [agrees state,equation]
    dsimp only
    split
    · rfl
    · rename_i continuing
      have following:=ih _ (decreases state continuing) (step state).1.1 rfl
      simp only [following]

end DynamicLexBFS.WordHashCommonBackendCPUFuelLoop
