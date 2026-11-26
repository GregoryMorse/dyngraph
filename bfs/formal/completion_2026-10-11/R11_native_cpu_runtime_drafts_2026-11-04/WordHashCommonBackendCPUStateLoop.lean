module
public import WordHashCommonBackendCPUFuelLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStateLoop

def run {State : Type} (step : State → State × Bool) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).2=true → measure (step state).1<measure state) (state : State) : State :=
  let checked:=step state
  if checked.2 then checked.1 else run step measure decreases checked.1
termination_by measure state
decreasing_by exact decreases state (by assumption)

theorem equation {State : Type} (step : State → State × Bool) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).2=true → measure (step state).1<measure state) (state : State) :
    run step measure decreases state=
      let checked:=step state
      if checked.2 then checked.1 else run step measure decreases checked.1 := by rw [run]

theorem unique {State : Type} (step : State → State × Bool) (measure : State → Nat)
    (decreases : ∀ state, ¬(step state).2=true → measure (step state).1<measure state)
    (candidate : State → State)
    (agrees : ∀ state, candidate state=
      let checked:=step state
      if checked.2 then checked.1 else candidate checked.1) : candidate=run step measure decreases := by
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
      exact ih _ (decreases state continuing) (step state).1 rfl

theorem decreases_of_erasure {State : Type} (step : State → State × Bool)
    (charged : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(charged state).1.2=true → measure (charged state).1.1<measure state)
    (same : ∀ state, (charged state).1=step state) (state : State)
    (continuing : ¬(step state).2=true) : measure (step state).1<measure state := by
  rw [←same state] at continuing ⊢
  exact decreases state continuing

theorem erasure {State : Type} (step : State → State × Bool)
    (charged : State → (State × Bool) × Nat) (measure : State → Nat)
    (decreases : ∀ state, ¬(charged state).1.2=true → measure (charged state).1.1<measure state)
    (same : ∀ state, (charged state).1=step state) (state : State) :
    (WordHashCommonBackendCPUFuelLoop.run charged measure decreases state).1=
      run step measure (decreases_of_erasure step charged measure decreases same) state := by
  have equal := unique step measure (decreases_of_erasure step charged measure decreases same)
    (fun current=>(WordHashCommonBackendCPUFuelLoop.run charged measure decreases current).1) (by
      intro current
      rw [WordHashCommonBackendCPUFuelLoop.equation]
      rw [←same current]
      dsimp only
      split <;> rfl)
  exact congrFun equal state

end DynamicLexBFS.WordHashCommonBackendCPUStateLoop
