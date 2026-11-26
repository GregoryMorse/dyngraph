module
public import WordHashCommonBackendCPUStateLoop
public import WordHashCommonROMLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMRuntime
open WordHashCommonROMLayout (layout)
open WordHashCommonMetadataMachine (State)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def measure {cfg : WordHashCommonLayout.Layout} (state : State cfg) : Nat := (state.core.registers .fuel).val

def charged (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (State (layout dataWidth reserved) × Bool) × Nat :=
  let checked:=WordHashCommonMetadataMachine.execute (WordHashCommonROMLoop.check (layout dataWidth reserved)) state
  if (checked.1.core.registers .fuel).val=0 then ((checked.1,true),checked.2.length+1)
  else
    let moved:=WordHashCommonMetadataMachine.execute (WordHashCommonROMCycle.program (layout dataWidth reserved)) checked.1
    ((moved.1,false),checked.2.length+1+moved.2.length)

def step (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) : State (layout dataWidth reserved) × Bool :=
  let checked:=WordHashCommonMetadataMachine.run (WordHashCommonROMLoop.check (layout dataWidth reserved)) state
  if (checked.core.registers .fuel).val=0 then (checked,true)
  else (WordHashCommonMetadataMachine.run (WordHashCommonROMCycle.program (layout dataWidth reserved)) checked,false)

theorem step_erasure (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (charged dataWidth reserved state).1=step dataWidth reserved state := by
  simp only [charged,step,WordHashCommonMetadataMachine.execute_erasure]
  split <;> rfl

theorem charged_decreases (dataWidth reserved : Nat) (state : State (layout dataWidth reserved))
    (continuing : ¬(charged dataWidth reserved state).1.2=true) :
    measure (charged dataWidth reserved state).1.1<measure state := by
  have checked:=WordHashCommonROMLoop.check_fuel (layout dataWidth reserved) state
  have moved:=WordHashCommonROMCycle.cycle_fuel dataWidth reserved
    (WordHashCommonMetadataMachine.execute (WordHashCommonROMLoop.check (layout dataWidth reserved)) state).1
  by_cases zero : ((WordHashCommonMetadataMachine.execute (WordHashCommonROMLoop.check (layout dataWidth reserved)) state).1.core.registers .fuel).val=0
  · exact False.elim (continuing (by simp only [charged,zero,ite_true]))
  · simp only [charged,zero,ite_false] at ⊢
    simp only [measure]
    rw [moved,checked]
    have nonzero : (state.core.registers .fuel).val≠0 := by rw [←checked];exact zero
    omega

theorem step_decreases (dataWidth reserved : Nat) (state : State (layout dataWidth reserved))
    (continuing : ¬(step dataWidth reserved state).2=true) :
    measure (step dataWidth reserved state).1<measure state :=
  WordHashCommonBackendCPUStateLoop.decreases_of_erasure (step dataWidth reserved) (charged dataWidth reserved) measure
    (charged_decreases dataWidth reserved) (step_erasure dataWidth reserved) state continuing

def run (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) : State (layout dataWidth reserved) :=
  WordHashCommonBackendCPUStateLoop.run (step dataWidth reserved) measure (step_decreases dataWidth reserved) state

theorem profile_matches (dataWidth reserved : Nat) : WordHashCommonROMLoop.profile dataWidth reserved=
    WordHashCommonBackendCPUFuelLoop.run (charged dataWidth reserved) measure (charged_decreases dataWidth reserved) := by
  apply WordHashCommonBackendCPUFuelLoop.unique
  intro state
  rw [WordHashCommonROMLoop.profile]
  dsimp only [charged]
  split <;> rfl

theorem erasure (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (WordHashCommonROMLoop.profile dataWidth reserved state).1=run dataWidth reserved state := by
  rw [profile_matches]
  exact WordHashCommonBackendCPUStateLoop.erasure (step dataWidth reserved) (charged dataWidth reserved) measure
    (charged_decreases dataWidth reserved) (step_erasure dataWidth reserved) state

end DynamicLexBFS.WordHashCommonROMRuntime
