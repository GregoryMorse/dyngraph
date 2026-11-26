module
public import WordHashCommonBackendCPUStateLoop
public import WordHashCommonPrimitiveLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveRuntime
open WordHashCommonLayout (Layout controlAddress)
open WordHashCommonPrimitive (Machine)

def measure (cfg : Layout) (state : Machine cfg) : Nat := (state.memory (controlAddress cfg 2)).val

def charged (cfg : Layout) (state : Machine cfg) : (Machine cfg × Bool) × Nat :=
  let checked:=WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.check cfg) state
  if checked.1.registers .pc=checked.1.registers .next then ((checked.1,true),checked.2.length+1)
  else if (checked.1.registers .fuel).val=0 then ((checked.1,true),checked.2.length+2)
  else
    let moved:=WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.advance cfg) checked.1
    ((moved.1,false),checked.2.length+2+moved.2.length)

def step (cfg : Layout) (state : Machine cfg) : Machine cfg × Bool :=
  let checked:=WordHashCommonPrimitive.run (WordHashCommonPrimitiveLoop.check cfg) state
  if checked.registers .pc=checked.registers .next then (checked,true)
  else if (checked.registers .fuel).val=0 then (checked,true)
  else (WordHashCommonPrimitive.run (WordHashCommonPrimitiveLoop.advance cfg) checked,false)

theorem step_erasure (cfg : Layout) (state : Machine cfg) : (charged cfg state).1=step cfg state := by
  simp only [charged,step,WordHashCommonPrimitive.execute_erasure]
  split
  · rfl
  · split <;> rfl

theorem charged_decreases (cfg : Layout) (state : Machine cfg) (continuing : ¬(charged cfg state).1.2=true) :
    measure cfg (charged cfg state).1.1<measure cfg state := by
  have checked:=WordHashCommonPrimitiveLoop.check_correct cfg state
  have moved:=(WordHashCommonPrimitiveLoop.advance_executed cfg
    (WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.check cfg) state).1).1
  by_cases done : (WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.check cfg) state).1.registers .pc=
      (WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.check cfg) state).1.registers .next
  · exact False.elim (continuing (by simp only [charged,done,ite_true]))
  · by_cases zero : ((WordHashCommonPrimitive.execute (WordHashCommonPrimitiveLoop.check cfg) state).1.registers .fuel).val=0
    · exact False.elim (continuing (by simp only [charged,done,ite_false,zero,ite_true]))
    · simp only [charged,done,ite_false,zero] at ⊢
      simp only [measure]
      rw [moved,WordHashCommonRun.advance_fuel,checked.memory]
      have nonzero : (state.memory (controlAddress cfg 2)).val≠0 := by rw [←checked.fuel];exact zero
      omega

theorem step_decreases (cfg : Layout) (state : Machine cfg) (continuing : ¬(step cfg state).2=true) :
    measure cfg (step cfg state).1<measure cfg state :=
  WordHashCommonBackendCPUStateLoop.decreases_of_erasure (step cfg) (charged cfg) (measure cfg)
    (charged_decreases cfg) (step_erasure cfg) state continuing

def run (cfg : Layout) (state : Machine cfg) : Machine cfg :=
  WordHashCommonBackendCPUStateLoop.run (step cfg) (measure cfg) (step_decreases cfg) state

theorem profile_matches (cfg : Layout) : WordHashCommonPrimitiveLoop.profile cfg=
    WordHashCommonBackendCPUFuelLoop.run (charged cfg) (measure cfg) (charged_decreases cfg) := by
  apply WordHashCommonBackendCPUFuelLoop.unique
  intro state
  rw [WordHashCommonPrimitiveLoop.profile]
  dsimp only [charged]
  split
  · rfl
  · split <;> rfl

theorem erasure (cfg : Layout) (state : Machine cfg) : (WordHashCommonPrimitiveLoop.profile cfg state).1=run cfg state := by
  rw [profile_matches]
  exact WordHashCommonBackendCPUStateLoop.erasure (step cfg) (charged cfg) (measure cfg)
    (charged_decreases cfg) (step_erasure cfg) state

end DynamicLexBFS.WordHashCommonPrimitiveRuntime
