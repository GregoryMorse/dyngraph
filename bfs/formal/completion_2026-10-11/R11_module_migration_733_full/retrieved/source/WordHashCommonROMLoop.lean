module
public import WordHashCommonROMCycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMLoop
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout)
open WordHashCommonMetadataMachine (State execute)
open WordHashCommonROMObservation (view)

def check (cfg : Layout) : WordHashCommonMetadataMachine.Program cfg :=
  .core (.atom (.literal .next (WordHashLookupPacket.word (width cfg) 0)))

theorem check_length (cfg : Layout) (state : State cfg) : (execute (check cfg) state).2.length=1 := by rfl
theorem check_fuel (cfg : Layout) (state : State cfg) :
    ((execute (check cfg) state).1.core.registers .fuel).val=(state.core.registers .fuel).val := by rfl
theorem check_view (cfg : Layout) (state : State cfg) : view (execute (check cfg) state).1=view state := by
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp [check,WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,view]

theorem check_comparison (cfg : Layout) (state : State cfg) :
    WordHashCommonPrimitive.compare .equal ((execute (check cfg) state).1.core.registers .fuel)
      ((execute (check cfg) state).1.core.registers .next)=decide ((state.core.registers .fuel).val=0) := by
  change decide ((state.core.registers .fuel).val=(WordHashLookupPacket.word (width cfg) 0).val)=_
  rw [WordHashCommonCode.small_value cfg 0 (by decide)]

-- Each iteration loads a zero word, makes the word-fuel equality decision,
-- executes the actual ROM cycle and decreases the actual word register.
def profile (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    State (layout dataWidth reserved) × Nat :=
  let checked:=execute (check (layout dataWidth reserved)) state
  if (checked.1.core.registers .fuel).val=0 then (checked.1,checked.2.length+1)
  else
    let moved:=execute (WordHashCommonROMCycle.program (layout dataWidth reserved)) checked.1
    let tail:=profile dataWidth reserved moved.1
    (tail.1,checked.2.length+1+moved.2.length+tail.2)
termination_by (state.core.registers .fuel).val
decreasing_by
  have hc:=check_fuel (layout dataWidth reserved) state
  have hm:=WordHashCommonROMCycle.cycle_fuel dataWidth reserved (execute (check (layout dataWidth reserved)) state).1
  have nz : (state.core.registers .fuel).val≠0 := by rw [←hc];assumption
  rw [hm,hc]
  omega

theorem profile_bound (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (profile dataWidth reserved state).2≤46*(state.core.registers .fuel).val+2 := by
  have hc:=check_fuel (layout dataWidth reserved) state
  rw [profile]
  split
  · rw [check_length]
    omega
  · have ih:=profile_bound dataWidth reserved
      (execute (WordHashCommonROMCycle.program (layout dataWidth reserved))
        (execute (check (layout dataWidth reserved)) state).1).1
    have hm:=WordHashCommonROMCycle.cycle_fuel dataWidth reserved (execute (check (layout dataWidth reserved)) state).1
    have hb:=WordHashCommonROMCycle.cycle_length dataWidth reserved (execute (check (layout dataWidth reserved)) state).1
    have nz : (state.core.registers .fuel).val≠0 := by rw [←hc];assumption
    rw [hm,hc] at ih
    dsimp only
    rw [check_length]
    omega
termination_by (state.core.registers .fuel).val
decreasing_by
  have hc:=check_fuel (layout dataWidth reserved) state
  have hm:=WordHashCommonROMCycle.cycle_fuel dataWidth reserved (execute (check (layout dataWidth reserved)) state).1
  have nz : (state.core.registers .fuel).val≠0 := by rw [←hc];assumption
  rw [hm,hc]
  omega

theorem profile_finished (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    ((profile dataWidth reserved state).1.core.registers .fuel).val=0 := by
  rw [profile]
  split
  · assumption
  · exact profile_finished dataWidth reserved
      (execute (WordHashCommonROMCycle.program (layout dataWidth reserved))
        (execute (check (layout dataWidth reserved)) state).1).1
termination_by (state.core.registers .fuel).val
decreasing_by
  have hc:=check_fuel (layout dataWidth reserved) state
  have hm:=WordHashCommonROMCycle.cycle_fuel dataWidth reserved (execute (check (layout dataWidth reserved)) state).1
  have nz : (state.core.registers .fuel).val≠0 := by rw [←hc];assumption
  rw [hm,hc]
  omega

end DynamicLexBFS.WordHashCommonROMLoop
