module
public import WordHashCommonBootstrap

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveLoop
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width controlAddress)
open WordHashCommonPrimitive (Machine Program Register block run execute bound)

def saveFuel (layout : Layout) : Program layout := block [.literal .x (controlAddress layout 2),.load .fuel .x]
def consumeFuel (layout : Layout) : Program layout := block
  [.literal .x (controlAddress layout 2),.literal .z (word (width layout) 1),.binary .subtract .fuel .fuel .z,.store .x .fuel]
def advance (layout : Layout) : Program layout :=
  .sequence (saveFuel layout) (.sequence (WordHashCommonBootstrap.program layout) (consumeFuel layout))

theorem saved_memory (layout : Layout) (state : Machine layout) : (run (saveFuel layout) state).memory=state.memory := rfl
theorem saved_fuel (layout : Layout) (state : Machine layout) :
    (run (saveFuel layout) state).registers .fuel=state.memory (controlAddress layout 2) := rfl

theorem consume_memory (layout : Layout) (state : Machine layout) :
    (run (consumeFuel layout) state).memory=WordHashCommonRAM.write state.memory (controlAddress layout 2)
      (WordHashCommonWord.subtract (state.registers .fuel) (word (width layout) 1)) := by
  simp [consumeFuel,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate]

theorem advance_memory (layout : Layout) (state : Machine layout) :
    (run (advance layout) state).memory=WordHashCommonRun.advance layout state.memory := by
  let saved:=run (saveFuel layout) state
  let stepped:=run (WordHashCommonBootstrap.program layout) saved
  have hm : stepped.memory=WordHashCommonCode.step layout state.memory :=
    (WordHashCommonBootstrap.program_correct layout saved).trans (congrArg (WordHashCommonCode.step layout) (saved_memory layout state))
  have hf : stepped.registers .fuel=state.memory (controlAddress layout 2) :=
    (WordHashCommonPrimitive.run_preserves .fuel (WordHashCommonBootstrap.program layout) saved
      (WordHashCommonBootstrap.program_preserves_fuel layout)).trans (saved_fuel layout state)
  change (run (consumeFuel layout) stepped).memory=_
  rw [consume_memory,hm,hf]
  rfl

theorem advance_bound (layout : Layout) : bound (advance layout)=78 := by
  simp only [advance,saveFuel,consumeFuel,bound,WordHashCommonBootstrap.program_bound,WordHashCommonPrimitive.block_bound,
    WordHashCommonPrimitive.listBound,WordHashCommonPrimitive.atomBound]

theorem advance_executed (layout : Layout) (state : Machine layout) :
    (execute (advance layout) state).1.memory=WordHashCommonRun.advance layout state.memory ∧
      (execute (advance layout) state).2.length≤78 := by
  constructor
  · rw [WordHashCommonPrimitive.execute_erasure];exact advance_memory layout state
  · exact Nat.le_trans (WordHashCommonPrimitive.executed_bound (advance layout) state) (Nat.le_of_eq (advance_bound layout))

def check (layout : Layout) : Program layout := block
  [.literal .x (controlAddress layout 0),.load .pc .x,.literal .x (controlAddress layout 1),.load .next .x,
   .literal .x (controlAddress layout 2),.load .fuel .x,.literal .z (word (width layout) 0)]

structure Checked (layout : Layout) (before after : Machine layout) : Prop where
  memory : after.memory=before.memory
  pc : after.registers .pc=before.memory (controlAddress layout 0)
  stop : after.registers .next=before.memory (controlAddress layout 1)
  fuel : after.registers .fuel=before.memory (controlAddress layout 2)

theorem check_correct (layout : Layout) (state : Machine layout) : Checked layout state (execute (check layout) state).1 := by
  rw [WordHashCommonPrimitive.execute_erasure]
  constructor <;> simp [check,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem check_length (layout : Layout) (state : Machine layout) : (execute (check layout) state).2.length=7 :=
  WordHashCommonPrimitive.block_length _ _

-- The two decisions are literal common-word equality and zero comparisons.
-- The returned count consists of the actual primitive traces and those tests.
def profile (layout : Layout) (state : Machine layout) : Machine layout × Nat :=
  let checked:=execute (check layout) state
  if checked.1.registers .pc=checked.1.registers .next then (checked.1,checked.2.length+1)
  else if (checked.1.registers .fuel).val=0 then (checked.1,checked.2.length+2)
  else
    let moved:=execute (advance layout) checked.1
    let tail:=profile layout moved.1
    (tail.1,checked.2.length+2+moved.2.length+tail.2)
termination_by (state.memory (controlAddress layout 2)).val
decreasing_by
  have hc:=check_correct layout state
  have ha:=(advance_executed layout (execute (check layout) state).1).1
  have nonzero : (state.memory (controlAddress layout 2)).val≠0 := by
    rw [←hc.fuel]
    assumption
  rw [ha,WordHashCommonRun.advance_fuel,hc.memory]
  omega

theorem profile_erasure (layout : Layout) (state : Machine layout) :
    (profile layout state).1.memory=WordHashCommonRun.run layout state.memory := by
  have hc:=check_correct layout state
  have ha:=(advance_executed layout (execute (check layout) state).1).1
  rw [profile,WordHashCommonRun.run]
  simp only [hc.pc,hc.stop,hc.fuel]
  split
  · exact hc.memory
  · split
    · exact hc.memory
    · rw [profile_erasure,ha,hc.memory]
termination_by (state.memory (controlAddress layout 2)).val
decreasing_by
  have hc:=check_correct layout state
  have ha:=(advance_executed layout (execute (check layout) state).1).1
  rw [ha,WordHashCommonRun.advance_fuel,hc.memory]
  omega

theorem profile_done (layout : Layout) (state : Machine layout)
    (done : state.memory (controlAddress layout 0)=state.memory (controlAddress layout 1)) :
    (profile layout state).2=8 := by
  have hc:=check_correct layout state
  rw [profile]
  simp only [hc.pc,hc.stop,ite_eq_left done,check_length]

theorem profile_next (layout : Layout) (state : Machine layout)
    (notdone : state.memory (controlAddress layout 0)≠state.memory (controlAddress layout 1))
    (nonzero : (state.memory (controlAddress layout 2)).val≠0) :
    (profile layout state).2=9+(execute (advance layout) (execute (check layout) state).1).2.length+
      (profile layout (execute (advance layout) (execute (check layout) state).1).1).2 := by
  have hc:=check_correct layout state
  rw [profile]
  simp only [hc.pc,hc.stop,hc.fuel,ite_eq_right notdone,ite_eq_right nonzero,check_length]

theorem profile_path {layout : Layout} (rom : WordHashWideMachine.ROM layout.dataWidth layout.addressWidth)
    (count : Nat) (fits : count≤layout.length) (stop fuel : Word layout.addressWidth)
    {n : Nat} {initial final : WordHashCommonRAM.Typed layout}
    (path : WordHashWideMachine.Path rom (fun pc=>pc.val<count) n initial final)
    (outside : ∀ pc,pc.val<count → pc≠stop) (finished : final.pc=stop) (enough : n≤fuel.val)
    {machine : Machine layout} (h : WordHashCommonRAM.Rep layout machine.memory initial)
    (loaded : WordHashCommonRun.ProgramLoaded layout machine.memory rom count)
    (hs : machine.memory (controlAddress layout 1)=WordHashCommonRAM.control layout stop)
    (hf : machine.memory (controlAddress layout 2)=WordHashCommonRAM.control layout fuel) :
    (profile layout machine).2≤87*n+8 := by
  induction path generalizing fuel machine with
  | nil state =>
    have done : machine.memory (controlAddress layout 0)=machine.memory (controlAddress layout 1) := by rw [h.pc,hs,finished]
    rw [profile_done layout machine done]
    omega
  | @cons n state final here tail ih =>
    have active : state.pc.val<layout.length := Nat.lt_of_lt_of_le here fits
    have notdone : machine.memory (controlAddress layout 0)≠machine.memory (controlAddress layout 1) := by
      rw [h.pc,hs]
      intro same
      exact outside state.pc here (WordHashCommonWord.embed_injective _ same)
    have nonzero : (machine.memory (controlAddress layout 2)).val≠0 := by rw [hf];change fuel.val≠0;omega
    let checked:=(execute (check layout) machine).1
    let moved:=(execute (advance layout) checked).1
    have hc:=check_correct layout machine
    have hm : moved.memory=WordHashCommonRun.advance layout machine.memory :=
      (advance_executed layout checked).1.trans (congrArg (WordHashCommonRun.advance layout) hc.memory)
    have cell:=loaded state.pc here
    have hr:=WordHashCommonStep.step_correct h active rom cell
    have hg:=WordHashCommonRun.program_transport fits (WordHashCommonPersistence.step_code h active (rom state.pc) cell) loaded
    have nextRep : WordHashCommonRAM.Rep layout moved.memory (WordHashWideMachine.step rom state) := by
      rw [hm]
      exact WordHashCommonRun.write_control_rep hr 2 (by decide) (by decide) _
    have nextLoaded : WordHashCommonRun.ProgramLoaded layout moved.memory rom count := by
      rw [hm]
      exact WordHashCommonRun.program_transport fits (WordHashCommonRun.write_control_code layout
        (WordHashCommonCode.step layout machine.memory) 2 (by decide) _) hg
    have nextStop : moved.memory (controlAddress layout 1)=WordHashCommonRAM.control layout stop := by
      rw [hm,WordHashCommonRun.advance,WordHashCommonRAM.write_other _ _ _ _
        (WordHashCommonPersistence.control_ne layout 1 2 (by decide) (by decide) (by decide)),
        WordHashCommonPersistence.step_control h active (rom state.pc) cell 1 (by decide) (by decide),hs]
    have nextFuel : moved.memory (controlAddress layout 2)=WordHashCommonRAM.control layout (word layout.addressWidth (fuel.val-1)) := by
      rw [hm,WordHashCommonRun.advance,WordHashCommonRAM.write_same,hf,WordHashCommonRun.control_decrement]
    have hv : (word layout.addressWidth (fuel.val-1)).val=fuel.val-1 :=
      WordHashLookupPacket.word_value _ _ (by have h:=fuel.isLt;omega)
    have ht:=ih _ finished (by rw [hv];omega) nextRep nextLoaded nextStop nextFuel
    have ha:=(advance_executed layout checked).2
    rw [profile_next layout machine notdone nonzero]
    change 9+(execute (advance layout) checked).2.length+(profile layout moved).2≤_
    omega

end DynamicLexBFS.WordHashCommonPrimitiveLoop
