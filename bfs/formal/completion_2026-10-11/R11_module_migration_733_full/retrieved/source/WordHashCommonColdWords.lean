module
public import WordHashCommonPrimitiveCallBudget

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonColdWords
open WordHashLookupPacket (Word word word_value)
open WordHashCommonLayout (Layout width)
open WordHashCommonPrimitive (Machine Program run execute block)

def body (layout : Layout) : Program layout := block
  [.literal .x (word (width layout) 1),.literal .c (word (width layout) 2),
   .binary .multiply .a .a .c,.binary .subtract .fuel .fuel .x]

theorem body_memory (layout : Layout) (state : Machine layout) : (run (body layout) state).memory=state.memory := rfl

theorem body_accumulator (layout : Layout) (state : Machine layout) :
    (run (body layout) state).registers .a=word (width layout) ((state.registers .a).val*2) := by
  simp [body,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate,WordHashCommonWord.multiply,WordHashCommonCode.small_value]

theorem body_fuel (layout : Layout) (state : Machine layout) :
    (run (body layout) state).registers .fuel=word (width layout) ((state.registers .fuel).val-1) := by
  simp [body,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate,WordHashCommonWord.subtract_eq,WordHashCommonCode.small_value]

theorem body_fuel_value (layout : Layout) (state : Machine layout) :
    ((execute (body layout) state).1.registers .fuel).val=(state.registers .fuel).val-1 := by
  rw [WordHashCommonPrimitive.execute_erasure,body_fuel]
  exact word_value _ _ (by have h:=(state.registers .fuel).isLt;omega)

theorem body_length (layout : Layout) (state : Machine layout) : (execute (body layout) state).2.length=5 :=
  WordHashCommonPrimitive.block_length _ _

def loop (layout : Layout) (state : Machine layout) : Machine layout × Nat :=
  if (state.registers .fuel).val=0 then (state,1)
  else
    let moved:=execute (body layout) state
    let tail:=loop layout moved.1
    (tail.1,1+moved.2.length+tail.2)
termination_by (state.registers .fuel).val
decreasing_by rw [body_fuel_value];omega

theorem loop_memory (layout : Layout) (state : Machine layout) : (loop layout state).1.memory=state.memory := by
  rw [loop]
  split
  · rfl
  · rw [loop_memory,WordHashCommonPrimitive.execute_erasure,body_memory]
termination_by (state.registers .fuel).val
decreasing_by rw [body_fuel_value];omega

theorem loop_cost (layout : Layout) (state : Machine layout) : (loop layout state).2=6*(state.registers .fuel).val+1 := by
  rw [loop]
  split
  · rename_i zero
    simp only [zero,Nat.mul_zero,Nat.zero_add]
  · have ih:=loop_cost layout (execute (body layout) state).1
    rw [body_fuel_value] at ih
    change 1+(execute (body layout) state).2.length+(loop layout (execute (body layout) state).1).2=_
    rw [body_length]
    omega
termination_by (state.registers .fuel).val
decreasing_by rw [body_fuel_value];omega

theorem word_eta (layout : Layout) (value : Word (width layout)) : word (width layout) value.val=value :=
  Fin.ext (word_value _ _ value.isLt)

theorem reduced_multiply (layout : Layout) (left right : Nat) :
    word (width layout) ((word (width layout) left).val*right)=word (width layout) (left*right) := by
  apply Fin.ext
  simp only [word,Nat.mul_mod,Nat.mod_mod]

theorem loop_accumulator (layout : Layout) (state : Machine layout) :
    (loop layout state).1.registers .a=word (width layout) ((state.registers .a).val*2^(state.registers .fuel).val) := by
  rw [loop]
  split
  · rename_i zero
    simp only [zero,Nat.pow_zero,Nat.mul_one]
    exact (word_eta layout _).symm
  · rename_i nonzero
    have ih:=loop_accumulator layout (execute (body layout) state).1
    have ha : (execute (body layout) state).1.registers .a=word (width layout) ((state.registers .a).val*2) := by
      rw [WordHashCommonPrimitive.execute_erasure,body_accumulator]
    rw [ha,body_fuel_value,reduced_multiply] at ih
    have hn : (state.registers .fuel).val=((state.registers .fuel).val-1)+1 := by omega
    have hp : 2^(state.registers .fuel).val=2^((state.registers .fuel).val-1)*2 :=
      (congrArg (fun n=>2^n) hn).trans (Nat.pow_succ _ _)
    have he : ((state.registers .a).val*2)*2^((state.registers .fuel).val-1)=
        (state.registers .a).val*2^(state.registers .fuel).val := by
      calc
        _=(state.registers .a).val*(2*2^((state.registers .fuel).val-1)) := Nat.mul_assoc _ _ _
        _=(state.registers .a).val*(2^((state.registers .fuel).val-1)*2) := congrArg _ (Nat.mul_comm _ _)
        _=(state.registers .a).val*2^(state.registers .fuel).val := congrArg _ hp.symm
    exact ih.trans (congrArg (word (width layout)) he)
termination_by (state.registers .fuel).val
decreasing_by rw [body_fuel_value];omega

theorem width_room (layout : Layout) : layout.dataWidth+1≤width layout := by
  dsimp only [width];omega

theorem data_width_value (layout : Layout) : (word (width layout) layout.dataWidth).val=layout.dataWidth :=
  word_value _ _ (Nat.lt_of_lt_of_le (WordHashCompiledDispatch.power_room layout.dataWidth)
    (WordHashCommonWord.power_mono (width_room layout)))

theorem base_fits (layout : Layout) : 2^layout.dataWidth<2^(width layout) := by
  have hp:=Nat.two_pow_pos layout.dataWidth
  have hs : 2^layout.dataWidth<2^(layout.dataWidth+1) := by rw [Nat.pow_succ];omega
  exact Nat.lt_of_lt_of_le hs (WordHashCommonWord.power_mono (width_room layout))

def seed (layout : Layout) : Program layout := block
  [.literal .a (word (width layout) 1),.literal .fuel (word (width layout) layout.dataWidth)]

theorem seed_memory (layout : Layout) (state : Machine layout) : (run (seed layout) state).memory=state.memory := rfl
theorem seed_accumulator (layout : Layout) (state : Machine layout) : (run (seed layout) state).registers .a=word (width layout) 1 := rfl
theorem seed_fuel (layout : Layout) (state : Machine layout) : (run (seed layout) state).registers .fuel=word (width layout) layout.dataWidth := rfl

def finish (layout : Layout) : Program layout := block
  [.literal .x (word (width layout) 1),.binary .subtract .b .a .x]

theorem finish_memory (layout : Layout) (state : Machine layout) : (run (finish layout) state).memory=state.memory := rfl
theorem finish_accumulator (layout : Layout) (state : Machine layout) : (run (finish layout) state).registers .a=state.registers .a := rfl
theorem finish_mask (layout : Layout) (state : Machine layout) :
    (run (finish layout) state).registers .b=word (width layout) ((state.registers .a).val-1) := by
  simp [finish,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,
    WordHashCommonWord.subtract_eq,WordHashCommonCode.small_value]

-- The only width-dependent literal is the SMALL input bit count itself.
-- Powers and masks are produced by executed word operations, not supplied.
def profile (layout : Layout) (state : Machine layout) : Machine layout × Nat :=
  let first:=execute (seed layout) state
  let grown:=loop layout first.1
  let last:=execute (finish layout) grown.1
  (last.1,first.2.length+grown.2+last.2.length)

theorem correct_cost (layout : Layout) (state : Machine layout) :
    (profile layout state).1.memory=state.memory ∧
    (profile layout state).1.registers .a=word (width layout) (2^layout.dataWidth) ∧
    (profile layout state).1.registers .b=word (width layout) (2^layout.dataWidth-1) ∧
    (profile layout state).2=6*layout.dataWidth+6 := by
  let first:=(execute (seed layout) state).1
  let grown:=(loop layout first).1
  have fm : first.memory=state.memory := by dsimp only [first];rw [WordHashCommonPrimitive.execute_erasure,seed_memory]
  have fa : first.registers .a=word (width layout) 1 := by dsimp only [first];rw [WordHashCommonPrimitive.execute_erasure,seed_accumulator]
  have ff : first.registers .fuel=word (width layout) layout.dataWidth := by dsimp only [first];rw [WordHashCommonPrimitive.execute_erasure,seed_fuel]
  have gm : grown.memory=state.memory := (loop_memory layout first).trans fm
  have ga : grown.registers .a=word (width layout) (2^layout.dataWidth) := by
    have ha:=loop_accumulator layout first
    rw [fa,ff,WordHashCommonCode.small_value layout 1 (by decide),data_width_value,Nat.one_mul] at ha
    exact ha
  have gc : (loop layout first).2=6*layout.dataWidth+1 := by rw [loop_cost,ff,data_width_value]
  have sc : (execute (seed layout) state).2.length=2 := WordHashCommonPrimitive.block_length _ _
  have fc : (execute (finish layout) grown).2.length=3 := WordHashCommonPrimitive.block_length _ _
  constructor
  · change (execute (finish layout) grown).1.memory=_
    rw [WordHashCommonPrimitive.execute_erasure,finish_memory,gm]
  · constructor
    · change (execute (finish layout) grown).1.registers .a=_
      rw [WordHashCommonPrimitive.execute_erasure,finish_accumulator,ga]
    · constructor
      · change (execute (finish layout) grown).1.registers .b=_
        rw [WordHashCommonPrimitive.execute_erasure,finish_mask,ga,word_value _ _ (base_fits layout)]
      · change (execute (seed layout) state).2.length+(loop layout first).2+(execute (finish layout) grown).2.length=_
        rw [sc,gc,fc]
        omega

end DynamicLexBFS.WordHashCommonColdWords
