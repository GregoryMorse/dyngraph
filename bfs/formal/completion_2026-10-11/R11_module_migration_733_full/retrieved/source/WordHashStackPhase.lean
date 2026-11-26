module
public import WordHashStackPrimitive

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashStackPhase
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (Instruction)
open WordHashStackPrimitive (Machine atom initial)
open WordHashPhysicalStack (State)

-- Fixed control: six phases in one finite word, with two data temporaries.
-- Operands and nested WordProgram bodies are read-only input parameters.
def tick {width : Nat} : Instruction → Nat → Machine width → Machine width
  | .push operand,6,state => atom (.source operand) state
  | .push _,5,state => atom .sp state
  | .push _,4,state => atom .store state
  | .push _,3,state => atom .increment state
  | .push _,2,state => atom .assignSP state
  | .pop _,6,state => atom .sp state
  | .pop _,4,state => atom .decrement state
  | .pop _,3,state => atom .assignSP state
  | .pop _,2,state => atom .load state
  | .pop field,1,state => atom (.save field) state
  | .rememberCursor,6,state => atom (.source (.register (.packet false .cursor))) state
  | .rememberCursor,5,state => atom .cursor state
  | .write _ operand,6,state => atom (.source operand) state
  | .write location _,5,state => atom (.register location) state
  | .wordCode code,6,state => atom (.wordBlock code) state
  | .decrementFuel,6,state => atom (.source (.register (.argument .initialized))) state
  | .decrementFuel,5,state => atom .decrementValue state
  | .decrementFuel,4,state => atom (.register (.argument .initialized)) state
  | _,_,state => state

def halt {width : Nat} (base : Nat) : Instruction → Nat → Machine width → Bool
  | .pop _,5,state => decide (state.address.val=base)
  | _,_,_ => false

def run {width : Nat} (base : Nat) (instruction : Instruction)
    (phase : Word width) (state : Machine width) : Machine width :=
  if phase.val=0 then state
  else if halt base instruction phase.val state then state
  else run base instruction (word width (phase.val-1)) (tick instruction phase.val state)
termination_by phase.val
decreasing_by
  rw [word_value width _ (by have hp:=phase.isLt;omega)]
  omega

def execute {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width :=
  if 6<2^width then (run base instruction (word width 6) (initial state)).core
  else WordHashStackPrimitive.execute base instruction state

theorem run_zero {width : Nat} (base : Nat) (instruction : Instruction) (state : Machine width) :
    run base instruction (word width 0) state=state := by
  rw [run,word_value width 0 (by have h:=Nat.two_pow_pos width;omega)]
  rfl

theorem run_succ {width : Nat} (base : Nat) (instruction : Instruction) (n : Nat)
    (hn : n+1<2^width) (state : Machine width) :
    run base instruction (word width (n+1)) state=
      if halt base instruction (n+1) state then state
      else run base instruction (word width n) (tick instruction (n+1) state) := by
  rw [run,word_value width (n+1) hn]
  rw [ite_eq_right (by omega),Nat.add_sub_cancel]

theorem execute_erasure {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    execute base instruction state=WordHashPhysicalStack.directExecute base instruction state := by
  unfold execute
  split
  · rename_i hw
    cases instruction with
    | pop field =>
      by_cases hz : state.sp.val=base <;>
        simp (disch:=omega) only [run_succ,run_zero,Nat.reduceAdd,halt,tick,atom,initial,
          WordHashPhysicalStack.directExecute,hz,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl
    | wordCode code =>
      simp (disch:=omega) only [run_succ,run_zero,Nat.reduceAdd,halt,tick,atom,initial,
        WordHashPhysicalStack.directExecute,WordHashCompiledDispatch.word_erasure,Bool.false_eq_true,ite_false]
      rfl
    | push | rememberCursor | write | decrementFuel =>
      simp (disch:=omega) only [run_succ,run_zero,Nat.reduceAdd,halt,tick,atom,initial,
        WordHashPhysicalStack.directExecute,Bool.false_eq_true,ite_false] <;> rfl
  · exact WordHashStackPrimitive.execute_erasure base instruction state

-- Retained source-work reference: each nonterminal phase has 64 control units.
-- The additional WordProgram count is its source measure. Actual prepared
-- dispatch now executes in tick; its preparation-inclusive charge is separate.
def tickWork {width : Nat} : Instruction → Nat → Machine width → Nat
  | .wordCode code,6,state => 64+(WordHashInteriorStore.charged code state.core.store).2
  | _,_,_ => 64

def profile {width : Nat} (base : Nat) (instruction : Instruction)
    (phase : Word width) (state : Machine width) : Machine width × Nat :=
  if phase.val=0 then (state,4)
  else if halt base instruction phase.val state then (state,64)
  else
    let tail:=profile base instruction (word width (phase.val-1)) (tick instruction phase.val state)
    (tail.1,tickWork instruction phase.val state+tail.2)
termination_by phase.val
decreasing_by
  rw [word_value width _ (by have hp:=phase.isLt;omega)]
  omega

theorem profile_erasure {width : Nat} (base : Nat) (instruction : Instruction)
    (phase : Word width) (state : Machine width) :
    (profile base instruction phase state).1=run base instruction phase state := by
  rw [profile,run]
  split
  · rfl
  · split
    · rfl
    · exact profile_erasure base instruction _ _
termination_by phase.val
decreasing_by
  rw [word_value width _ (by have hp:=phase.isLt;omega)]
  omega

theorem profile_zero {width : Nat} (base : Nat) (instruction : Instruction) (state : Machine width) :
    profile base instruction (word width 0) state=(state,4) := by
  rw [profile,word_value width 0 (by have h:=Nat.two_pow_pos width;omega)]
  rfl

theorem profile_succ {width : Nat} (base : Nat) (instruction : Instruction) (n : Nat)
    (hn : n+1<2^width) (state : Machine width) :
    profile base instruction (word width (n+1)) state=
      if halt base instruction (n+1) state then (state,64)
      else let tail:=profile base instruction (word width n) (tick instruction (n+1) state)
           (tail.1,tickWork instruction (n+1) state+tail.2) := by
  rw [profile,word_value width (n+1) hn]
  rw [ite_eq_right (by omega),Nat.add_sub_cancel]

def instructionProfile {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width × Nat :=
  if 6<2^width then
    let result:=profile base instruction (word width 6) (initial state)
    (result.1.core,result.2+6)
  else WordHashStackPrimitive.instructionProfile base instruction state

theorem instruction_erasure {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    (instructionProfile base instruction state).1=execute base instruction state := by
  simp only [instructionProfile,execute]
  split
  · simp only [profile_erasure]
  · exact WordHashStackPrimitive.instruction_erasure base instruction state

theorem instruction_work_bound {width : Nat} (base : Nat) (instruction : Instruction) (state : State width)
    (hw : 6<2^width) :
    (instructionProfile base instruction state).2≤512*WordHashInteriorUnlinkCost.instructionBound instruction := by
  simp only [instructionProfile,hw,ite_true]
  cases instruction with
  | pop field =>
    by_cases hz : state.sp.val=base <;>
      simp (disch:=omega) only [profile_succ,profile_zero,Nat.reduceAdd,halt,tick,tickWork,atom,initial,hz,
        decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
        WordHashInteriorUnlinkCost.instructionBound] <;> omega
  | wordCode code =>
    have hc:=WordHashInteriorStore.work_bound code state.store
    have hp:=WordHashStackPrimitive.word_bound_positive code
    simp (disch:=omega) only [profile_succ,profile_zero,Nat.reduceAdd,halt,tick,tickWork,atom,initial,
      Bool.false_eq_true,ite_false,WordHashInteriorUnlinkCost.instructionBound]
    omega
  | push | rememberCursor | write | decrementFuel =>
    simp (disch:=omega) only [profile_succ,profile_zero,Nat.reduceAdd,halt,tick,tickWork,
      Bool.false_eq_true,ite_false,WordHashInteriorUnlinkCost.instructionBound] <;> omega

def runInstructions {width : Nat} (base : Nat) : List Instruction → State width → State width
  | [],state => state
  | instruction::rest,state => runInstructions base rest (execute base instruction state)

def runProfile {width : Nat} (base : Nat) : List Instruction → State width → State width × Nat
  | [],state => (state,1)
  | instruction::rest,state =>
    let first:=instructionProfile base instruction state
    let tail:=runProfile base rest first.1
    (tail.1,first.2+tail.2+2)

theorem run_profile_erasure {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (runProfile base code state).1=runInstructions base code state := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [runProfile,runInstructions,ih,instruction_erasure]

theorem run_work_bound {width : Nat} (base : Nat) (code : List Instruction) (state : State width)
    (hw : 6<2^width) : (runProfile base code state).2≤512*WordHashInteriorUnlinkCost.bound code := by
  induction code generalizing state with
  | nil => change 1≤512*1;omega
  | cons instruction rest ih =>
    have hi:=instruction_work_bound base instruction state hw
    have ht:=ih (instructionProfile base instruction state).1
    change (instructionProfile base instruction state).2+(runProfile base rest (instructionProfile base instruction state).1).2+2≤_
    simp only [WordHashInteriorUnlinkCost.bound];omega

end DynamicLexBFS.WordHashStackPhase
