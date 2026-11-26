module
public import WordHashPhysicalStackBase
public import WordHashCompiledDispatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashStackPrimitive
open WordHashLookupPacket
open WordHashPhysicalStack (State)
open WordHashInteriorUnlinkCost (Instruction Source SavedField)

-- Two finite working words, never a second heap or a ghost payload stack.
structure Machine (width : Nat) where
  core : State width
  address : Word width
  value : Word width

inductive Atom where
  | source (operand : Source)
  | sp | store | increment | decrement | assignSP | load
  | save (field : SavedField)
  | register (location : WordHashCallerIR.Location)
  | cursor | decrementValue
  | wordBlock (code : WordHashWordProgram.Code)

def atom {width : Nat} : Atom → Machine width → Machine width
  | .source operand,state => {state with value:=WordHashInteriorUnlinkCost.read operand (WordHashPhysicalStack.snapshot state.core)}
  | .sp,state => {state with address:=state.core.sp}
  | .store,state => {state with core:={state.core with store:={state.core.store with heap:=WordHashPhysicalStack.write state.core.store.heap state.address state.value}}}
  | .increment,state => {state with address:=word width (state.address.val+1)}
  | .decrement,state => {state with address:=word width (state.address.val-1)}
  | .assignSP,state => {state with core:={state.core with sp:=state.address}}
  | .load,state => {state with value:=state.core.store.heap state.address}
  | .save field,state => {state with core:={state.core with saved:=WordHashInteriorUnlinkCost.savedPut state.core.saved field state.value}}
  | .register location,state => {state with core:={state.core with store:=WordHashFlatCaller.write state.core.store location state.value}}
  | .cursor,state => {state with core:={state.core with cursor:=state.value}}
  | .decrementValue,state => {state with value:=word width (state.value.val-1)}
  | .wordBlock code,state => {state with core:={state.core with store:=WordHashCompiledDispatch.wordProgram code state.core.store}}

inductive Code where
  | stop
  | step (instruction : Atom) (next : Code)
  | atBase (yes no : Code)

def run {width : Nat} (base : Nat) : Code → Machine width → Machine width
  | .stop,state => state
  | .step instruction next,state => run base next (atom instruction state)
  | .atBase yes no,state => if state.address.val=base then run base yes state else run base no state

def sequence : List Atom → Code
  | [] => .stop
  | head::rest => .step head (sequence rest)

def compile : Instruction → Code
  | .push operand => sequence [.source operand,.sp,.store,.increment,.assignSP]
  | .pop field => .step .sp (.atBase .stop (sequence [.decrement,.assignSP,.load,.save field]))
  | .rememberCursor => sequence [.source (.register (.packet false .cursor)),.cursor]
  | .write location operand => sequence [.source operand,.register location]
  | .wordCode code => sequence [.wordBlock code]
  | .decrementFuel => sequence [.source (.register (.argument .initialized)),.decrementValue,.register (.argument .initialized)]

def initial {width : Nat} (state : State width) : Machine width := ⟨state,word width 0,word width 0⟩

def execute {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width :=
  (run base (compile instruction) (initial state)).core

theorem execute_erasure {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    execute base instruction state=WordHashPhysicalStack.directExecute base instruction state := by
  cases instruction with
  | pop field =>
    by_cases hz : state.sp.val=base
    · simp only [execute,compile,run,sequence,initial,atom,WordHashPhysicalStack.directExecute,hz,ite_true]
    · simp only [execute,compile,run,sequence,initial,atom,WordHashPhysicalStack.directExecute,hz,ite_false]
  | wordCode code =>
    change {state with store:=WordHashCompiledDispatch.wordProgram code state.store}={state with store:=WordHashInteriorStore.run code state.store}
    rw [WordHashCompiledDispatch.word_erasure]
  | push | rememberCursor | write | decrementFuel => rfl

-- Retained source-work reference units: explicit moves cost one, dispatch
-- and advance two, and a base comparison/branch three. The nested WordProgram
-- counter is reference work, excluding the compiled dispatch's preparation.
def atomWork {width : Nat} : Atom → Machine width → Nat
  | .wordBlock code,state => (WordHashInteriorStore.charged code state.core.store).2
  | _,_ => 1

def profile {width : Nat} (base : Nat) : Code → Machine width → Machine width × Nat
  | .stop,state => (state,1)
  | .step instruction next,state =>
    let tail:=profile base next (atom instruction state)
    (tail.1,atomWork instruction state+2+tail.2)
  | .atBase yes no,state =>
    let tail:=if state.address.val=base then profile base yes state else profile base no state
    (tail.1,3+tail.2)

theorem profile_erasure {width : Nat} (base : Nat) (code : Code) (state : Machine width) : (profile base code state).1=run base code state := by
  induction code generalizing state with
  | stop => rfl
  | step instruction next ih => exact ih _
  | atBase yes no ihy ihn => simp only [profile,run];split <;> first | exact ihy _ | exact ihn _

-- Execution charges below exclude compile/template construction and outer
-- procedure control; the shallow wrapper shape is bounded separately.
def instructionProfile {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width × Nat :=
  let executed:=profile base (compile instruction) (initial state)
  -- Shared zero literal and initialization of the two temporary words.
  (executed.1.core,executed.2+3)

theorem instruction_erasure {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    (instructionProfile base instruction state).1=execute base instruction state := by
  simp only [instructionProfile,execute,profile_erasure]

theorem word_bound_positive (code : WordHashWordProgram.Code) : 1≤WordHashWordProgram.bound code := by
  induction code <;> simp only [WordHashWordProgram.bound] <;> omega

theorem instruction_work_bound {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) :
    (instructionProfile base instruction state).2≤7*WordHashInteriorUnlinkCost.instructionBound instruction := by
  cases instruction with
  | push | rememberCursor | write | decrementFuel =>
    simp only [instructionProfile,profile,compile,sequence,atomWork,WordHashInteriorUnlinkCost.instructionBound]
    omega
  | pop field =>
    by_cases hz : state.sp.val=base <;>
      simp only [instructionProfile,profile,compile,sequence,initial,atom,atomWork,hz,ite_true,ite_false,WordHashInteriorUnlinkCost.instructionBound] <;> omega
  | wordCode code =>
    have h:=WordHashInteriorStore.work_bound code state.store
    have hp:=word_bound_positive code
    change (WordHashInteriorStore.charged code state.store).2+2+1+3≤7*WordHashWordProgram.bound code
    omega

-- These execution charges exclude compile/template construction and outer
-- procedure control. No whole-update time or total live allocation is claimed.
def nodes : Code → Nat
  | .stop => 1
  | .step _ next => 1+nodes next
  | .atBase yes no => 1+nodes yes+nodes no

theorem compiled_nodes (instruction : Instruction) : nodes (compile instruction)≤8 := by
  cases instruction <;> simp only [nodes,compile,sequence] <;> omega

def runProfile {width : Nat} (base : Nat) : List Instruction → State width → State width × Nat
  | [],state => (state,1)
  | instruction::rest,state =>
    let first:=instructionProfile base instruction state
    let tail:=runProfile base rest first.1
    (tail.1,first.2+tail.2+2)

def runInstructions {width : Nat} (base : Nat) : List Instruction → State width → State width
  | [],state => state
  | instruction::rest,state => runInstructions base rest (execute base instruction state)

theorem run_profile_erasure {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (runProfile base code state).1=runInstructions base code state := by
  induction code generalizing state with
  | nil => rfl
  | cons instruction rest ih => simp only [runProfile,runInstructions,ih,instruction_erasure]

theorem run_work_bound {width : Nat} (base : Nat) (code : List Instruction) (state : State width) :
    (runProfile base code state).2≤7*WordHashInteriorUnlinkCost.bound code := by
  induction code generalizing state with
  | nil => change 1≤7*1;omega
  | cons instruction rest ih =>
    have hi:=instruction_work_bound base instruction state
    have ht:=ih (instructionProfile base instruction state).1
    change (instructionProfile base instruction state).2+(runProfile base rest (instructionProfile base instruction state).1).2+2≤_
    simp only [WordHashInteriorUnlinkCost.bound];omega

end DynamicLexBFS.WordHashStackPrimitive
