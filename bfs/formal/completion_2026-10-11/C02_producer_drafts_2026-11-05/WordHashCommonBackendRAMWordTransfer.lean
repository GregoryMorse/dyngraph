module
public import WordHashCommonBackendRAMOutputContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMWordTransfer
open WordHashCommonBackendRAMOutputMachine (State)
open WordHashCommonBackendRAMOutputProgram (Code)
open WordHashFrameReadProgram (Field get)

-- The seventeen fixed output words and the CPU scratch registers are disjoint.
-- This is one ordinary word-register move between those banks.
def transfer (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (field : Field)
    (state : State dataWidth) : State dataWidth :=
  {state with cpu:={state.cpu with core:=(WordHashCommonPrimitive.put state.cpu.core destination
    (get state.output.frame field))}}

theorem transfer_literal (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (field : Field)
    (state : State dataWidth) (value : WordHashCommonBackendRAMOutputMachine.Wide dataWidth)
    (encoded : get state.output.frame field=value) :
    transfer dataWidth destination field state=
      {state with cpu:=WordHashCommonBackendCPUTargetRuntime.run (.core (.atom (.literal destination value))) state.cpu} := by
  simp only [transfer,encoded,WordHashCommonBackendCPUTargetRuntime.run,WordHashCommonPrimitive.run,
    WordHashCommonPrimitive.atom]

inductive Program (dataWidth : Nat) where
  | stop (flag : Bool)
  | cpu (code : WordHashCommonBackendCPUTarget.Program dataWidth) (next : Program dataWidth)
  | atom (instruction : WordHashCommonBackendRAMOutputMachine.Atom dataWidth) (next : Program dataWidth)
  | moveOutput (destination : WordHashCommonPrimitive.Register) (field : Field) (next : Program dataWidth)
  | branch (comparison : WordHashCommonPrimitive.Comparison) (left right : WordHashCommonPrimitive.Register)
      (yes no : Program dataWidth)

def run {dataWidth : Nat} : Program dataWidth→State dataWidth→State dataWidth×Bool
  | .stop flag,state => (state,flag)
  | .cpu code next,state => run next {state with cpu:=WordHashCommonBackendCPUTargetRuntime.run code state.cpu}
  | .atom instruction next,state => run next (WordHashCommonBackendRAMOutputMachine.atom instruction state)
  | .moveOutput destination field next,state => run next (transfer dataWidth destination field state)
  | .branch comparison left right yes no,state =>
    if WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right)
      then run yes state else run no state

def profile {dataWidth : Nat} : Program dataWidth→State dataWidth→(State dataWidth×Bool)×Nat
  | .stop flag,state => ((state,flag),1)
  | .cpu code next,state =>
    let before:=WordHashCommonBackendCPUTarget.execute code state.cpu
    let tail:=profile next {state with cpu:=before.1}
    (tail.1,before.2+tail.2)
  | .atom instruction next,state =>
    let tail:=profile next (WordHashCommonBackendRAMOutputMachine.atom instruction state)
    (tail.1,1+tail.2)
  | .moveOutput destination field next,state =>
    let tail:=profile next (transfer dataWidth destination field state)
    (tail.1,1+tail.2)
  | .branch comparison left right yes no,state =>
    let tail:=if WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right)
      then profile yes state else profile no state
    (tail.1,1+tail.2)

theorem erasure (dataWidth : Nat) (code : Program dataWidth) (state : State dataWidth) :
    (profile code state).1=run code state := by
  induction code generalizing state with
  | stop flag => rfl
  | cpu code next ih => simp only [profile,run,WordHashCommonBackendCPUTargetRuntime.erasure,ih]
  | atom instruction next ih => exact ih _
  | moveOutput destination field next ih => exact ih _
  | branch comparison left right yes no ihy ihn =>
    simp only [profile,run]
    split <;> simp only [ihy,ihn]

def lift {dataWidth : Nat} : Code dataWidth→Program dataWidth→Program dataWidth→Program dataWidth
  | .stop flag,yes,no => if flag then yes else no
  | .cpu code next,yes,no => .cpu code (lift next yes no)
  | .atom instruction next,yes,no => .atom instruction (lift next yes no)
  | .branch comparison left right first second,yes,no =>
    .branch comparison left right (lift first yes no) (lift second yes no)

theorem lift_run (dataWidth : Nat) (code : Code dataWidth) (yes no : Program dataWidth) (state : State dataWidth) :
    run (lift code yes no) state=
      let before:=WordHashCommonBackendRAMOutputProgram.run code state
      if before.2 then run yes before.1 else run no before.1 := by
  induction code generalizing state with
  | stop flag => cases flag <;> rfl
  | cpu code next ih => exact ih _
  | atom instruction next ih => exact ih _
  | branch comparison left right first second ihf ihs =>
    simp only [lift,run,WordHashCommonBackendRAMOutputProgram.run]
    split <;> simp only [ihf,ihs]

theorem lift_profile (dataWidth : Nat) (code : Code dataWidth) (yes no : Program dataWidth) (state : State dataWidth) :
    profile (lift code yes no) state=
      let before:=WordHashCommonBackendRAMOutputProgram.profile code state
      let tail:=if before.1.2 then profile yes before.1.1 else profile no before.1.1
      (tail.1,before.2-1+tail.2) := by
  have scalar (first middle tail : Nat) (one : 1≤middle) :
      first+(middle-1+tail)=(first+middle)-1+tail := by omega
  induction code generalizing state with
  | stop flag =>
    cases flag <;> simp only [lift,WordHashCommonBackendRAMOutputProgram.profile,
      Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.zero_add]
  | cpu code next ih =>
    rw [lift,profile,ih]
    simp only [WordHashCommonBackendRAMOutputProgram.profile]
    apply Prod.ext
    · rfl
    · exact scalar _ _ _ (WordHashCommonBackendRAMOutputProgram.positive dataWidth next _)
  | atom instruction next ih =>
    rw [lift,profile,ih]
    simp only [WordHashCommonBackendRAMOutputProgram.profile]
    apply Prod.ext
    · rfl
    · exact scalar _ _ _ (WordHashCommonBackendRAMOutputProgram.positive dataWidth next _)
  | branch comparison left right first second ihf ihs =>
    simp only [lift,profile,WordHashCommonBackendRAMOutputProgram.profile]
    split
    · rw [ihf]
      dsimp only
      apply Prod.ext
      · rfl
      · exact scalar _ _ _ (WordHashCommonBackendRAMOutputProgram.positive dataWidth first state)
    · rw [ihs]
      dsimp only
      apply Prod.ext
      · rfl
      · exact scalar _ _ _ (WordHashCommonBackendRAMOutputProgram.positive dataWidth second state)

theorem cpu_profile (dataWidth : Nat) (code : WordHashCommonBackendCPUTarget.Program dataWidth)
    (next : Program dataWidth) (state : State dataWidth)
    (following : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
    (spent : Nat) (measured : WordHashCommonBackendCPUTarget.execute code state.cpu=(following,spent)) :
    profile (.cpu code next) state=
      let tail:=profile next {state with cpu:=following}
      (tail.1,spent+tail.2) := by
  simp only [profile,measured]

end DynamicLexBFS.WordHashCommonBackendRAMWordTransfer
