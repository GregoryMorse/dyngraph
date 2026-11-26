module
public import WordHashCommonBackendRAMOutputMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMOutputProgram
open WordHashCommonBackendRAMOutputMachine (State Atom atom valueAddress dataMask captured)
open WordHashFrameReadProgram (Field)

-- Data, not callbacks: all control tests use the actual CPU word registers.
inductive Code (dataWidth : Nat) where
  | stop (flag : Bool)
  | cpu (program : WordHashCommonBackendCPUTarget.Program dataWidth) (next : Code dataWidth)
  | atom (instruction : Atom dataWidth) (next : Code dataWidth)
  | branch (comparison : WordHashCommonPrimitive.Comparison)
      (left right : WordHashCommonPrimitive.Register) (yes no : Code dataWidth)

def run {dataWidth : Nat} : Code dataWidth→State dataWidth→State dataWidth×Bool
  | .stop flag,state => (state,flag)
  | .cpu program next,state =>
    run next {state with cpu:=WordHashCommonBackendCPUTargetRuntime.run program state.cpu}
  | .atom instruction next,state => run next (atom instruction state)
  | .branch comparison left right yes no,state =>
    if WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right)
      then run yes state else run no state

def profile {dataWidth : Nat} : Code dataWidth→State dataWidth→(State dataWidth×Bool)×Nat
  | .stop flag,state => ((state,flag),1)
  | .cpu program next,state =>
    let called:=WordHashCommonBackendCPUTarget.execute program state.cpu
    let tail:=profile next {state with cpu:=called.1}
    (tail.1,called.2+tail.2)
  | .atom instruction next,state =>
    let tail:=profile next (atom instruction state)
    (tail.1,1+tail.2)
  | .branch comparison left right yes no,state =>
    let tail:=if WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right)
      then profile yes state else profile no state
    (tail.1,1+tail.2)

def cpuCalls {dataWidth : Nat} : Code dataWidth→State dataWidth→Nat
  | .stop _,_ => 0
  | .cpu program next,state =>
    1+cpuCalls next {state with cpu:=WordHashCommonBackendCPUTargetRuntime.run program state.cpu}
  | .atom instruction next,state => cpuCalls next (atom instruction state)
  | .branch comparison left right yes no,state =>
    if WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right)
      then cpuCalls yes state else cpuCalls no state

theorem erasure (dataWidth : Nat) (code : Code dataWidth) (state : State dataWidth) :
    (profile code state).1=run code state := by
  induction code generalizing state with
  | stop flag => rfl
  | cpu program next ih =>
    simp only [profile,run,WordHashCommonBackendCPUTargetRuntime.erasure,ih]
  | atom instruction next ih => exact ih (atom instruction state)
  | branch comparison left right yes no ihy ihn =>
    cases selected : WordHashCommonPrimitive.compare comparison (state.cpu.core.registers left) (state.cpu.core.registers right) with
    | true => simpa only [profile,run,selected,ite_true] using ihy state
    | false => simpa only [profile,run,selected,Bool.false_eq_true,ite_false] using ihn state

theorem positive (dataWidth : Nat) (code : Code dataWidth) (state : State dataWidth) :
    1≤(profile code state).2 := by
  induction code generalizing state with
  | stop flag => exact Nat.le_refl 1
  | cpu program next ih =>
    have h:=ih {state with cpu:=(WordHashCommonBackendCPUTarget.execute program state.cpu).1}
    change 1≤_+_
    omega
  | atom instruction next ih =>
    change 1≤1+_
    omega
  | branch comparison left right yes no ihy ihn =>
    change 1≤1+_
    omega

def capture (dataWidth : Nat) (field : Field) (next : Code dataWidth) : Code dataWidth :=
  .atom (.address (valueAddress dataWidth)) (.atom (.load field)
    (.atom (.maskLiteral (dataMask dataWidth)) (.atom (.bitAnd field) next)))

theorem capture_profile (dataWidth : Nat) (field : Field) (next : Code dataWidth) (state : State dataWidth) :
    profile (capture dataWidth field next) state=
      let tail:=profile next (captured dataWidth field state)
      (tail.1,4+tail.2) := by
  have grouped (address mask : WordHashCommonBackendRAMOutputMachine.Wide dataWidth)
      (field : Field) (next : Code dataWidth) (state : State dataWidth) :
      profile (.atom (.address address) (.atom (.load field)
        (.atom (.maskLiteral mask) (.atom (.bitAnd field) next)))) state=
        let tail:=profile next {state with output:=⟨WordHashFrameReadProgram.put state.output.frame field
          (WordHashCommonCode.bitAnd (state.cpu.core.memory address) mask),address,mask⟩}
        (tail.1,4+tail.2) := by
    simp only [profile,atom,WordHashFrameReadProgram.get_put,
      WordHashCommonBackendRAMOutputMachine.put_overwrite]
    apply Prod.ext
    · rfl
    · omega
  simpa only [capture,captured] using grouped (valueAddress dataWidth) (dataMask dataWidth) field next state

theorem capture_run (dataWidth : Nat) (field : Field) (next : Code dataWidth) (state : State dataWidth) :
    run (capture dataWidth field next) state=run next (captured dataWidth field state) := by
  have measured:=congrArg Prod.fst (capture_profile dataWidth field next state)
  exact (erasure dataWidth (capture dataWidth field next) state).symm.trans
    (measured.trans (erasure dataWidth next (captured dataWidth field state)))

end DynamicLexBFS.WordHashCommonBackendRAMOutputProgram
