module
public import WordHashCommonROMNativeRuntime
public import WordHashCommonBackendCPUTarget

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUTargetRuntime
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def shift (dataWidth : Nat) (direction : WordHashCommonBackendCPUWordShift.Direction)
    (destination left amount : WordHashCommonBackendOwnedCaller.CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :=
  let loaded:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUWordShift.«prefix» dataWidth left amount) physical
  let shifted:=WordHashCommonPrimitive.put loaded .y
    (WordHashCommonBackendCPUWordShift.value (cfg:=layout dataWidth budget) direction (loaded.registers .y) (loaded.registers .z))
  WordHashCommonPrimitive.run (WordHashCommonBackendCPUWordShift.suffix dataWidth destination) shifted

def run {dataWidth : Nat} : Program dataWidth → State (layout dataWidth budget) → State (layout dataWidth budget)
  | .core code,state => {state with core:=WordHashCommonPrimitive.run code state.core}
  | .call entry,state => WordHashCommonROMNativeRuntime.callback dataWidth entry state
  | .shift direction destination left amount,state => {state with core:=shift dataWidth direction destination left amount state.core}
  | .sequence first second,state => run second (run first state)
  | .branch comparison left right yes no,state =>
      if WordHashCommonPrimitive.compare comparison (state.core.registers left) (state.core.registers right)
      then run yes state else run no state

theorem shift_erasure (dataWidth : Nat) (direction : WordHashCommonBackendCPUWordShift.Direction)
    (destination left amount : WordHashCommonBackendOwnedCaller.CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonBackendCPUWordShift.execute dataWidth direction destination left amount physical).1=
      shift dataWidth direction destination left amount physical := by
  simp only [WordHashCommonBackendCPUWordShift.execute,shift,WordHashCommonPrimitive.execute_erasure]

theorem erasure {dataWidth : Nat} (code : Program dataWidth) (state : State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUTarget.execute code state).1=run code state := by
  induction code generalizing state with
  | core code => simp only [WordHashCommonBackendCPUTarget.execute,run,WordHashCommonPrimitive.execute_erasure]
  | call entry => exact WordHashCommonROMNativeRuntime.callback_erasure dataWidth entry state
  | shift direction destination left amount =>
    change {state with core:=(WordHashCommonBackendCPUWordShift.execute dataWidth direction destination left amount state.core).1}=_
    rw [shift_erasure]
    rfl
  | sequence first second ihf ihs => simp only [WordHashCommonBackendCPUTarget.execute,run,ihf,ihs]
  | branch comparison left right yes no ihy ihn =>
    dsimp only [WordHashCommonBackendCPUTarget.execute,run]
    split <;> simp only [ihy,ihn]

end DynamicLexBFS.WordHashCommonBackendCPUTargetRuntime
