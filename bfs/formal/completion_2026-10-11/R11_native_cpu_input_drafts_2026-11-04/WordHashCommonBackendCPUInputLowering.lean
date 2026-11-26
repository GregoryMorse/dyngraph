module
public import WordHashCommonBackendCPUOwnedEraseFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInputLowering
open WordHashCommonBackendOwnedCaller (State CPURegister)
open WordHashCallerIngress (Source)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend register)

def counterRegister (counter : WordHashCommonBackendControlState.Counter) : CPURegister :=
  .existing (.existing (.counter counter))

def loadCode (dataWidth : Nat) : Operand → Program dataWidth
  | .stored source => .instruction (.move (register (.extra .value)) (.owned source))
  | .counter counter => .instruction (.move (register (.extra .value)) (counterRegister counter))
  | .current source => WordHashCommonBackendCPUActionSetup.sourceCode dataWidth source

def captureCode (dataWidth : Nat) (target : Source) : Program dataWidth :=
  .instruction (.move (WordHashCommonBackendCPUOwnedCopies.incomingRegister target) (register (.extra .value)))

def instructionCode (dataWidth : Nat) (target : Source) (operand : Operand) : Program dataWidth :=
  .sequence (loadCode dataWidth operand) (captureCode dataWidth target)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem load_effect_cost (dataWidth : Nat) (operand : Operand) (state : State dataWidth) :
    (logical (loadCode dataWidth operand) state).1=(WordHashCommonBackendOwnedInput.load dataWidth operand state).1 ∧
      (logical (loadCode dataWidth operand) state).2≤(WordHashCommonBackendOwnedInput.load dataWidth operand state).2 := by
  cases operand with
  | stored source => exact ⟨rfl,Nat.le_refl 1⟩
  | counter counter => exact ⟨rfl,Nat.le_refl 1⟩
  | current source =>
    exact WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
      (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth source) state

theorem load_safe (dataWidth : Nat) (operand : Operand) (state : State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) :
    Safe (loadCode dataWidth operand) state := by
  cases operand with
  | stored source => trivial
  | counter counter => trivial
  | current source => exact WordHashCommonBackendCPUActionSetup.source_safe dataWidth source state cache

theorem capture_effect (dataWidth : Nat) (target : Source) (state : State dataWidth) :
    logical (captureCode dataWidth target) state=WordHashCommonBackendOwnedInput.capture dataWidth target state := rfl

theorem capture_safe (dataWidth : Nat) (target : Source) (state : State dataWidth) :
    Safe (captureCode dataWidth target) state := True.intro

theorem instruction_effect_cost (dataWidth : Nat) (target : Source) (operand : Operand) (state : State dataWidth) :
    (logical (instructionCode dataWidth target operand) state).1=(WordHashCommonBackendOwnedInput.instruction dataWidth target operand state).1 ∧
      (logical (instructionCode dataWidth target operand) state).2≤(WordHashCommonBackendOwnedInput.instruction dataWidth target operand state).2 := by
  have loaded:=load_effect_cost dataWidth operand state
  constructor
  · change (logical (captureCode dataWidth target) (logical (loadCode dataWidth operand) state).1).1=_
    rw [loaded.1,capture_effect]
    rfl
  · change (logical (loadCode dataWidth operand) state).2+1≤(WordHashCommonBackendOwnedInput.load dataWidth operand state).2+1
    exact Nat.add_le_add loaded.2 (Nat.le_refl 1)

theorem instruction_safe (dataWidth : Nat) (target : Source) (operand : Operand) (state : State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) :
    Safe (instructionCode dataWidth target operand) state :=
  ⟨load_safe dataWidth operand state cache,capture_safe dataWidth target _⟩

end DynamicLexBFS.WordHashCommonBackendCPUInputLowering
