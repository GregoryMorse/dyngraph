module
public import WordHashCommonBackendCPUIntrinsicBankPut
public import WordHashCommonBackendOwnedPayload

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedPayload
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUProgram (logical Safe)

def code (dataWidth : Nat) (operand : Operand) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)

def raw (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile (code dataWidth operand)) state.val.core}

def profile (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth operand)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects_cost (dataWidth : Nat) (operand : Operand) (state : State dataWidth) :
    (logical (code dataWidth operand) state).1=(WordHashCommonBackendOwnedPayload.run dataWidth operand state).1 ∧
      (logical (code dataWidth operand) state).2≤(WordHashCommonBackendOwnedPayload.run dataWidth operand state).2 := by
  have loaded:=WordHashCommonBackendCPUInputLowering.load_effect_cost dataWidth operand state
  have copied:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address) (WordHashCommonBackendOwnedInput.load dataWidth operand state).1
  constructor
  · change (logical (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)
      (logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) state).1).1=_
    rw [loaded.1,copied.1]
    rfl
  · change (logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) state).2+
      (logical (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)
        (logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) state).1).2≤_
    rw [loaded.1]
    exact Nat.add_le_add loaded.2 copied.2

theorem safe (dataWidth : Nat) (operand : Operand) (state : State dataWidth) (cache : Cache dataWidth (backend dataWidth state)) :
    Safe (code dataWidth operand) state :=
  ⟨WordHashCommonBackendCPUInputLowering.load_safe dataWidth operand state cache,WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .address _⟩

theorem profile_correct_cost (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let following:=(WordHashCommonBackendOwnedPayload.run dataWidth operand view).1
    Rep dataWidth (profile dataWidth operand state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control physical ∧ Cache dataWidth (backend dataWidth following) ∧
      OwnedRep following input ∧ WordHashCommonBackendCPUPayload.Payload dataWidth (profile dataWidth operand state).1 (meaning operand input physical) ∧
      (profile dataWidth operand state).2≤56 := by
  have effects:=effects_cost dataWidth operand view
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth operand) state.val.core view bank (safe dataWidth operand view cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendOwnedPayload.run_correct_cost dataWidth operand view input physical control cache owned
  have stored:=actual.1.bank (WordHashCommonBackendCPUFields.register (.extra .address))
  change _=(backend dataWidth (WordHashCommonBackendOwnedPayload.run dataWidth operand view).1).extra .address at stored
  have payload:=stored.trans specification.2.2.2.2.1
  have observed : WordHashCommonBackendCPUPayload.Payload dataWidth (profile dataWidth operand state).1 (meaning operand input physical) := by
    unfold WordHashCommonBackendCPUPayload.Payload
    dsimp only [profile]
    exact payload
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,observed,
    Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2.2.2.2))⟩

theorem erasure (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : (profile dataWidth operand state).1=raw dataWidth operand state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth operand state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth operand state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedPayload.run dataWidth operand view).1,physical.core,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  ⟨raw dataWidth operand state,ready dataWidth operand state valid⟩

theorem correct_cost (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth operand state valid) input physical ∧
      WordHashCommonBackendCPUPayload.Payload dataWidth (run dataWidth operand state valid).val (meaning operand input physical) ∧
      (profile dataWidth operand state).2≤56 := by
  have actual:=profile_correct_cost dataWidth operand state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨_,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2.1,actual.2.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth operand state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth operand state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedPayload
