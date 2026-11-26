module
public import WordHashCommonBackendCPUOwnedFixed
public import WordHashCommonBackendOwnedFirstKey

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFirstKey
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def code (dataWidth : Nat) (operand : Operand) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand)
    (.instruction (.move (.owned (.argument .start)) (register (.extra .value))))

def profile (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let result:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth operand)) state.val.core
  ({state.val with core:=result.1},result.2.length)

def raw (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile (code dataWidth operand)) state.val.core}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects_cost (dataWidth : Nat) (operand : Operand) (logical : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth operand) logical).1=(WordHashCommonBackendOwnedFirstKey.run dataWidth operand logical).1 ∧
      (WordHashCommonBackendCPUProgram.logical (code dataWidth operand) logical).2≤(WordHashCommonBackendOwnedFirstKey.run dataWidth operand logical).2 := by
  have loaded:=WordHashCommonBackendCPUInputLowering.load_effect_cost dataWidth operand logical
  constructor
  · change WordHashCommonBackendCPUInstructions.logical (.move (.owned (.argument .start)) (register (.extra .value)))
      (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) logical).1=_
    rw [loaded.1]
    rfl
  · change (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) logical).2+1≤
      (WordHashCommonBackendOwnedInput.load dataWidth operand logical).2+1
    exact Nat.add_le_add loaded.2 (Nat.le_refl 1)

theorem safe (dataWidth : Nat) (operand : Operand) (logical : State dataWidth) (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth operand) logical :=
  ⟨WordHashCommonBackendCPUInputLowering.load_safe dataWidth operand logical cache,True.intro⟩

theorem profile_correct_cost (dataWidth : Nat) (operand : Operand) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    let following:=(WordHashCommonBackendOwnedFirstKey.run dataWidth operand logical).1
    Rep dataWidth (profile dataWidth operand state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control physical ∧ Cache dataWidth (backend dataWidth following) ∧
      OwnedRep following (WordHashCommonBackendOwnedFirstKey.updated input (meaning operand input physical)) ∧ (profile dataWidth operand state).2≤48 := by
  have effects:=effects_cost dataWidth operand logical
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth operand) state.val.core logical bank (safe dataWidth operand logical cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendOwnedFirstKey.run_correct_cost dataWidth operand logical input physical control cache owned
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,
    Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2.2))⟩

theorem erasure (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) : (profile dataWidth operand state).1=raw dataWidth operand state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth operand state) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth operand state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedFirstKey.run dataWidth operand logical).1,physical.core,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  ⟨raw dataWidth operand state,ready dataWidth operand state valid⟩

theorem correct_cost (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth operand state valid) (WordHashCommonBackendOwnedFirstKey.updated input (meaning operand input physical)) physical ∧
      (profile dataWidth operand state).2≤48 := by
  have actual:=profile_correct_cost dataWidth operand state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨(WordHashCommonBackendOwnedFirstKey.run dataWidth operand logical).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth operand state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth operand state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFirstKey
