module
public import WordHashCommonBackendCPUConditional
public import WordHashCommonBackendOwnedArgumentCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedArgumentCapture
open WordHashCommonROMLayout (layout budget)
open WordHashWordProgram (Meta)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def code (dataWidth : Nat) (field : Meta) (operand : Operand) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand)
    (.instruction (.move (.owned (.argument field)) (register (.extra .value))))

def raw (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile (code dataWidth field operand)) state.val.core}

def profile (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let actual:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth field operand)) state.val.core
  ({state.val with core:=actual.1},actual.2.length)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem effects_cost (dataWidth : Nat) (field : Meta) (operand : Operand) (view : State dataWidth) :
    (WordHashCommonBackendCPUProgram.logical (code dataWidth field operand) view).1=(WordHashCommonBackendOwnedArgumentCapture.run dataWidth field operand view).1 ∧
      (WordHashCommonBackendCPUProgram.logical (code dataWidth field operand) view).2≤(WordHashCommonBackendOwnedArgumentCapture.run dataWidth field operand view).2 := by
  have loaded:=WordHashCommonBackendCPUInputLowering.load_effect_cost dataWidth operand view
  constructor
  · change WordHashCommonBackendCPUInstructions.logical (.move (.owned (.argument field)) (register (.extra .value)))
      (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) view).1=_
    rw [loaded.1]
    rfl
  · change (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUInputLowering.loadCode dataWidth operand) view).2+1≤
      (WordHashCommonBackendOwnedInput.load dataWidth operand view).2+1
    exact Nat.add_le_add loaded.2 (Nat.le_refl 1)

theorem safe (dataWidth : Nat) (field : Meta) (operand : Operand) (view : State dataWidth) (cache : Cache dataWidth (backend dataWidth view)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth field operand) view :=
  ⟨WordHashCommonBackendCPUInputLowering.load_safe dataWidth operand view cache,True.intro⟩

theorem profile_correct_cost (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let following:=(WordHashCommonBackendOwnedArgumentCapture.run dataWidth field operand view).1
    Rep dataWidth (profile dataWidth field operand state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control physical ∧ Cache dataWidth (backend dataWidth following) ∧
      OwnedRep following (WordHashCommonBackendOwnedArgumentCapture.updated field input (meaning operand input physical)) ∧
      (profile dataWidth field operand state).2≤48 := by
  have effects:=effects_cost dataWidth field operand view
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth field operand) state.val.core view bank (safe dataWidth field operand view cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendOwnedArgumentCapture.run_correct_cost dataWidth field operand view input physical control cache owned
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,
    Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2.2))⟩

theorem erasure (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) :
    (profile dataWidth field operand state).1=raw dataWidth field operand state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth field operand state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth field operand state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedArgumentCapture.run dataWidth field operand view).1,physical.core,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  ⟨raw dataWidth field operand state,ready dataWidth field operand state valid⟩

theorem correct_cost (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth field operand state valid) (WordHashCommonBackendOwnedArgumentCapture.updated field input (meaning operand input physical)) physical ∧
      (profile dataWidth field operand state).2≤48 := by
  have actual:=profile_correct_cost dataWidth field operand state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨_,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (field : Meta) (operand : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth field operand state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth field operand state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedArgumentCapture
