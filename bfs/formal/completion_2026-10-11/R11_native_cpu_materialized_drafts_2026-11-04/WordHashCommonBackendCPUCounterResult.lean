module
public import WordHashCommonBackendCPUCounterResultCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCounterResult
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUCounterResultCode (code after)

def profile (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Nat :=
  let result:=WordHashCommonPrimitive.execute (WordHashCommonBackendCPUProgram.compile (code dataWidth destination)) state.val.core
  ({state.val with core:=result.1},result.2.length)

def raw (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {state.val with core:=WordHashCommonPrimitive.run (WordHashCommonBackendCPUProgram.compile (code dataWidth destination)) state.val.core}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem profile_correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Rep dataWidth (profile dataWidth destination state).1.core.memory (after dataWidth destination logical) ∧
      WordHashCommonBackendControlState.Rep (after dataWidth destination logical).current.control (WordHashCommonBackendCounterResult.reference destination physical) ∧
      Cache dataWidth (backend dataWidth (after dataWidth destination logical)) ∧ OwnedRep (after dataWidth destination logical) input ∧
      (profile dataWidth destination state).2≤96 := by
  have effects:=WordHashCommonBackendCPUCounterResultCode.effects_cost dataWidth destination logical
  have actual:=WordHashCommonBackendCPUProgram.correct_cost dataWidth (code dataWidth destination)
    state.val.core logical bank (WordHashCommonBackendCPUCounterResultCode.safe dataWidth destination logical physical control cache)
  rw [effects.1] at actual
  have specification:=WordHashCommonBackendCounterResult.profile_refines dataWidth destination logical.current.control physical control cache
  exact ⟨actual.1,specification.1,specification.2.1,owned,
    Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (Nat.le_trans effects.2 specification.2.2))⟩

theorem erasure (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) :
    (profile dataWidth destination state).1=raw dataWidth destination state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth destination state) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth destination state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨after dataWidth destination logical,(WordHashCommonBackendCounterResult.reference destination physical).core,
    actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  ⟨raw dataWidth destination state,ready dataWidth destination state valid⟩

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination state valid) input (WordHashCommonBackendCounterResult.reference destination physical) ∧
      (profile dataWidth destination state).2≤96 := by
  have actual:=profile_correct_cost dataWidth destination state logical input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨after dataWidth destination logical,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _
    (correct_cost dataWidth destination state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned).1

theorem depth_unchanged (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (run dataWidth destination state valid).val.core.memory
      (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register)=
    state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth WordHashCommonBackendCPUDepthFields.register) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth destination state logical input physical bank control cache owned
  rw [erasure] at actual
  have before:=bank.bank WordHashCommonBackendCPUDepthFields.register
  have following:=actual.1.bank WordHashCommonBackendCPUDepthFields.register
  change _=logical.current.control.bank.depth at before
  change _=(after dataWidth destination logical).current.control.bank.depth at following
  rw [WordHashCommonBackendCPUCounterResultCode.depth] at following
  exact following.trans before.symm

theorem typed (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (depth : WordHashLookupPacket.Word dataWidth) (initial : WordHashCommonBackendCPUDepthFields.Typed dataWidth state.val depth) :
    WordHashCommonBackendCPUDepthFields.Typed dataWidth (run dataWidth destination state valid).val depth := by
  unfold WordHashCommonBackendCPUDepthFields.Typed at initial ⊢
  rw [depth_unchanged]
  exact initial

end DynamicLexBFS.WordHashCommonBackendCPUCounterResult
