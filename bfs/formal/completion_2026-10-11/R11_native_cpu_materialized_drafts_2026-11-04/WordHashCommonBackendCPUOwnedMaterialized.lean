module
public import WordHashCommonBackendCPUIntrinsicBankUnlink
public import WordHashCommonBackendOwnedMaterialized

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedMaterialized
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (WordHashCommonBackendOwnedMaterialized.plan destination fuel argument next limit)
    WordHashCommonBackendIngress.sources state valid

def charge (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (WordHashCommonBackendOwnedMaterialized.plan destination fuel argument next limit)
    WordHashCommonBackendIngress.sources state).2

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

theorem correct_cost (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination fuel argument next limit state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth destination fuel argument next limit state valid).val
        (WordHashCommonBackendOwnedMaterialized.callInput destination fuel argument next limit input physical) ∧
      charge dataWidth destination fuel argument next limit state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth
    (WordHashCommonBackendOwnedMaterialized.plan destination fuel argument next limit) WordHashCommonBackendIngress.sources state
    logical input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination fuel argument next limit
    logical input physical control cache owned
  refine ⟨⟨(WordHashCommonBackendOwnedInput.produce dataWidth
    (WordHashCommonBackendOwnedMaterialized.plan destination fuel argument next limit) logical).1,
    actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,?_,actual.2.2.2.2⟩
  exact WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1

theorem valid_after (dataWidth : Nat) (destination : Bool) (fuel argument next limit : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination fuel argument next limit state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth destination fuel argument next limit state ⟨logical,bank,cache,input,physical,control,owned⟩
      logical input physical bank control cache owned).1

theorem unlink_correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    let fuel:=Operand.counter (WordHashCommonBackendCounterResult.liveCounter destination)
    Result dataWidth (run dataWidth destination fuel key (.current (.literal 0)) (.stored (.argument .live)) state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth
        (run dataWidth destination fuel key (.current (.literal 0)) (.stored (.argument .live)) state valid).val
        (WordHashMaterializedSetup.source input.limit (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical)
          physical.core.store.heap input.packet
          (WordHashControlFrames.live (WordHashCommonBackendOwnedMaterialized.selectedFrame destination input physical) destination)
          (WordHashCommonBackendOwnedInput.meaning key input physical) (WordHashLookupPacket.word dataWidth 0)) ∧
      charge dataWidth destination fuel key (.current (.literal 0)) (.stored (.argument .live)) state≤1392 := by
  have actual:=correct_cost dataWidth destination (.counter (WordHashCommonBackendCounterResult.liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state valid logical input physical bank control cache owned
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUOwnedMaterialized
