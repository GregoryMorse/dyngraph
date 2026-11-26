module
public import WordHashCommonBackendCPUOwnedPayload
public import WordHashCommonBackendOwnedPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedPutPrepared
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

theorem prefix_valid (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid) :=
  WordHashCommonBackendCPUOwnedMaterialized.valid_after dataWidth destination (.counter (WordHashCommonBackendCounterResult.liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state valid

def run (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedPayload.run dataWidth payload (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid)
    (prefix_valid dataWidth destination key state valid)

def charge (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUOwnedUnlinkPrepared.prepareCharge dataWidth destination key state+
    (WordHashCommonBackendCPUOwnedPayload.profile dataWidth payload (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid)).2

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth destination key payload state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth destination key payload state valid).val
        (WordHashCommonBackendOwnedMaterialized.callInput destination (.counter (WordHashCommonBackendCounterResult.liveCounter destination))
          key (.current (.literal 0)) (.stored (.argument .live)) input physical) ∧
      WordHashCommonBackendCPUPayload.Payload dataWidth (run dataWidth destination key payload state valid).val (meaning payload input physical) ∧
      charge dataWidth destination key payload state valid≤1448 := by
  have first:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (WordHashCommonBackendOwnedMaterialized.unlinkPlan destination key)
    WordHashCommonBackendIngress.sources state view input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at first
  have second:=WordHashCommonBackendCPUOwnedPayload.profile_correct_cost dataWidth payload
    (WordHashCommonBackendCPUOwnedUnlinkPrepared.prepare dataWidth destination key state valid)
    (WordHashCommonBackendOwnedPut.source dataWidth destination key view).1 input physical first.1 first.2.1 first.2.2.1 first.2.2.2.1
  rw [WordHashCommonBackendCPUOwnedPayload.erasure] at second
  have specification:=WordHashCommonBackendOwnedPut.prepare_correct_cost dataWidth destination key payload view input physical control cache owned
  have observed:=WordHashCommonBackendCPUIngress.input_to_memory dataWidth
    (run dataWidth destination key payload state valid).val (WordHashCommonBackendOwnedPut.prepare dataWidth destination key payload view).1
    _ second.1 specification.2.2.2.1
  have scalar (before after : Nat) (hb : before≤48*29) (ha : after≤56) : before+after≤1448 := by as_aux_lemma => omega
  exact ⟨⟨_,second.1,second.2.1,second.2.2.1,second.2.2.2.1⟩,observed,second.2.2.2.2.1,
    scalar _ _ first.2.2.2.2 second.2.2.2.2.2⟩

theorem incoming (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (run dataWidth destination key payload state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact ⟨_,(correct_cost dataWidth destination key payload state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).2.1⟩

theorem valid_after (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination key payload state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth destination key payload state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedPutPrepared
