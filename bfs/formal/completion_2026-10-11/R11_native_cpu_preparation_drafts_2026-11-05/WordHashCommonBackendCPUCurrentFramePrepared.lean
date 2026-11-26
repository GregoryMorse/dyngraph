module
public import WordHashCommonBackendCPUFrameRead
public import WordHashCommonBackendOwnedCurrentFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCurrentFramePrepared
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedCurrentFrameInput (Action plan callInput)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedInput.profile

def run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (plan action) WordHashCommonBackendIngress.sources state valid

def charge (dataWidth : Nat) (action : Action) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (plan action) WordHashCommonBackendIngress.sources state).2

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth action state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth action state valid).val (callInput action input physical) ∧ charge dataWidth action state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (plan action) WordHashCommonBackendIngress.sources state view input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedCurrentFrameInput.input_refines dataWidth action view input physical control cache owned
  exact ⟨⟨_,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1,actual.2.2.2.2⟩

theorem incoming (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (run dataWidth action state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact ⟨callInput action input physical,(correct_cost dataWidth action state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).2.1⟩

theorem valid_after (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth action state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth action state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUCurrentFramePrepared
