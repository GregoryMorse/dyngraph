module
public import WordHashCommonBackendCPUOwnedCapture
public import WordHashCommonBackendOwnedFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFramePrepared
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedFrameInput (Action plan callInput)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def prepare (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (plan action) WordHashCommonBackendIngress.sources state valid

def prepareCharge (dataWidth : Nat) (action : Action) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (plan action) WordHashCommonBackendIngress.sources state).2

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (prepare dataWidth action state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (prepare dataWidth action state valid).val (callInput action input physical) ∧
      prepareCharge dataWidth action state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (plan action) WordHashCommonBackendIngress.sources
    state logical input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedFrameInput.input_refines dataWidth action logical input physical control cache owned
  exact ⟨⟨(WordHashCommonBackendOwnedInput.produce dataWidth (plan action) logical).1,
    actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1,actual.2.2.2.2⟩

theorem incoming (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (prepare dataWidth action state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  exact ⟨callInput action input physical,
    (correct_cost dataWidth action state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned).2.1⟩

theorem entered_ready (dataWidth : Nat) (state : Live dataWidth) (seen : WordHashCommonBackendCPUBankEntry.Incoming dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth WordHashInteriorFrame.loadCode) state.val) := by
  obtain ⟨input,observed⟩:=seen
  exact WordHashCommonBackendCPUIngress.ready_state dataWidth WordHashInteriorFrame.loadCode state input observed

def entered (dataWidth : Nat) (state : Live dataWidth) (seen : WordHashCommonBackendCPUBankEntry.Incoming dataWidth state) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth WordHashInteriorFrame.loadCode) state.val,
    entered_ready dataWidth state seen⟩

theorem entered_eq (dataWidth : Nat) (state : Live dataWidth) (seen : WordHashCommonBackendCPUBankEntry.Incoming dataWidth state)
    (input : Input dataWidth) (observed : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    entered dataWidth state seen=WordHashCommonBackendCPUIngress.run dataWidth WordHashInteriorFrame.loadCode state input observed := rfl

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFramePrepared
