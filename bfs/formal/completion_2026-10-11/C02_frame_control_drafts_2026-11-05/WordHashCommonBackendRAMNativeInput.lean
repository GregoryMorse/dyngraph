module
public import WordHashCommonBackendRAMOutputProgram
public import WordHashCommonBackendCPUOwnedCapture
public import WordHashCommonBackendCPURawCaptured

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMNativeInput
open WordHashCommonBackendCPUTarget (Program execute)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def input (dataWidth : Nat) (plan : WordHashCallerIngress.Source→WordHashCommonBackendOwnedInput.Operand) : Program dataWidth :=
  .core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUInputProgram.code dataWidth plan
    WordHashCommonBackendIngress.sources))

def copies (dataWidth : Nat) : Program dataWidth :=
  .core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUProgram.ownedCopies dataWidth
    WordHashCommonBackendIngress.sources))

def capture (dataWidth : Nat) : Program dataWidth :=
  .sequence (input dataWidth WordHashCommonBackendCPUOwnedCapture.plan) (copies dataWidth)

def caller (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) : Program dataWidth := .call (.caller entry)

def capturedCaller (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) : Program dataWidth :=
  .sequence (caller dataWidth entry) (capture dataWidth)

theorem input_profile (dataWidth : Nat) (plan : WordHashCallerIngress.Source→WordHashCommonBackendOwnedInput.Operand)
    (state : Live dataWidth) : execute (input dataWidth plan) state.val=
      WordHashCommonBackendCPUInputRuntime.profile dataWidth plan WordHashCommonBackendIngress.sources state := by
  rfl

theorem input_run (dataWidth : Nat) (plan : WordHashCallerIngress.Source→WordHashCommonBackendOwnedInput.Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (input dataWidth plan) state.val=
      (WordHashCommonBackendCPUInputRuntime.run dataWidth plan WordHashCommonBackendIngress.sources state valid).val := by
  rfl

theorem copies_profile (dataWidth : Nat) (state : Live dataWidth) :
    execute (copies dataWidth) state.val=WordHashCommonBackendCPUOwnedCopiesRuntime.profile dataWidth state := by
  rfl

theorem copies_run (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPUTargetRuntime.run (copies dataWidth) state.val=
      (WordHashCommonBackendCPUOwnedCopiesRuntime.run dataWidth state).val := by
  rfl

theorem capture_run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (capture dataWidth) state.val=
      (WordHashCommonBackendCPUOwnedCapture.run dataWidth state valid).val := by
  rw [capture,WordHashCommonBackendCPUTargetRuntime.run,input_run dataWidth _ state valid]
  exact copies_run dataWidth _

theorem capture_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (execute (capture dataWidth) state.val).2=(WordHashCommonBackendCPUOwnedCapture.profile dataWidth state valid).2 := by
  have ready:=WordHashCommonBackendCPUInputRuntime.erasure dataWidth WordHashCommonBackendCPUOwnedCapture.plan
    WordHashCommonBackendIngress.sources state
  simp only [capture,execute,input_profile,ready,WordHashCommonBackendCPUOwnedCapture.profile]
  rfl

theorem caller_run (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (state : Live dataWidth) :
    WordHashCommonBackendCPUTargetRuntime.run (caller dataWidth entry) state.val=
      (WordHashCommonBackendCPURawCaller.run dataWidth entry state).val := by
  rfl

theorem captured_run (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (state : Live dataWidth)
    (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (capturedCaller dataWidth entry) state.val=
      (WordHashCommonBackendCPURawCaptured.run dataWidth entry state valid).val := by
  rw [capturedCaller,WordHashCommonBackendCPUTargetRuntime.run,caller_run]
  exact capture_run dataWidth _ (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid)

theorem captured_cost (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (state : Live dataWidth)
    (valid : Valid dataWidth state) :
    (execute (capturedCaller dataWidth entry) state.val).2=WordHashCommonBackendCPURawCaptured.charge dataWidth entry state valid := by
  simp only [capturedCaller,execute,WordHashCommonBackendCPUTargetRuntime.erasure,caller_run]
  rw [capture_cost dataWidth _ (WordHashCommonBackendCPURawCaller.valid_after dataWidth entry state valid)]
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMNativeInput
