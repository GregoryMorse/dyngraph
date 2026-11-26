module
public import WordHashCommonBackendRAMNativeInput
public import WordHashCommonBackendCPURejected

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMRejectedProgram
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMOutputMachine (Registers)
open WordHashCommonBackendRAMOutputProgram (Code run profile)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def code (dataWidth : Nat) : Code dataWidth :=
  .cpu (WordHashCommonBackendRAMNativeInput.capturedCaller dataWidth .restore) (.stop false)

theorem run_refines (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    ((run (code dataWidth) ⟨state.val,registers⟩).1.cpu,(run (code dataWidth) ⟨state.val,registers⟩).2)=
      ((WordHashCommonBackendCPURejected.run dataWidth state valid).1.val,
        (WordHashCommonBackendCPURejected.run dataWidth state valid).2) := by
  simp only [code,run,WordHashCommonBackendRAMNativeInput.captured_run dataWidth .restore state valid]
  rfl

theorem charge_eq (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    (profile (code dataWidth) ⟨state.val,registers⟩).2=WordHashCommonBackendCPURejected.charge dataWidth state valid+1 := by
  simp only [code,profile,WordHashCommonBackendRAMNativeInput.captured_cost dataWidth .restore state valid]
  rfl

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (registers : Registers dataWidth) :
    ((run (code dataWidth) ⟨state.val,registers⟩).1.cpu,(run (code dataWidth) ⟨state.val,registers⟩).2)=
      ((WordHashCommonBackendCPURejected.run dataWidth state valid).1.val,
        (WordHashCommonBackendCPURejected.run dataWidth state valid).2) ∧
    (profile (code dataWidth) ⟨state.val,registers⟩).2≤WordHashCommonROMNativeCall.allowance+1680 := by
  have savedValid:=valid
  unfold Valid at valid
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPURejected.correct_cost dataWidth state savedValid
    view input physical bank control cache owned
  refine ⟨run_refines dataWidth state savedValid registers,?_⟩
  rw [charge_eq dataWidth state savedValid registers]
  have scalar (count allowance : Nat) (bound : count≤allowance+1679) : count+1≤allowance+1680 := by omega
  exact scalar _ _ old.2

end DynamicLexBFS.WordHashCommonBackendRAMRejectedProgram
