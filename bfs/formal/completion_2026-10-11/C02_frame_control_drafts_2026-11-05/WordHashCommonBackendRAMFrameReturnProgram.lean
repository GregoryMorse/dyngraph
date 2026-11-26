module
public import WordHashCommonBackendRAMNativeFrame
public import WordHashCommonBackendRAMFrameSnapshot
public import WordHashCommonBackendCPUFrameReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMFrameReturnProgram
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMOutputMachine (Registers embedFrame)
open WordHashCommonBackendRAMOutputProgram (Code run profile)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def code (dataWidth : Nat) (enter : Bool) : Code dataWidth :=
  if enter then .cpu (WordHashCommonBackendRAMNativeFrame.current dataWidth .entered)
    (WordHashCommonBackendRAMFrameSnapshot.code dataWidth)
  else WordHashCommonBackendRAMFrameSnapshot.code dataWidth

theorem run_refines (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (run (code dataWidth enter) ⟨state.val,registers⟩).1.cpu=
      (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid).1.val ∧
    (run (code dataWidth enter) ⟨state.val,registers⟩).2=true ∧
    (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid).2=
      some (WordHashCommonBackendRAMOutputMachine.lowerFrame dataWidth
        (run (code dataWidth enter) ⟨state.val,registers⟩).1.output.frame) := by
  have lower (frame : WordHashFlatControl.Frame dataWidth) :
      WordHashCommonBackendRAMOutputMachine.lowerFrame dataWidth (embedFrame dataWidth frame)=frame := by
    simp only [WordHashCommonBackendRAMOutputMachine.lowerFrame,embedFrame,
      WordHashCommonBackendRAMOutputMachine.mapFrame,WordHashCommonWord.lower_embed]
  cases enter with
  | false =>
    have actual:=WordHashCommonBackendRAMFrameSnapshot.run_refines dataWidth state valid registers
    refine ⟨actual.1,actual.2.2,?_⟩
    change some (WordHashCommonBackendCPUFrameRead.run dataWidth state valid).2=
      some (WordHashCommonBackendRAMOutputMachine.lowerFrame dataWidth
        (run (WordHashCommonBackendRAMFrameSnapshot.code dataWidth) ⟨state.val,registers⟩).1.output.frame)
    rw [actual.2.1,lower]
  | true =>
    have actual:=WordHashCommonBackendRAMFrameSnapshot.run_refines dataWidth
      (WordHashCommonBackendCPUCurrentFrame.run dataWidth .entered state valid)
      (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth .entered state valid) registers
    simp only [code,ite_true,run,WordHashCommonBackendRAMNativeFrame.current_run dataWidth .entered state valid]
    refine ⟨actual.1,actual.2.2,?_⟩
    rw [actual.2.1,lower]
    rfl

theorem cost_bound (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (profile (code dataWidth enter) ⟨state.val,registers⟩).2≤
      (if enter then WordHashCommonBackendCPUCurrentFrame.charge dataWidth .entered state valid else 0)+676 := by
  cases enter with
  | false => exact WordHashCommonBackendRAMFrameSnapshot.cost_bound dataWidth state valid registers
  | true =>
    have tail:=WordHashCommonBackendRAMFrameSnapshot.cost_bound dataWidth
      (WordHashCommonBackendCPUCurrentFrame.run dataWidth .entered state valid)
      (WordHashCommonBackendCPUCurrentFrame.valid_after dataWidth .entered state valid) registers
    simp only [code,ite_true,profile,WordHashCommonBackendCPUTargetRuntime.erasure,
      WordHashCommonBackendRAMNativeFrame.current_run dataWidth .entered state valid,
      WordHashCommonBackendRAMNativeFrame.current_cost dataWidth .entered state valid]
    exact Nat.add_le_add_left tail _

theorem correct_cost (dataWidth : Nat) (enter : Bool) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (run (code dataWidth enter) ⟨state.val,registers⟩).1.cpu=
      (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid).1.val ∧
    (run (code dataWidth enter) ⟨state.val,registers⟩).2=true ∧
    (WordHashCommonBackendCPUFrameReturn.run dataWidth enter state valid).2=
      some (WordHashCommonBackendRAMOutputMachine.lowerFrame dataWidth
        (run (code dataWidth enter) ⟨state.val,registers⟩).1.output.frame) ∧
    (profile (code dataWidth enter) ⟨state.val,registers⟩).2≤
      (if enter then WordHashCommonBackendCPUCurrentFrame.charge dataWidth .entered state valid else 0)+676 := by
  have actual:=run_refines dataWidth enter state valid registers
  exact ⟨actual.1,actual.2.1,actual.2.2,cost_bound dataWidth enter state valid registers⟩

end DynamicLexBFS.WordHashCommonBackendRAMFrameReturnProgram
