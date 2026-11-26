module
public import WordHashCommonBackendRAMOutputProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMWordCapture
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMOutputMachine (State Registers captured valueAddress dataMask data_width embedFrame)
open WordHashCommonBackendRAMOutputProgram (Code run profile capture)
open WordHashFrameReadProgram (Field put)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashInteriorUnlinkCost (Source)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUWordRead.raw WordHashCommonBackendCPUWordRead.value
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUWordRead.charge

def «prefix» (dataWidth : Nat) (program : WordHashCommonBackendCPUTarget.Program dataWidth)
    (field : Field) (next : Code dataWidth) : Code dataWidth := .cpu program (capture dataWidth field next)

def code (dataWidth : Nat) (source : Source) (field : Field) (next : Code dataWidth) : Code dataWidth :=
  «prefix» dataWidth (WordHashCommonBackendCPUWordRead.program dataWidth source) field next

theorem prefix_profile (dataWidth : Nat) (program : WordHashCommonBackendCPUTarget.Program dataWidth)
    (field : Field) (next : Code dataWidth) (state : State dataWidth) :
    profile («prefix» dataWidth program field next) state=
      let before:=WordHashCommonBackendCPUTarget.execute program state.cpu
      let tail:=profile next (captured dataWidth field {state with cpu:=before.1})
      (tail.1,before.2+4+tail.2) := by
  simp only [«prefix»,profile,WordHashCommonBackendRAMOutputProgram.capture_profile]
  apply Prod.ext
  · rfl
  · omega

theorem prefix_run (dataWidth : Nat) (program : WordHashCommonBackendCPUTarget.Program dataWidth)
    (field : Field) (next : Code dataWidth) (state : State dataWidth) :
    run («prefix» dataWidth program field next) state=
      run next (captured dataWidth field
        {state with cpu:=WordHashCommonBackendCPUTargetRuntime.run program state.cpu}) := by
  simp only [«prefix»,run,WordHashCommonBackendRAMOutputProgram.capture_run]

-- A proof reference only. Neither the emitted code nor its runtime calls this.
def reference (dataWidth : Nat) (source : Source) (field : Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) : State dataWidth :=
  let old:=WordHashCommonBackendCPUWordRead.run dataWidth source state valid
  ⟨old.1.val,⟨put registers.frame field (WordHashCommonWord.embed (data_width dataWidth) old.2),
    valueAddress dataWidth,dataMask dataWidth⟩⟩

theorem prepared (dataWidth : Nat) (source : Source) (field : Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    captured dataWidth field
      ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUWordRead.program dataWidth source) state.val,registers⟩=
      reference dataWidth source field state valid registers := by
  simp only [captured,reference,WordHashCommonBackendCPUWordRead.run,WordHashCommonBackendCPUWordRead.value,
    WordHashCommonBackendCPUWordRead.raw,valueAddress,WordHashCommonBackendRAMOutputMachine.mask_lower]

theorem charge_function (dataWidth : Nat) (source : Source) :
    (fun state : Live dataWidth=>(WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUWordRead.program dataWidth source) state.val).2)=
      WordHashCommonBackendCPUWordRead.charge dataWidth source := by
  unfold WordHashCommonBackendCPUWordRead.charge WordHashCommonBackendCPUWordRead.profile
  rfl

theorem step_profile (dataWidth : Nat) (source : Source) (field : Field) (next : Code dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (code dataWidth source field next) ⟨state.val,registers⟩=
      let tail:=profile next (reference dataWidth source field state valid registers)
      (tail.1,WordHashCommonBackendCPUWordRead.charge dataWidth source state+4+tail.2) := by
  rw [←charge_function]
  simpa only [code,WordHashCommonBackendCPUTargetRuntime.erasure,
    prepared dataWidth source field state valid registers] using
    prefix_profile dataWidth (WordHashCommonBackendCPUWordRead.program dataWidth source) field next ⟨state.val,registers⟩

theorem step_run (dataWidth : Nat) (source : Source) (field : Field) (next : Code dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    run (code dataWidth source field next) ⟨state.val,registers⟩=
      run next (reference dataWidth source field state valid registers) := by
  simpa only [code,prepared dataWidth source field state valid registers] using
    prefix_run dataWidth (WordHashCommonBackendCPUWordRead.program dataWidth source) field next ⟨state.val,registers⟩

theorem reference_frame (dataWidth : Nat) (source : Source) (field : Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) (frame : WordHashFlatControl.Frame dataWidth)
    (before : registers.frame=embedFrame dataWidth frame) :
    (reference dataWidth source field state valid registers).output.frame=embedFrame dataWidth
      (put frame field (WordHashCommonBackendCPUWordRead.run dataWidth source state valid).2) := by
  simp only [reference,before,embedFrame,WordHashCommonBackendRAMOutputMachine.map_put]

theorem reference_cpu (dataWidth : Nat) (source : Source) (field : Field) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (reference dataWidth source field state valid registers).cpu=
      (WordHashCommonBackendCPUWordRead.run dataWidth source state valid).1.val := by
  rfl

theorem source_bound (dataWidth : Nat) (source : Source) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUWordRead.charge dataWidth source state≤40 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact (WordHashCommonBackendCPUWordRead.correct_cost dataWidth source state
    ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).2.2

theorem source_once (dataWidth : Nat) (source : Source) (field : Field) (state : State dataWidth) :
    WordHashCommonBackendRAMOutputProgram.cpuCalls (code dataWidth source field (.stop true)) state=1 := by
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMWordCapture
