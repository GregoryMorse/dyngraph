module
public import WordHashCommonBackendRAMNativeFrame
public import WordHashCommonBackendRAMOutputContinuation
public import WordHashCommonBackendRAMDecisionProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMSelectorProgram
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPUTarget (Program execute)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMOutputMachine (State Registers)
open WordHashCommonBackendRAMOutputProgram (Code run profile)
open WordHashCommonBackendRAMDecisionProgram (Agreement)
open WordHashCommonBackendOwnedSelector (saveCode restoreCode save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid
  WordHashCommonBackendOwnedSelectorCode.code WordHashCommonBackendRAMDecisionProgram.compile

def stack (dataWidth : Nat) (base : Word dataWidth) (instructions : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly instructions) : Program dataWidth :=
  WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.compile dataWidth base instructions supported)

def start (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (stack dataWidth base saveCode save_supported) (WordHashCommonBackendRAMNativeFrame.owned dataWidth .normalize)

def code (dataWidth : Nat) (base : Word dataWidth) : Code dataWidth :=
  .cpu (start dataWidth base)
    (WordHashCommonBackendRAMOutputContinuation.appendCPU
      (WordHashCommonBackendRAMDecisionProgram.compile dataWidth WordHashCommonBackendOwnedSelectorCode.code)
      (stack dataWidth base restoreCode restore_supported))

theorem start_run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUTargetRuntime.run (start dataWidth base) state.val=
      (WordHashCommonBackendCPUSelector.normalized dataWidth base state valid).val := by
  rw [start,WordHashCommonBackendCPUTargetRuntime.run]
  exact WordHashCommonBackendRAMNativeFrame.owned_run dataWidth .normalize
    (WordHashCommonBackendCPUSelector.saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)

theorem start_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    (execute (start dataWidth base) state.val).2=
      (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
      (WordHashCommonBackendCPUOwnedFrame.profile dataWidth .normalize
        (WordHashCommonBackendCPUSelector.saved dataWidth base state)
        (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)).2 := by
  have savedState : WordHashCommonBackendCPUTargetRuntime.run (stack dataWidth base saveCode save_supported) state.val=
      (WordHashCommonBackendCPUSelector.saved dataWidth base state).val := by rfl
  have sequence (first second : Program dataWidth)
      (physical : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)) :
      (execute (.sequence first second) physical).2=(execute first physical).2+
        (execute second (WordHashCommonBackendCPUTargetRuntime.run first physical)).2 := by
    simp only [execute,WordHashCommonBackendCPUTargetRuntime.erasure]
  have stackCost (instructions : List WordHashInteriorUnlinkCost.Instruction)
      (supported : WordHashPhysicalStack.codeOnly instructions) (current : Live dataWidth) :
      (execute (stack dataWidth base instructions supported) current.val).2=
        (WordHashCommonBackendCPUResume.listProfile dataWidth base instructions supported current).2 := by rfl
  rw [start,sequence (stack dataWidth base saveCode save_supported)
    (WordHashCommonBackendRAMNativeFrame.owned dataWidth .normalize) state.val,savedState]
  have add (a b c d : Nat) (first : a=b) (second : c=d) : a+c=b+d := by
    rw [first,second]
  exact add _ _ _ _ (stackCost saveCode save_supported state)
    (WordHashCommonBackendRAMNativeFrame.owned_cost dataWidth .normalize
      (WordHashCommonBackendCPUSelector.saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid))

theorem append_agreement (dataWidth : Nat) (actual : State dataWidth×Bool)
    (expected : Live dataWidth×Option (Word dataWidth)) (after : Program dataWidth) (following : Live dataWidth)
    (same : Agreement dataWidth actual expected)
    (moved : WordHashCommonBackendCPUTargetRuntime.run after expected.1.val=following.val) :
    Agreement dataWidth ({actual.1 with cpu:=WordHashCommonBackendCPUTargetRuntime.run after actual.1.cpu},actual.2)
      (following,expected.2) := by
  exact ⟨(congrArg (WordHashCommonBackendCPUTargetRuntime.run after) same.1).trans moved,same.2⟩

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (run (code dataWidth base) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUSelector.run dataWidth base state valid) := by
  have selected:=WordHashCommonBackendRAMDecisionProgram.run_refines dataWidth WordHashCommonBackendOwnedSelectorCode.code
    (WordHashCommonBackendCPUSelector.normalized dataWidth base state valid)
    (WordHashCommonBackendCPUSelector.normalized_valid dataWidth base state valid) registers
  rw [code,run,start_run dataWidth base state valid,WordHashCommonBackendRAMOutputContinuation.append_run]
  exact append_agreement dataWidth _ _ _ _ selected (by rfl)

theorem cost_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (profile (code dataWidth base) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUSelector.charge dataWidth base state valid+5 := by
  have selected:=WordHashCommonBackendRAMDecisionProgram.profile_refines dataWidth WordHashCommonBackendOwnedSelectorCode.code
    (WordHashCommonBackendCPUSelector.normalized dataWidth base state valid)
    (WordHashCommonBackendCPUSelector.normalized_valid dataWidth base state valid) registers
  have transport (instructions : List WordHashInteriorUnlinkCost.Instruction)
      (supported : WordHashPhysicalStack.codeOnly instructions)
      (actual : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (expected : Live dataWidth×Option (Word dataWidth)) (same : actual=expected.1.val) :
      (execute (stack dataWidth base instructions supported) actual).2=
        WordHashCommonBackendCPUOptionStack.charge dataWidth base instructions supported expected := by
    as_aux_lemma =>
      rw [same]
      rfl
  have restored:=transport restoreCode restore_supported _
    (WordHashCommonBackendCPUSelector.selected dataWidth base state valid) selected.1.1
  have joined (first after : Program dataWidth) (body : Code dataWidth) (initial : State dataWidth)
      (middle : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (spent budget restoredCost : Nat)
      (moved : WordHashCommonBackendCPUTargetRuntime.run first initial.cpu=middle)
      (beforeCost : (execute first initial.cpu).2=spent)
      (bodyCost : (profile body ⟨middle,initial.output⟩).2≤budget+5)
      (afterCost : (execute after (profile body ⟨middle,initial.output⟩).1.1.cpu).2=restoredCost) :
      (profile (.cpu first (WordHashCommonBackendRAMOutputContinuation.appendCPU body after)) initial).2≤
        spent+budget+restoredCost+5 := by
    as_aux_lemma =>
      rw [profile,WordHashCommonBackendCPUTargetRuntime.erasure,moved,
        WordHashCommonBackendRAMOutputContinuation.append_profile]
      dsimp only
      rw [beforeCost,afterCost]
      omega
  exact joined (start dataWidth base) (stack dataWidth base restoreCode restore_supported)
    (WordHashCommonBackendRAMDecisionProgram.compile dataWidth WordHashCommonBackendOwnedSelectorCode.code)
    ⟨state.val,registers⟩ _ _ _ _ (start_run dataWidth base state valid)
    (start_cost dataWidth base state valid) selected.2 restored

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) (hword : 7<2^dataWidth) :
    Agreement dataWidth (run (code dataWidth base) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUSelector.run dataWidth base state valid) ∧
    (profile (code dataWidth base) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUSelector.bound+5 := by
  have savedValid:=valid
  unfold Valid at valid
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPUSelector.correct_cost dataWidth base state savedValid
    view input physical bank control cache owned hword
  exact ⟨run_refines dataWidth base state savedValid registers,
    Nat.le_trans (cost_bound dataWidth base state savedValid registers) (Nat.add_le_add_right old.2.2 5)⟩

end DynamicLexBFS.WordHashCommonBackendRAMSelectorProgram
