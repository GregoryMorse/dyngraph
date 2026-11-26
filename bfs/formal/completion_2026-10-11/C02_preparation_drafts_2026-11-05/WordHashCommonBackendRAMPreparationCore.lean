module
public import WordHashCommonBackendRAMPreparationInner
public import WordHashCommonBackendCPUFramePreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationCore
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile run)
open WordHashCommonBackendRAMOutputMachine (Registers State data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMFrameReturnCost (Agreement)
open WordHashCommonBackendRAMSelectorProgram (stack)
open WordHashCommonBackendOwnedPreparation (saveCode restoreCode save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPULookupRound.Ready WordHashCommonBackendCPUInputRuntime.Valid

def started (dataWidth : Nat) (base limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  .cpu (stack dataWidth base saveCode save_supported) (WordHashCommonBackendRAMPreparationInner.code dataWidth limit present)

def code (dataWidth : Nat) (base limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  WordHashCommonBackendRAMWordContinuation.bind (started dataWidth base limit present)
    (.cpu (stack dataWidth base restoreCode restore_supported) (.stop true))
    (.cpu (stack dataWidth base restoreCode restore_supported) (.stop false))

theorem started_profile (dataWidth : Nat) (base limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (started dataWidth base limit present) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUFramePreparation.chosen dataWidth base limit (if present then some supply else none) state valid) ∧
    (profile (started dataWidth base limit present) ⟨state.val,registers⟩).2≤
      (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
        WordHashCommonBackendCPUPreparationInner.charge dataWidth limit (if present then some supply else none)
          (WordHashCommonBackendCPUFramePreparation.saved dataWidth base state)
          (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)+84 := by
  have actual:=WordHashCommonBackendRAMPreparationInner.profile_refines dataWidth limit supply present
    (WordHashCommonBackendCPUFramePreparation.saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) registers supplyWord
  have moved : WordHashCommonBackendCPUTargetRuntime.run (stack dataWidth base saveCode save_supported) state.val=
      (WordHashCommonBackendCPUFramePreparation.saved dataWidth base state).val := by rfl
  have counted : (WordHashCommonBackendCPUTarget.execute (stack dataWidth base saveCode save_supported) state.val).2=
      (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2 := by rfl
  rw [started,profile,WordHashCommonBackendCPUTargetRuntime.erasure,moved,counted]
  exact ⟨actual.1,by have bound:=actual.2;omega⟩

theorem profile_refines (dataWidth : Nat) (base limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (code dataWidth base limit present) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUFramePreparation.run dataWidth base limit (if present then some supply else none) state valid) ∧
    (profile (code dataWidth base limit present) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUFramePreparation.charge dataWidth base limit (if present then some supply else none) state valid+84 := by
  have restore (before : (State dataWidth×Bool)×Nat)
      (chosen : Live dataWidth×Option (WordHashFlatControl.Frame dataWidth))
      (same : Agreement dataWidth before.1 chosen) (charge : Nat)
      (bounded : before.2≤charge+84) (positive : 1≤before.2) :
      let tail:=if before.1.2 then profile (.cpu (stack dataWidth base restoreCode restore_supported) (.stop true)) before.1.1
        else profile (.cpu (stack dataWidth base restoreCode restore_supported) (.stop false)) before.1.1
      Agreement dataWidth tail.1 (WordHashCommonBackendCPUOptionStack.run dataWidth base restoreCode restore_supported chosen) ∧
      before.2-1+tail.2≤charge+WordHashCommonBackendCPUOptionStack.charge dataWidth base restoreCode restore_supported chosen+84 := by
    as_aux_lemma =>
      rw [WordHashCommonBackendRAMCandidateProgram.finish_profile]
      dsimp only
      refine ⟨⟨?_,same.2⟩,?_⟩
      · exact congrArg (WordHashCommonBackendCPUTargetRuntime.run (stack dataWidth base restoreCode restore_supported)) same.1
      · have counter : (WordHashCommonBackendCPUTarget.execute (stack dataWidth base restoreCode restore_supported) before.1.1.cpu).2=
            WordHashCommonBackendCPUOptionStack.charge dataWidth base restoreCode restore_supported chosen := by
          rw [same.1]
          rfl
        rw [counter]
        omega
  have before:=started_profile dataWidth base limit supply present state valid registers supplyWord
  have joined:=restore (profile (started dataWidth base limit present) ⟨state.val,registers⟩)
    (WordHashCommonBackendCPUFramePreparation.chosen dataWidth base limit (if present then some supply else none) state valid)
    before.1 _ before.2 (WordHashCommonBackendRAMWordContinuation.positive dataWidth _ _)
  rw [code,WordHashCommonBackendRAMWordContinuation.bind_profile]
  simpa only [WordHashCommonBackendCPUFramePreparation.run,WordHashCommonBackendCPUFramePreparation.charge] using joined

theorem correct_cost (dataWidth : Nat) (base limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) (hword : 7<2^dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (run (code dataWidth base limit present) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUFramePreparation.run dataWidth base limit (if present then some supply else none) state valid) ∧
    (profile (code dataWidth base limit present) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUFramePreparation.bound+84 := by
  have actual:=profile_refines dataWidth base limit supply present state valid registers supplyWord
  have originalValid:=valid
  unfold Valid at valid
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPUFramePreparation.correct_cost dataWidth base limit (if present then some supply else none)
    state originalValid view input physical bank control cache owned hword
  rw [WordHashCommonBackendRAMWordTransfer.erasure] at actual
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.add_le_add_right old.2.2 84)⟩

end DynamicLexBFS.WordHashCommonBackendRAMPreparationCore
