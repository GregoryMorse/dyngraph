module
public import WordHashCommonBackendCPUOwnedCommit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCommitResult
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedCommit.run

theorem correct_cost (dataWidth : Nat) (actual : Live dataWidth × Bool) (valid : Valid dataWidth actual.1)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (correct : Spec dataWidth actual expected input) :
    let finished:=WordHashPhysicalStep.finish input.limit input.packet input.value input.frame expected.core
    Spec dataWidth (WordHashCommonBackendCPUOwnedCommit.run dataWidth actual.1 valid,actual.2)
      ⟨finished,(WordHashFlatABI.view finished.store).frame,expected.accepted⟩ (WordHashCommonBackendIncomingBuild.input finished) ∧
      WordHashCommonBackendCPUOwnedCommit.charge dataWidth actual.1 valid≤WordHashCommonROMNativeCall.allowance+3476 := by
  obtain ⟨physical,⟨view,b,c,k,o⟩,same⟩:=correct.represented
  have commit:=WordHashCommonBackendCPUOwnedCommit.correct_cost dataWidth actual.1 valid view input physical b c k o
  have finishedCore : (WordHashCommonBackendOwnedCommit.reference input physical).core=
      WordHashPhysicalStep.finish input.limit input.packet input.value input.frame expected.core := by
    rw [WordHashCommonBackendOwnedCommit.reference_finish,same]
  have inputSame : WordHashCommonBackendOwnedCommit.outputInput input physical=
      WordHashCommonBackendIncomingBuild.input (WordHashPhysicalStep.finish input.limit input.packet input.value input.frame expected.core) :=
    congrArg WordHashCommonBackendIncomingBuild.input finishedCore
  have result:=commit.1
  rw [inputSame] at result
  exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ result finishedCore rfl rfl correct.accepted,commit.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUCommitResult
