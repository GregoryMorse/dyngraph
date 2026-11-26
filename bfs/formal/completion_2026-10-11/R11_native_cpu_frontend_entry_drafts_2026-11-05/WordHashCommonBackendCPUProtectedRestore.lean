module
public import WordHashCommonBackendCPUCoreCall
public import WordHashCommonBackendOwnedProtectedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProtectedRestore
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedProtectedCall (restoreCode)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (actual : Live dataWidth × Bool)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (correct : Spec dataWidth actual expected input) :
    Spec dataWidth
      (WordHashCommonBackendCPUCoreList.run dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations) actual.1,actual.2)
      {expected with core:=WordHashPhysicalStack.run base.val restoreCode expected.core} input ∧
      (WordHashCommonBackendCPUResume.listProfile dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations) actual.1).2≤448*restoreCode.length := by
  obtain ⟨physical,⟨view,b,c,k,o⟩,same⟩:=correct.represented
  have restore:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations)
    actual.1 view input physical b c k o
  have restoredCore : (WordHashCommonBackendOwnedStack.reference base restoreCode physical).core=
      WordHashPhysicalStack.run base.val restoreCode expected.core := congrArg (WordHashPhysicalStack.run base.val restoreCode) same
  exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ restore.1 restoredCore correct.frame
    (correct.heap.trans (WordHashProtectedStackCode.restore_heap base.val WordHashCallerLayout.locations expected.core).symm) correct.accepted,restore.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUProtectedRestore
