module
public import WordHashCommonBackendRAMPreparationFinish

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationInner
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMWordTransfer (Program profile)
open WordHashCommonBackendRAMOutputMachine (Registers data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendRAMFrameReturnCost (Agreement)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUOwnedGuard.run

def continued (dataWidth : Nat) (limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  WordHashCommonBackendRAMProducerStages.guard dataWidth (.register (.frame .current .tag)) (.literal 1) .equal
    (WordHashCommonBackendRAMFrameReturnCost.code dataWidth false)
    (WordHashCommonBackendRAMPreparationFinish.code dataWidth limit present)

def code (dataWidth : Nat) (limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  .cpu (WordHashCommonBackendRAMNativeFrame.owned dataWidth .normalize) (continued dataWidth limit present)

theorem continue_profile (dataWidth : Nat) (limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (continued dataWidth limit present) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUPreparationInner.continueRun dataWidth limit (if present then some supply else none) state valid) ∧
    (profile (continued dataWidth limit present) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUPreparationInner.continueCharge dataWidth limit (if present then some supply else none) state valid+84 := by
  let checked:=WordHashCommonBackendCPUPreparationInner.tested dataWidth state
  have ready:=WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth
    (.register (.frame .current .tag)) (.literal 1) .equal state valid
  have first:=WordHashCommonBackendRAMFrameReturnCost.profile_refines dataWidth false checked.1 ready registers
  have second:=WordHashCommonBackendRAMPreparationFinish.profile_refines dataWidth limit supply present checked.1 ready registers supplyWord
  rw [continued,WordHashCommonBackendRAMProducerStages.guard_profile]
  cases flag : checked.2
  all_goals
    simp only [WordHashCommonBackendCPUPreparationInner.continueRun,
      WordHashCommonBackendCPUPreparationInner.continueCharge,
      show WordHashCommonBackendCPUOwnedGuard.run dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state=checked from rfl,
      flag,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨second.1,by have bound:=second.2;omega⟩
  · exact ⟨first.1,by rw [first.2];omega⟩

theorem profile_refines (dataWidth : Nat) (limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    Agreement dataWidth (profile (code dataWidth limit present) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUPreparationInner.run dataWidth limit (if present then some supply else none) state valid) ∧
    (profile (code dataWidth limit present) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUPreparationInner.charge dataWidth limit (if present then some supply else none) state valid+84 := by
  have actual:=continue_profile dataWidth limit supply present
    (WordHashCommonBackendCPUOwnedFrame.run dataWidth .normalize state valid)
    (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid) registers supplyWord
  rw [code,profile,WordHashCommonBackendCPUTargetRuntime.erasure,
    WordHashCommonBackendRAMNativeFrame.owned_run dataWidth .normalize state valid,
    WordHashCommonBackendRAMNativeFrame.owned_cost dataWidth .normalize state valid]
  refine ⟨actual.1,?_⟩
  have bound:=actual.2
  unfold WordHashCommonBackendCPUPreparationInner.charge WordHashCommonBackendCPUPreparationInner.normalized
  omega

end DynamicLexBFS.WordHashCommonBackendRAMPreparationInner
