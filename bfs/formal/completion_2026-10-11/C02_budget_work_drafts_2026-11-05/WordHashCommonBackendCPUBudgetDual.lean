module
public import WordHashCommonBackendCPUBudgetErase
public import WordHashCommonBackendCPUOwnedCoreBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBudgetDual

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUBudgetPut (scale add)
open WordHashCommonROMNativeCall (allowance)

attribute [local irreducible] allowance WordHashCommonBackendOwnedDual.charge
  WordHashCommonBackendOwnedControlErase.charge WordHashCommonBackendOwnedRawControlPut.charge
  WordHashCommonBackendOwnedCapturedDual.charge WordHashCommonBackendOwnedTransfer.charge
  WordHashCommonBackendOwnedDualSuccess.charge WordHashCommonBackendOwnedDualAfterPut.charge
  WordHashCommonBackendCPUOwnedDual.bound WordHashCommonBackendCPUOwnedCapturedDual.bound
  WordHashCommonBackendCPUOwnedControlErase.bound WordHashCommonBackendCPUOwnedRawControlPut.bound
  WordHashCommonBackendCPUOwnedDualAfterPut.bound WordHashCommonBackendCPUOwnedDualSuccess.bound
  WordHashCommonBackendCPUOwnedTransfer.bound

theorem dual_success (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedDualSuccess.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedDualSuccess.charge base input physical := by
  have child:=WordHashCommonBackendCPUBudgetErase.control_erase dataWidth base false WordHashCommonBackendOwnedDualSuccess.retainedKey
    input (WordHashCommonBackendOwnedDualSuccess.recorded physical)
  unfold WordHashCommonBackendCPUOwnedDualSuccess.bound WordHashCommonBackendOwnedDualSuccess.charge
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at child ⊢
  omega

theorem dual_after (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedDualAfterPut.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedDualAfterPut.charge base input physical := by
  have child:=dual_success dataWidth base input physical
  unfold WordHashCommonBackendCPUOwnedDualAfterPut.bound WordHashCommonBackendOwnedDualAfterPut.charge
  by_cases missing : WordHashCommonBackendOwnedDualGuard.missing physical=true
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,scale,Nat.mul_add]
    omega
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_right missing,scale,Nat.mul_add] at child ⊢
    omega

theorem dual (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedDual.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedDual.charge base input physical := by
  unfold WordHashCommonBackendCPUOwnedDual.bound WordHashCommonBackendOwnedDual.charge
  exact add _ _ _ _ (WordHashCommonBackendCPUBudgetPut.raw_control_put dataWidth base true _ _ input physical)
    (dual_after dataWidth base input _)

theorem erase_both (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedEraseBoth.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedEraseBoth.charge base input physical := by
  unfold WordHashCommonBackendCPUOwnedEraseBoth.bound WordHashCommonBackendOwnedEraseBoth.charge
  exact add _ _ _ _ (WordHashCommonBackendCPUBudgetErase.control_erase dataWidth base false _ input physical)
    (WordHashCommonBackendCPUBudgetErase.control_erase dataWidth base true _ _ _)

theorem captured_dual (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedCapturedDual.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedCapturedDual.charge base input physical := by
  have child:=dual dataWidth base (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical
  unfold WordHashCommonBackendCPUOwnedCapturedDual.bound WordHashCommonBackendOwnedCapturedDual.charge
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at child ⊢
  omega

theorem transfer_after (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedTransferAfterLoad.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedTransferAfterLoad.charge base input physical := by
  have child:=captured_dual dataWidth base input physical
  unfold WordHashCommonBackendCPUOwnedTransferAfterLoad.bound WordHashCommonBackendOwnedTransferAfterLoad.charge
  by_cases missing : WordHashCommonBackendOwnedTransferAfterLoad.missing physical=true
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,scale,Nat.mul_add]
    omega
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_right missing,scale,Nat.mul_add] at child ⊢
    omega

theorem transfer (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedTransfer.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedTransfer.charge base input physical := by
  have child:=transfer_after dataWidth base input (WordHashCommonBackendOwnedTransfer.loadedReference base input physical)
  unfold WordHashCommonBackendCPUOwnedTransfer.bound WordHashCommonBackendOwnedTransfer.charge
    WordHashCommonBackendOwnedTransferLoad.bound WordHashCommonBackendOwnedTransferLoad.boundAt
    WordHashCommonBackendOwnedTransferLoad.refreshBoundAt WordHashCommonBackendOwnedTransferLoad.bodyBoundAt
    WordHashCommonBackendOwnedTransferLoad.wordsBoundAt WordHashCommonBackendOwnedLoadSetup.boundAt
    WordHashCommonBackendOwnedLoadSetup.bodyBoundAt
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add,←WordHashCommonROMNativeAllowanceValue.value_eq,WordHashCommonROMNativeAllowanceValue.value] at child ⊢
  omega

theorem batch (dataWidth : Nat) (base : Word dataWidth) (remaining : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedBatch.bound dataWidth base remaining input physical≤
      scale*WordHashCommonBackendOwnedBatch.charge base remaining input physical := by
  induction remaining generalizing input physical with
  | zero => simp (config := { implicitDefEqProofs := false }) only [WordHashCommonBackendCPUOwnedBatch.bound,WordHashCommonBackendOwnedBatch.charge,Nat.mul_zero,Nat.le_refl]
  | succ remaining ih =>
    have first:=transfer dataWidth base input physical
    have tail:=ih (WordHashCommonBackendOwnedTransfer.outputInput base input physical) (WordHashCommonBackendOwnedBatch.nextPhysical base input physical)
    change 4+(if physical.oldCount.val=0 then 0 else WordHashCommonBackendCPUOwnedTransfer.bound dataWidth base input physical+
      WordHashCommonBackendCPUOwnedBatch.bound dataWidth base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
        (WordHashCommonBackendOwnedBatch.nextPhysical base input physical))≤
      scale*(7+(if physical.oldCount.val=0 then 0 else WordHashCommonBackendOwnedTransfer.charge base input physical+
        WordHashCommonBackendOwnedBatch.charge base remaining (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
          (WordHashCommonBackendOwnedBatch.nextPhysical base input physical)))
    by_cases empty : physical.oldCount.val=0
    · simp (config := { implicitDefEqProofs := false }) only [empty,ite_true,scale,Nat.mul_add]
      omega
    · simp (config := { implicitDefEqProofs := false }) only [empty,ite_false,scale,Nat.mul_add] at first tail ⊢
      omega

theorem scheduled_put (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedScheduledPut.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedScheduledPut.charge base input physical := by
  have first:=dual dataWidth base input physical
  have tail:=batch dataWidth base 4 (WordHashCommonBackendOwnedDual.outputInput base input physical)
    (WordHashCommonBackendOwnedScheduledPut.edited base input physical).state
  unfold WordHashCommonBackendCPUOwnedScheduledPut.bound WordHashCommonBackendOwnedScheduledPut.charge
    WordHashCommonBackendOwnedScheduledPut.finishCharge
  cases choice : (WordHashCommonBackendOwnedScheduledPut.edited base input physical).accepted <;>
    simp [scale,Nat.mul_add] at first tail ⊢ <;> omega

theorem scheduled_erase (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedScheduledErase.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedScheduledErase.charge base input physical := by
  have first:=erase_both dataWidth base input physical
  have tail:=batch dataWidth base 4 (WordHashCommonBackendOwnedScheduledErase.afterInput base input physical)
    (WordHashCommonBackendOwnedScheduledErase.erased base input physical)
  unfold WordHashCommonBackendCPUOwnedScheduledErase.bound WordHashCommonBackendOwnedScheduledErase.charge
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at first tail ⊢
  omega

theorem core_body (dataWidth : Nat) (base : Word dataWidth) (edit : WordHashCommonBackendOwnedMigrating.Edit)
    (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUOwnedCoreBody.bound dataWidth base edit input physical≤
      scale*WordHashCommonBackendOwnedCoreBody.charge base edit input physical := by
  have arithmetic (a x y : Nat) (bounded : y≤scale*x) :
      117+(y+(2*a+7168))≤
        scale*(15+1+(x+((174+114+a)+203+(174+114+a)+203)+1+1)) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at bounded ⊢
      omega
  unfold WordHashCommonBackendCPUOwnedCoreBody.bound WordHashCommonBackendOwnedCoreBody.charge WordHashCommonBackendOwnedCoreBody.branchCharge
  by_cases active : input.frame.tag.val=1
  · cases edit with
    | put =>
      have child:=scheduled_put dataWidth base input (WordHashPhysicalCore.control input.frame physical)
      simp (config := { implicitDefEqProofs := false }) only [ite_eq_left active]
      unfold WordHashCommonBackendCPUOwnedMigrating.bound WordHashCommonBackendCPUOwnedMigrating.changedBound
        WordHashCommonBackendOwnedMigrating.charge WordHashCommonBackendOwnedMigrating.priorCharge
        WordHashCommonBackendOwnedFinishDual.bound WordHashCommonBackendOwnedFrame.bound
      change 117+(WordHashCommonBackendCPUOwnedScheduledPut.bound dataWidth base input
        (WordHashPhysicalCore.control input.frame physical)+(2*allowance+7168))≤
        scale*(15+1+(WordHashCommonBackendOwnedScheduledPut.charge base input
          (WordHashPhysicalCore.control input.frame physical)+((174+114+allowance)+203+(174+114+allowance)+203)+1+1))
      exact arithmetic allowance _ _ child
    | erase =>
      have child:=scheduled_erase dataWidth base input (WordHashPhysicalCore.control input.frame physical)
      simp (config := { implicitDefEqProofs := false }) only [ite_eq_left active]
      unfold WordHashCommonBackendCPUOwnedMigrating.bound WordHashCommonBackendCPUOwnedMigrating.changedBound
        WordHashCommonBackendOwnedMigrating.charge WordHashCommonBackendOwnedMigrating.priorCharge
        WordHashCommonBackendOwnedFinishDual.bound WordHashCommonBackendOwnedFrame.bound
      change 117+(WordHashCommonBackendCPUOwnedScheduledErase.bound dataWidth base input
        (WordHashPhysicalCore.control input.frame physical)+(2*allowance+7168))≤
        scale*(15+1+(WordHashCommonBackendOwnedScheduledErase.charge base input
          (WordHashPhysicalCore.control input.frame physical)+((174+114+allowance)+203+(174+114+allowance)+203)+1+1))
      exact arithmetic allowance _ _ child
  · cases edit with
    | put =>
      have child:=WordHashCommonBackendCPUBudgetPut.single_put dataWidth base input (WordHashPhysicalCore.control input.frame physical)
      simp (config := { implicitDefEqProofs := false }) only [ite_eq_right active,WordHashCommonBackendCPUOwnedNonMigrating.bound,WordHashCommonBackendOwnedNonMigrating.charge,
        WordHashCommonBackendOwnedNonMigrating.branchCharge,scale,Nat.mul_add] at child ⊢
      omega
    | erase =>
      have child:=WordHashCommonBackendCPUBudgetErase.single_erase dataWidth base input (WordHashPhysicalCore.control input.frame physical)
      simp (config := { implicitDefEqProofs := false }) only [ite_eq_right active,WordHashCommonBackendCPUOwnedNonMigrating.bound,WordHashCommonBackendOwnedNonMigrating.charge,
        WordHashCommonBackendOwnedNonMigrating.branchCharge,scale,Nat.mul_add] at child ⊢
      omega

end DynamicLexBFS.WordHashCommonBackendCPUBudgetDual
