module
public import WordHashCommonBackendCPUOwnedSinglePut
public import WordHashCommonBackendCPUOwnedRawControlPut
public import WordHashCommonBackendOwnedRawControlPut
public import WordHashCommonBackendOwnedPutPhysicalCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBudgetPut

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonROMNativeCall (allowance)

attribute [local irreducible] allowance WordHashCommonBackendBankPutCore.charge
  WordHashCommonBackendCPUPutCore.bound WordHashCommonBackendCPUPutCases.afterBound WordHashCommonBackendPutCases.afterBound
  WordHashCommonBackendBankPutCore.searched WordHashInteriorStore.test
  WordHashPhysicalKernels.prepareQuery WordHashPhysicalCaller.raw
  WordHashCommonBackendOwnedPut.bodyCharge WordHashCommonBackendOwnedControlPut.charge
  WordHashCommonBackendOwnedRawControlPut.charge WordHashCommonBackendCPUOwnedRawPut.bound
  WordHashCommonBackendCPUOwnedPut.bound WordHashCommonBackendCPUOwnedControlPut.bound

def scale : Nat := 1048576

theorem add (a b x y : Nat) (first : a≤scale*x) (second : b≤scale*y) : a+b≤scale*(x+y) := by
  simpa (config := { implicitDefEqProofs := false }) only [Nat.mul_add] using Nat.add_le_add first second

theorem put_cases {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUPutCases.afterBound base physical≤scale*WordHashCommonBackendPutCases.afterBound base physical := by
  unfold WordHashCommonBackendCPUPutCases.afterBound WordHashCommonBackendPutCases.afterBound
  by_cases missing : WordHashInteriorStore.test WordHashWordPut.missing physical.store=true
  · by_cases room : WordHashInteriorStore.test WordHashWordPut.room physical.store=true
    · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,ite_eq_left room]
      unfold scale
      omega
    · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,ite_eq_right room]
      unfold scale
      omega
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_right missing]
    change 117+((allowance+55)+((allowance+295+(allowance+678)*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)).store).2)+
      448*WordHashInteriorKernelCost.overwriteInputsCode.length+(allowance+55))+(allowance+55))≤
      scale*(15+(allowance+((allowance+30+(allowance+79)*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)).store).2)+
        56*WordHashInteriorKernelCost.overwriteInputsCode.length+allowance)+allowance))
    have arithmetic (a q size : Nat) :
        117+((a+55)+((a+295+(a+678)*q)+448*size+(a+55))+(a+55))≤
        scale*(15+(a+((a+30+(a+79)*q)+56*size+a)+a)) := by
      as_aux_lemma =>
        simp (config := { implicitDefEqProofs := false }) only [scale,Nat.add_mul,Nat.mul_add]
        omega
    exact arithmetic allowance
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)).store).2
      WordHashInteriorKernelCost.overwriteInputsCode.length

theorem put_core {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUPutCore.bound base physical≤scale*WordHashCommonBackendBankPutCore.charge base physical := by
  have child:=put_cases base (WordHashCommonBackendBankPutCore.searched base physical)
  unfold WordHashCommonBackendCPUPutCore.bound WordHashCommonBackendCPUPutCore.startBound WordHashCommonBackendBankPutCore.charge
  change (allowance+55)+(allowance+295+(allowance+678)*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)).store).2)+
      WordHashCommonBackendCPUPutCases.afterBound base (WordHashCommonBackendBankPutCore.searched base physical)≤
    scale*(allowance+(allowance+30+(allowance+79)*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)).store).2)+
      WordHashCommonBackendPutCases.afterBound base (WordHashCommonBackendBankPutCore.searched base physical))
  have arithmetic (a q x y : Nat) (bounded : y≤scale*x) :
      (a+55)+(a+295+(a+678)*q)+y≤scale*(a+(a+30+(a+79)*q)+x) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.add_mul,Nat.mul_add] at bounded ⊢
      omega
  exact arithmetic allowance
    (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
      (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)).store).2 _ _ child

theorem owned_raw_put (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedRawPut.bound dataWidth base destination key payload input physical≤
      scale*WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical := by
  have child:=put_core base (WordHashCommonBackendOwnedPutPhysicalCharge.kernelInput destination key payload input physical)
  unfold WordHashCommonBackendCPUOwnedRawPut.bound WordHashCommonBackendCPUBankPut.bound
    WordHashCommonBackendCPUBankPutReturn.installedBound WordHashCommonBackendCPUBankPutReturn.bound
    WordHashCommonBackendOwnedPut.bodyCharge
  change 1448+((2133+(allowance+55)+(allowance+55)+434)+(31+
    (WordHashCommonBackendCPUPutCore.bound base
      (WordHashCommonBackendOwnedPutPhysicalCharge.kernelInput destination key payload input physical)+(allowance+55))))≤
    scale*((((474+allowance+allowance)+57)+7)+WordHashCommonBackendBankPutCore.charge base
      (WordHashCommonBackendOwnedPutPhysicalCharge.kernelInput destination key payload input physical)+allowance)
  have arithmetic (a x y : Nat) (bounded : y≤scale*x) :
      1448+((2133+(a+55)+(a+55)+434)+(31+(y+(a+55))))≤
        scale*((((474+a+a)+57)+7)+x+a) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at bounded ⊢
      omega
  exact arithmetic allowance _ _ child

theorem owned_put (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedPut.bound dataWidth base destination key payload input physical≤
      scale*(181+WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical+12) := by
  have child:=owned_raw_put dataWidth base destination key payload input physical
  unfold WordHashCommonBackendCPUOwnedPut.bound
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at child ⊢
  omega

theorem raw_control_put (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedRawControlPut.bound dataWidth base destination key payload input physical≤
      scale*WordHashCommonBackendOwnedRawControlPut.charge base destination key payload input physical := by
  have child:=owned_raw_put dataWidth base destination key payload input (WordHashCommonBackendOwnedRefresh.reference destination input physical)
  unfold WordHashCommonBackendCPUOwnedRawControlPut.bound WordHashCommonBackendOwnedRawControlPut.charge
    WordHashCommonBackendOwnedRawControlPut.stageCharge WordHashCommonBackendOwnedControlPut.refreshBound
  simp (config := { implicitDefEqProofs := false }) only [scale,←WordHashCommonROMNativeAllowanceValue.value_eq,WordHashCommonROMNativeAllowanceValue.value,Nat.mul_add] at child ⊢
  omega

theorem control_put (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedControlPut.bound dataWidth base destination key payload input physical≤
      scale*WordHashCommonBackendOwnedControlPut.charge base destination key payload input physical := by
  have child:=owned_put dataWidth base destination key payload input (WordHashCommonBackendOwnedRefresh.reference destination input physical)
  unfold WordHashCommonBackendCPUOwnedControlPut.bound WordHashCommonBackendOwnedControlPut.charge
    WordHashCommonBackendOwnedControlPut.stageCharge WordHashCommonBackendOwnedControlPut.refreshBound
  simp (config := { implicitDefEqProofs := false }) only [scale,←WordHashCommonROMNativeAllowanceValue.value_eq,WordHashCommonROMNativeAllowanceValue.value,Nat.mul_add] at child ⊢
  omega

theorem single_put (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedSinglePut.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedSinglePut.charge base input physical := by
  have child:=control_put dataWidth base false WordHashCommonBackendOwnedDualSuccess.retainedKey
    WordHashCommonBackendOwnedDualSuccess.retainedValue input physical
  unfold WordHashCommonBackendCPUOwnedSinglePut.bound WordHashCommonBackendOwnedSinglePut.charge
    WordHashCommonBackendOwnedSingleFrame.bound WordHashCommonBackendOwnedFrame.bound
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at child ⊢
  omega

end DynamicLexBFS.WordHashCommonBackendCPUBudgetPut
