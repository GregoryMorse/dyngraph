module
public import WordHashCommonBackendCPUBudgetPut
public import WordHashCommonBackendCPUOwnedSingleErase
public import WordHashCommonBackendOwnedSingleErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBudgetErase

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCommonBackendCPUBudgetPut (scale add)
open WordHashCommonROMNativeCall (allowance)

attribute [local irreducible] allowance WordHashCommonBackendOwnedProtectedUnlink.charge
  WordHashInteriorStore.test
  WordHashCommonBackendOwnedFound.charge WordHashCommonBackendOwnedFound.tailCharge
  WordHashCommonBackendOwnedFound.fixedBound WordHashCommonBackendOwnedInside.charge
  WordHashCommonBackendOwnedInside.afterLoadCharge WordHashCommonBackendOwnedControlErase.charge
  WordHashCommonBackendCPUOwnedFound.bound WordHashCommonBackendCPUOwnedFoundTail.protectedBound
  WordHashCommonBackendCPUOwnedFoundTail.bound WordHashCommonBackendCPUOwnedFixed.bound
  WordHashCommonBackendCPUOwnedInsideLoaded.bound WordHashCommonBackendCPUOwnedInsideFrom.bound
  WordHashCommonBackendCPUOwnedInside.bound WordHashCommonBackendCPUOwnedControlErase.bound
  WordHashCommonBackendOwnedEraseFront.searchCharge

theorem fixed (operation : WordHashCommonBackendOwnedFixed.Operation) :
    WordHashCommonBackendCPUOwnedFixed.bound operation≤scale*WordHashCommonBackendOwnedFound.fixedBound operation := by
  have arithmetic (a extra oldExtra : Nat) (bounded : extra≤434) :
      2*a+3635+(1392+((2133+(a+55)+(a+55)+extra)+(a+55)+(a+55))+96)≤
        scale*((174+(474+a+a))+(174+(((474+a+a)+oldExtra)+a+a)+12)) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at bounded ⊢
      omega
  have closeArithmetic (a : Nat) :
      2*a+3635+(1392+((2133+(a+55)+(a+55))+(a+55)+(a+55))+96)≤
        scale*((174+(474+a+a))+(174+((474+a+a)+a+a)+12)) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add]
      omega
  unfold WordHashCommonBackendCPUOwnedFixed.bound WordHashCommonBackendOwnedFound.fixedBound
    WordHashCommonBackendCPUOwnedFixedBody.bound WordHashCommonBackendCPUFixedBank.bound
  cases operation with
  | plant first second third =>
    change 2*allowance+3635+(1392+((2133+(allowance+55)+(allowance+55)+434)+(allowance+55)+(allowance+55))+96)≤
      scale*((174+(474+allowance+allowance))+(174+(((474+allowance+allowance)+57)+allowance+allowance)+12))
    exact arithmetic allowance 434 57 (Nat.le_refl _)
  | close =>
    have frontClosed : WordHashCommonBackendCPUFixedFront.bound .close=
        2133+(allowance+55)+(allowance+55) := by rfl
    have bodyClosed : WordHashCommonBackendOwnedFixed.bodyBound .close=
        (474+allowance+allowance)+allowance+allowance := by rfl
    rw [frontClosed,bodyClosed]
    exact closeArithmetic allowance

theorem protected_unlink (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedFoundTail.protectedBound dataWidth base again destination key input physical≤
      scale*WordHashCommonBackendOwnedProtectedUnlink.charge base again destination key input physical := by
  let body (a v : Nat) : Nat :=
    ((474+a+a)+57)+(2+((a+240)+(((2*a+334)+(a+865))*v+2)+(a+392)))+a
  let full (a v : Nat) : Nat :=
    224+((174+(474+a+a))+(174+(body a v+12)))+224
  have arithmetic (a v : Nat) : 7*a+16619+(3*a+9682)*v≤scale*(full a v) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [full,body,scale,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
  unfold WordHashCommonBackendCPUOwnedFoundTail.protectedBound WordHashCommonBackendOwnedProtectedUnlink.charge
    WordHashCommonBackendOwnedEraseUnlink.charge WordHashCommonBackendOwnedUnlink.charge WordHashCommonBackendUnlinkCall.bodyCharge
    WordHashCommonBackendUnlink.factor WordHashCommonBackendUnlinkDescent.factor WordHashCommonBackendUnlinkUnwind.factor
    WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPUOwnedUnlinkPrepared.visits
  change 7*allowance+16619+(3*allowance+9682)*
      WordHashCommonBackendCPUOwnedProtectedUnlink.visits dataWidth base again destination key input physical≤
    scale*(full allowance (WordHashCommonBackendCPUOwnedProtectedUnlink.visits dataWidth base again destination key input physical))
  exact arithmetic allowance _

theorem found_tail (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedFoundTail.bound dataWidth last base destination input physical≤
      scale*WordHashCommonBackendOwnedFound.tailCharge last base destination input physical := by
  cases last with
  | false =>
    unfold WordHashCommonBackendCPUOwnedFoundTail.bound WordHashCommonBackendOwnedFound.tailCharge
    exact add _ _ _ _ (add _ _ _ _ (protected_unlink dataWidth base true destination _ input physical) (fixed _)) (fixed _)
  | true =>
    unfold WordHashCommonBackendCPUOwnedFoundTail.bound WordHashCommonBackendOwnedFound.tailCharge
    exact fixed .close

theorem found (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedFound.bound dataWidth last base destination input physical≤
      scale*WordHashCommonBackendOwnedFound.charge last base destination input physical := by
  let saved:=WordHashCommonBackendOwnedFound.capturedInput input physical
  have first:=protected_unlink dataWidth base false destination WordHashCommonBackendOwnedFound.firstKey saved physical
  have tail:=found_tail dataWidth last base destination saved (WordHashCommonBackendOwnedFound.firstReference base destination saved physical)
  dsimp only [saved] at first tail
  unfold WordHashCommonBackendCPUOwnedFound.bound WordHashCommonBackendOwnedFound.charge
  simp (config := { implicitDefEqProofs := false }) only [scale,Nat.mul_add] at first tail ⊢
  omega

theorem inside_loaded (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedInsideLoaded.bound dataWidth base destination input physical≤
      scale*WordHashCommonBackendOwnedInside.afterLoadCharge base destination input physical := by
  have child:=found dataWidth (WordHashPhysicalErase.isLast physical.core) base destination input
    (WordHashCommonBackendContextCounters.reference destination physical)
  unfold WordHashCommonBackendCPUOwnedInsideLoaded.bound WordHashCommonBackendOwnedInside.afterLoadCharge
  by_cases missing : WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store=true
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,scale,Nat.mul_add]
    omega
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_right missing,scale,Nat.mul_add] at child ⊢
    omega

theorem inside_from (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedInsideFrom.bound dataWidth base destination input physical≤
      scale*WordHashCommonBackendOwnedInside.fromCharge base destination input physical 0 := by
  have child:=inside_loaded dataWidth base destination input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core}
  unfold WordHashCommonBackendCPUOwnedInsideFrom.bound WordHashCommonBackendOwnedInside.fromCharge
  by_cases missing : WordHashInteriorStore.test WordHashWordErase.missing physical.core.store=true
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_left missing,scale,Nat.mul_add]
    omega
  · simp (config := { implicitDefEqProofs := false }) only [ite_eq_right missing,scale,Nat.mul_add] at child ⊢
    omega

theorem inside (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedInside.bound dataWidth base destination input physical≤
      scale*WordHashCommonBackendOwnedInside.charge base destination input physical := by
  let queried : WordHashPhysicalControl.State dataWidth:={physical with core:=WordHashPhysicalErase.searched base.val physical.core}
  have child:=inside_from dataWidth base destination input queried
  have arithmetic (a q : Nat) : a+743+(a+678)*q≤scale*(56+(a+30+(a+79)*q)) := by
    as_aux_lemma =>
      simp (config := { implicitDefEqProofs := false }) only [scale,Nat.add_mul,Nat.mul_add]
      omega
  have search : allowance+743+WordHashCommonBackendCPULookupLoop.factor*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2≤
      scale*WordHashCommonBackendOwnedEraseFront.searchCharge base physical := by
    unfold WordHashCommonBackendOwnedEraseFront.searchCharge
    change allowance+743+(allowance+678)*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2≤
      scale*(56+(allowance+30+(allowance+79)*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2))
    exact arithmetic allowance _
  have model : WordHashCommonBackendOwnedInside.charge base destination input physical=
      WordHashCommonBackendOwnedEraseFront.searchCharge base physical+
        WordHashCommonBackendOwnedInside.fromCharge base destination input queried 0 := by
    unfold WordHashCommonBackendOwnedInside.charge WordHashCommonBackendOwnedInside.fromCharge
    dsimp only [queried]
    split <;> omega
  rw [model]
  unfold WordHashCommonBackendCPUOwnedInside.bound
  exact add _ _ _ _ search child

theorem control_erase (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedControlErase.bound dataWidth base destination key input physical≤
      scale*WordHashCommonBackendOwnedControlErase.charge base destination key input physical := by
  have child:=inside dataWidth base destination input (WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical)
  unfold WordHashCommonBackendCPUOwnedControlErase.bound WordHashCommonBackendOwnedControlErase.charge
    WordHashCommonBackendOwnedControlErase.stageCharge WordHashCommonBackendOwnedControlErase.refreshBound
  simp (config := { implicitDefEqProofs := false }) only [WordHashCommonBackendOwnedControlErase.preparedReference,WordHashCommonBackendOwnedHashed.bodyBound,
    scale,←WordHashCommonROMNativeAllowanceValue.value_eq,WordHashCommonROMNativeAllowanceValue.value,Nat.mul_add] at child ⊢
  omega

theorem single_erase (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUOwnedSingleErase.bound dataWidth base input physical≤
      scale*WordHashCommonBackendOwnedSingleErase.charge base input physical := by
  have child:=control_erase dataWidth base false WordHashCommonBackendOwnedDualSuccess.retainedKey input physical
  unfold WordHashCommonBackendCPUOwnedSingleErase.bound WordHashCommonBackendOwnedSingleErase.charge
    WordHashCommonBackendOwnedSingleFrame.bound WordHashCommonBackendOwnedFrame.bound
  simp (config := { implicitDefEqProofs := false }) only [scale,←WordHashCommonROMNativeAllowanceValue.value_eq,WordHashCommonROMNativeAllowanceValue.value,Nat.mul_add] at child ⊢
  omega

end DynamicLexBFS.WordHashCommonBackendCPUBudgetErase
