module
public import WordHashCommonBackendScheduledPutPhysicalCharge
public import WordHashCommonBackendScheduledErasePhysicalCharge
public import WordHashCommonBackendSinglePutPhysicalCharge
public import WordHashCommonBackendSingleErasePhysicalCharge
public import WordHashCommonBackendOwnedCoreBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCoreBodyPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedCoreBody (logicalEdit)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashPhysicalScheduleCost.putProfile WordHashPhysicalScheduleCost.eraseProfile
  WordHashPhysicalControlFrontCost.putProfile WordHashPhysicalControlFrontCost.eraseProfile
  WordHashPhysicalCoreCost.finishDualProfile WordHashPhysicalCoreCost.finishPutProfile WordHashPhysicalCoreCost.finishEraseProfile

def profile {width : Nat} (base : Word width) (edit : Edit) (input : Input width)
    (physical : WordHashPhysicalStack.State width) :=
  WordHashPhysicalCoreCost.bodyProfile base.val input.limit input.frame input.packet (logicalEdit edit input) physical

def branches : Nat := WordHashCommonBackendSinglePutPhysicalCharge.factor+
  WordHashCommonBackendSingleErasePhysicalCharge.factor+WordHashCommonBackendScheduledPutPhysicalCharge.factor+
  WordHashCommonBackendScheduledErasePhysicalCharge.factor

def overhead : Nat := WordHashCommonBackendOwnedFinishDual.bound+18
def factor : Nat := branches+overhead

theorem profile_positive {width : Nat} (base : Word width) (edit : Edit) (input : Input width)
    (physical : WordHashPhysicalStack.State width) : 1≤(profile base edit input physical).2 := by
  cases edit <;> dsimp only [profile,logicalEdit,WordHashPhysicalCoreCost.bodyProfile]
  all_goals split <;> omega

theorem charge {width : Nat} (base : Word width) (edit : Edit) (hword : 7<2^width) (input : Input width)
    (physical : WordHashPhysicalStack.State width) :
    WordHashCommonBackendOwnedCoreBody.charge base edit input physical≤factor*(profile base edit input physical).2 := by
  have factors : WordHashCommonBackendSinglePutPhysicalCharge.factor≤branches ∧
      WordHashCommonBackendSingleErasePhysicalCharge.factor≤branches ∧
      WordHashCommonBackendScheduledPutPhysicalCharge.factor≤branches ∧
      WordHashCommonBackendScheduledErasePhysicalCharge.factor≤branches := by
    unfold branches
    omega
  have fixedPart : overhead≤overhead*(profile base edit input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead (profile_positive base edit input physical)
  by_cases active : input.frame.tag.val=1
  · cases edit with
    | put =>
      have child:=WordHashCommonBackendScheduledPutPhysicalCharge.charge base hword input (WordHashPhysicalCore.control input.frame physical)
      have included : (WordHashCommonBackendScheduledPutPhysicalCharge.profile base input
          (WordHashPhysicalCore.control input.frame physical)).2≤(profile base .put input physical).2 := by
        dsimp only [profile,logicalEdit,WordHashPhysicalCoreCost.bodyProfile]
        rw [ite_eq_left active]
        dsimp only [WordHashPhysicalCoreCost.migratingProfile,WordHashCommonBackendScheduledPutPhysicalCharge.profile]
        omega
      have scaled:=Nat.le_trans child (Nat.mul_le_mul factors.2.2.1 included)
      simp only [WordHashCommonBackendOwnedCoreBody.charge,WordHashCommonBackendOwnedCoreBody.branchCharge,
        active,ite_true,WordHashCommonBackendOwnedMigrating.charge,WordHashCommonBackendOwnedMigrating.priorCharge]
      unfold factor
      rw [Nat.add_mul]
      unfold overhead at fixedPart ⊢
      omega
    | erase =>
      have child:=WordHashCommonBackendScheduledErasePhysicalCharge.charge base hword input (WordHashPhysicalCore.control input.frame physical)
      have included : (WordHashCommonBackendScheduledErasePhysicalCharge.profile base input
          (WordHashPhysicalCore.control input.frame physical)).2≤(profile base .erase input physical).2 := by
        dsimp only [profile,logicalEdit,WordHashPhysicalCoreCost.bodyProfile]
        rw [ite_eq_left active]
        dsimp only [WordHashPhysicalCoreCost.migratingProfile,WordHashCommonBackendScheduledErasePhysicalCharge.profile]
        omega
      have scaled:=Nat.le_trans child (Nat.mul_le_mul factors.2.2.2 included)
      simp only [WordHashCommonBackendOwnedCoreBody.charge,WordHashCommonBackendOwnedCoreBody.branchCharge,
        active,ite_true,WordHashCommonBackendOwnedMigrating.charge,WordHashCommonBackendOwnedMigrating.priorCharge]
      unfold factor
      rw [Nat.add_mul]
      unfold overhead at fixedPart ⊢
      omega
  · cases edit with
    | put =>
      have child:=WordHashCommonBackendSinglePutPhysicalCharge.charge base input (WordHashPhysicalCore.control input.frame physical)
      rw [WordHashCommonBackendSinglePutPhysicalCharge.body_profile base input
        (WordHashPhysicalCore.control input.frame physical) active rfl rfl] at child
      change WordHashCommonBackendOwnedSinglePut.charge base input (WordHashPhysicalCore.control input.frame physical)≤
        WordHashCommonBackendSinglePutPhysicalCharge.factor*(profile base .put input physical).2 at child
      have scaled:=Nat.le_trans child (Nat.mul_le_mul_right _ factors.1)
      simp only [WordHashCommonBackendOwnedCoreBody.charge,WordHashCommonBackendOwnedCoreBody.branchCharge,
        active,ite_false,WordHashCommonBackendOwnedNonMigrating.charge,WordHashCommonBackendOwnedNonMigrating.branchCharge]
      unfold factor
      rw [Nat.add_mul]
      unfold overhead at fixedPart ⊢
      omega
    | erase =>
      have child:=WordHashCommonBackendSingleErasePhysicalCharge.charge base input (WordHashPhysicalCore.control input.frame physical)
      rw [WordHashCommonBackendSingleErasePhysicalCharge.body_profile base input
        (WordHashPhysicalCore.control input.frame physical) active rfl rfl] at child
      change WordHashCommonBackendOwnedSingleErase.charge base input (WordHashPhysicalCore.control input.frame physical)≤
        WordHashCommonBackendSingleErasePhysicalCharge.factor*(profile base .erase input physical).2 at child
      have scaled:=Nat.le_trans child (Nat.mul_le_mul_right _ factors.2.1)
      simp only [WordHashCommonBackendOwnedCoreBody.charge,WordHashCommonBackendOwnedCoreBody.branchCharge,
        active,ite_false,WordHashCommonBackendOwnedNonMigrating.charge,WordHashCommonBackendOwnedNonMigrating.branchCharge]
      unfold factor
      rw [Nat.add_mul]
      unfold overhead at fixedPart ⊢
      omega

theorem native_run_charge (width : Nat) (base : Word width) (edit : Edit) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalStack.State width)
    (h : Rep state.current.control (WordHashPhysicalCore.control input.frame physical))
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (current : WordHashCommonBackendOwnedCoreTag.Current input physical) :
    (WordHashCommonBackendOwnedCoreBody.run width base edit state ready hword).2≤factor*(profile base edit input physical).2 := by
  have actual:=WordHashCommonBackendOwnedCoreBody.run_correct_cost width base edit state ready hword input physical h cache owned current
  exact Nat.le_trans actual.charged (charge base edit hword input physical)
end DynamicLexBFS.WordHashCommonBackendCoreBodyPhysicalCharge
