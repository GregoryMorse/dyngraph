module
public import WordHashCommonBackendEraseSearchPhysicalCharge
public import WordHashCommonBackendFoundPhysicalCharge
public import WordHashCommonBackendOwnedInside

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendInsidePhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def queried {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :=
  {physical with core:=WordHashPhysicalErase.searched base.val physical.core}

def loaded {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :=
  {physical with core:=WordHashPhysicalErase.loaded base.val (queried base physical).core}

def profile {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalEraseCost.insideProfile base.val input.limit input.frame destination input.packet physical.core

def afterCost {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : Nat :=
  WordHashWordProgram.testWork WordHashWordErase.loadMissing+32+
    if WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store then 0 else
      WordHashWordProgram.expressionWork WordHashInteriorEraseCost.lastSlotExpr+
        (WordHashPhysicalEraseCallCost.foundProfile (WordHashPhysicalErase.isLast physical.core) base.val input.limit input.frame destination
          (WordHashInteriorStore.context physical.core.store).initialized (WordHashInteriorStore.context physical.core.store).live
          input.packet physical.core).2+64

def afterFactor : Nat := 50+WordHashCommonBackendFoundPhysicalCharge.factor

def factor : Nat := WordHashCommonBackendEraseSearchPhysicalCharge.factor+afterFactor+
  (30+WordHashCommonROMNativeCall.allowance)

theorem synced_profile {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendFoundPhysicalCharge.profile (WordHashPhysicalErase.isLast physical.core) base destination input
        (WordHashCommonBackendContextCounters.reference destination physical)=
      WordHashPhysicalEraseCallCost.foundProfile (WordHashPhysicalErase.isLast physical.core) base.val input.limit input.frame destination
        (WordHashInteriorStore.context physical.core.store).initialized (WordHashInteriorStore.context physical.core.store).live
        input.packet physical.core := by cases destination <;> rfl

theorem after_positive {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤afterCost base destination input physical := by
  unfold afterCost
  omega

theorem after_charge {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedInside.afterLoadCharge base destination input physical≤
      afterFactor*afterCost base destination input physical := by
  have fixedPart : 50≤50*afterCost base destination input physical := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 50 (after_positive base destination input physical)
  by_cases absent : WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store=true
  · simp only [WordHashCommonBackendOwnedInside.afterLoadCharge,absent,ite_true]
    unfold afterFactor
    rw [Nat.add_mul]
    omega
  · have child:=WordHashCommonBackendFoundPhysicalCharge.charge (WordHashPhysicalErase.isLast physical.core) base destination input
      (WordHashCommonBackendContextCounters.reference destination physical)
    rw [synced_profile] at child
    have included : (WordHashPhysicalEraseCallCost.foundProfile (WordHashPhysicalErase.isLast physical.core) base.val input.limit input.frame destination
        (WordHashInteriorStore.context physical.core.store).initialized (WordHashInteriorStore.context physical.core.store).live
        input.packet physical.core).2≤afterCost base destination input physical := by
      unfold afterCost
      rw [ite_eq_right absent]
      omega
    have scaled:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendFoundPhysicalCharge.factor included)
    simp only [WordHashCommonBackendOwnedInside.afterLoadCharge,absent,Bool.false_eq_true,ite_false]
    unfold afterFactor
    rw [Nat.add_mul]
    omega

theorem search_included {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    (WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2≤(profile base destination input physical).2 := by
  dsimp only [profile,WordHashPhysicalEraseCost.insideProfile]
  split
  · dsimp only;omega
  · split <;> (try dsimp only) <;> omega

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base destination input physical).2 :=
  Nat.le_trans (WordHashCommonBackendEraseSearchPhysicalCharge.profile_positive base physical)
    (search_included base destination input physical)

theorem after_included {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width)
    (present : ¬WordHashInteriorStore.test WordHashWordErase.missing (queried base physical).core.store=true) :
    afterCost base destination input (loaded base physical)≤(profile base destination input physical).2 := by
  change ¬WordHashInteriorStore.test WordHashWordErase.missing (WordHashPhysicalErase.searched base.val physical.core).store=true at present
  dsimp only [afterCost,loaded,queried,profile,WordHashPhysicalEraseCost.insideProfile]
  simp only [WordHashPhysicalEraseCost.searched_erasure,WordHashPhysicalEraseCost.loaded_erasure,present,Bool.false_eq_true,ite_false]
  try dsimp only
  split <;> (try dsimp only) <;> omega

theorem charge {width : Nat} (base : Word width) (destination : Bool) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedInside.charge base destination input physical≤factor*(profile base destination input physical).2 := by
  have search:=Nat.le_trans (WordHashCommonBackendEraseSearchPhysicalCharge.charge base physical)
    (Nat.mul_le_mul_left WordHashCommonBackendEraseSearchPhysicalCharge.factor (search_included base destination input physical))
  have fixedPart : 30+WordHashCommonROMNativeCall.allowance≤
      (30+WordHashCommonROMNativeCall.allowance)*(profile base destination input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (30+WordHashCommonROMNativeCall.allowance) (profile_positive base destination input physical)
  change (if WordHashInteriorStore.test WordHashWordErase.missing (queried base physical).core.store then
    WordHashCommonBackendOwnedEraseFront.searchCharge base physical+15+12+1 else
    WordHashCommonBackendOwnedEraseFront.searchCharge base physical+15+(14+WordHashCommonROMNativeCall.allowance)+
      WordHashCommonBackendOwnedInside.afterLoadCharge base destination input (loaded base physical)+1)≤_
  by_cases missing : WordHashInteriorStore.test WordHashWordErase.missing (queried base physical).core.store=true
  · simp only [missing,ite_true]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · have tailBound:=Nat.le_trans (after_charge base destination input (loaded base physical))
      (Nat.mul_le_mul_left afterFactor (after_included base destination input physical missing))
    simp only [missing,Bool.false_eq_true,ite_false]
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedInside.run width base destination state ready hword).2≤
      factor*(profile base destination input physical).2 := by
  have actual:=WordHashCommonBackendOwnedInside.run_correct_cost width base destination state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge base destination input physical)
end DynamicLexBFS.WordHashCommonBackendInsidePhysicalCharge
