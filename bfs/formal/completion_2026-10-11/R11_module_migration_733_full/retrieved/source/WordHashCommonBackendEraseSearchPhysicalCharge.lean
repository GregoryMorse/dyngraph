module
public import WordHashCommonBackendLookupPhysicalCharge
public import WordHashCommonBackendOwnedEraseFront
public import WordHashPhysicalEraseCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendEraseSearchPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def factor : Nat := 86+WordHashCommonROMNativeCall.allowance+
  WordHashCommonBackendLookup.factor*WordHashCommonBackendLookupPhysicalCharge.factor

theorem profile_positive {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :
    1≤(WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2 := by
  dsimp only [WordHashPhysicalEraseCost.searchedProfile]
  omega

theorem charge {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedEraseFront.searchCharge base physical≤
      factor*(WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2 := by
  have child:=WordHashCommonBackendLookupPhysicalCharge.query_charge base.val
    (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)
  have included : (WordHashPhysicalLoopCost.queryProfile base.val
      (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).2≤
      (WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2 := by
    dsimp only [WordHashPhysicalEraseCost.searchedProfile]
    simp only [WordHashPhysicalStack.run_phase_erasure]
    omega
  have scaled:=Nat.mul_le_mul_left WordHashCommonBackendLookup.factor
    (Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendLookupPhysicalCharge.factor included))
  have fixedPart : 86+WordHashCommonROMNativeCall.allowance≤
      (86+WordHashCommonROMNativeCall.allowance)*(WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (86+WordHashCommonROMNativeCall.allowance) (profile_positive base physical)
  unfold WordHashCommonBackendOwnedEraseFront.searchCharge factor
  rw [Nat.add_mul]
  rw [←Nat.mul_assoc] at scaled
  omega

theorem native_searched_charge (width : Nat) (base : Word width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedEraseFront.searched width base state ready hword).2≤
      factor*(WordHashPhysicalEraseCost.searchedProfile base.val physical.core).2 := by
  have actual:=WordHashCommonBackendOwnedEraseFront.searched_correct_cost width base state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge base physical)
end DynamicLexBFS.WordHashCommonBackendEraseSearchPhysicalCharge
