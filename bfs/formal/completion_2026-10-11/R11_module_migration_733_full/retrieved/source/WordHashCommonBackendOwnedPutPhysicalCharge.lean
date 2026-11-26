module
public import WordHashCommonBackendPutPhysicalCharge
public import WordHashCommonBackendOwnedPut
public import WordHashPhysicalBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPutPhysicalCharge
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def kernelInput {width : Nat} (destination : Bool) (key payload : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalCaller.write (.argument .live) (meaning payload input physical)
    (WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
      (WordHashControlFrames.live (selectedFrame destination input physical) destination)
      (meaning key input physical) (word width 0) .value physical.core)

def profile {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalBankCost.putProfile base.val input.limit (selectedFrame destination input physical) destination input.packet
    (meaning key input physical) (meaning payload input physical) physical.core

def factor : Nat := 731+3*WordHashCommonROMNativeCall.allowance+WordHashCommonBackendPutPhysicalCharge.factor

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base destination key payload input physical).2 := by
  dsimp only [profile,WordHashPhysicalBankCost.putProfile]
  omega

theorem prepared_charge {width : Nat} (base : Word width) (destination : Bool) (key payload : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    181+WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical+12≤
      factor*(profile base destination key payload input physical).2 := by
  have child:=WordHashCommonBackendPutPhysicalCharge.put_charge base (kernelInput destination key payload input physical)
  have included : (WordHashPhysicalMutationCost.putProfile base.val (kernelInput destination key payload input physical)).2≤
      (profile base destination key payload input physical).2 := by
    dsimp only [kernelInput,profile,WordHashPhysicalBankCost.putProfile]
    simp only [WordHashPhysicalBankCost.hashed_erasure]
    omega
  have cost:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendPutPhysicalCharge.factor included)
  have positive:=profile_positive base destination key payload input physical
  have fixedPart : 731+3*WordHashCommonROMNativeCall.allowance≤
      (731+3*WordHashCommonROMNativeCall.allowance)*(profile base destination key payload input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (731+3*WordHashCommonROMNativeCall.allowance) positive
  calc
    181+WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical+12=
        (731+3*WordHashCommonROMNativeCall.allowance)+
          WordHashCommonBackendBankPutCore.charge base (kernelInput destination key payload input physical) := by
      dsimp only [WordHashCommonBackendOwnedPut.bodyCharge,kernelInput]
      omega
    _≤(731+3*WordHashCommonROMNativeCall.allowance)+
        WordHashCommonBackendPutPhysicalCharge.factor*(profile base destination key payload input physical).2 := Nat.add_le_add_left cost _
    _≤(731+3*WordHashCommonROMNativeCall.allowance)*(profile base destination key payload input physical).2+
        WordHashCommonBackendPutPhysicalCharge.factor*(profile base destination key payload input physical).2 := Nat.add_le_add_right fixedPart _
    _=factor*(profile base destination key payload input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (key payload : Operand)
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedPut.run width base destination key payload state ready hword).2≤
      factor*(profile base destination key payload input physical).2 := by
  have actual:=WordHashCommonBackendOwnedPut.run_correct_cost width base destination key payload state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (prepared_charge base destination key payload input physical)
end DynamicLexBFS.WordHashCommonBackendOwnedPutPhysicalCharge
