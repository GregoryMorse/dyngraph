module
public import WordHashCommonBackendUnlinkPhysicalCharge
public import WordHashCommonBackendOwnedUnlink
public import WordHashPhysicalBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedUnlinkPhysicalCharge
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor

def kernelInput {width : Nat} (destination : Bool) (key : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
    (WordHashControlFrames.live (selectedFrame destination input physical) destination)
    (meaning key input physical) (word width 0) .value physical.core

def profile {width : Nat} (base : Word width) (destination : Bool) (key : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalBankCost.unlinkProfile base.val input.limit (selectedFrame destination input physical) destination input.packet
    (meaning key input physical) physical.core

def fixed : Nat := 1353+5*WordHashCommonROMNativeCall.allowance

def factor : Nat := fixed+WordHashCommonBackendUnlink.factor

theorem profile_positive {width : Nat} (base : Word width) (destination : Bool) (key : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base destination key input physical).2 := by
  dsimp only [profile,WordHashPhysicalBankCost.unlinkProfile]
  omega

theorem charge {width : Nat} (base : Word width) (destination : Bool) (key : Operand) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedUnlink.charge base destination key input physical≤
      factor*(profile base destination key input physical).2 := by
  have child:=WordHashCommonBackendUnlinkPhysicalCharge.chain_visits base (kernelInput destination key input physical)
  have included : (WordHashPhysicalUnlinkCost.chainProfile base.val (kernelInput destination key input physical)).2≤
      (profile base destination key input physical).2 := by
    dsimp only [profile,WordHashPhysicalBankCost.unlinkProfile]
    simp only [WordHashPhysicalBankCost.hashed_erasure]
    change (WordHashPhysicalUnlinkCost.chainProfile base.val (kernelInput destination key input physical)).2≤_
    dsimp only [kernelInput]
    omega
  have scaled:=Nat.mul_le_mul_left WordHashCommonBackendUnlink.factor (Nat.le_trans child included)
  have fixedPart : fixed≤fixed*(profile base destination key input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left fixed (profile_positive base destination key input physical)
  calc
    WordHashCommonBackendOwnedUnlink.charge base destination key input physical=
        fixed+WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base (kernelInput destination key input physical)) := by
      dsimp only [WordHashCommonBackendOwnedUnlink.charge,WordHashCommonBackendUnlinkCall.bodyCharge,kernelInput,fixed]
      omega
    _≤fixed+WordHashCommonBackendUnlink.factor*(profile base destination key input physical).2 := Nat.add_le_add_left scaled _
    _≤fixed*(profile base destination key input physical).2+
        WordHashCommonBackendUnlink.factor*(profile base destination key input physical).2 := Nat.add_le_add_right fixedPart _
    _=factor*(profile base destination key input physical).2 := by rw [←Nat.add_mul];rfl

theorem native_run_charge (width : Nat) (base : Word width) (destination : Bool) (key : Operand)
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedUnlink.run width base destination key state ready hword).2≤
      factor*(profile base destination key input physical).2 := by
  have actual:=WordHashCommonBackendOwnedUnlink.run_correct_cost width base destination key state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2.2 (charge base destination key input physical)
end DynamicLexBFS.WordHashCommonBackendOwnedUnlinkPhysicalCharge
