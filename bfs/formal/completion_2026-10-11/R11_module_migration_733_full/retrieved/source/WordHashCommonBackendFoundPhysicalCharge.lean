module
public import WordHashCommonBackendProtectedUnlinkPhysicalCharge
public import WordHashCommonBackendOwnedFound

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFoundPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedFound (capturedInput firstReference firstKey secondKey plantOperation)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedProtectedUnlink.reference

def profile {width : Nat} (last : Bool) (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashPhysicalEraseCallCost.foundProfile last base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core

def fixed : Nat := 1365+6*WordHashCommonROMNativeCall.allowance

def factor : Nat := WordHashCommonBackendProtectedUnlinkPhysicalCharge.factor+
  WordHashCommonBackendProtectedUnlinkPhysicalCharge.factor+(2*fixed+7)

theorem fixed_bound (operation : WordHashCommonBackendOwnedFixed.Operation) :
    WordHashCommonBackendOwnedFound.fixedBound operation≤fixed := by
  cases operation <;> dsimp only [WordHashCommonBackendOwnedFound.fixedBound,
    WordHashCommonBackendOwnedFixed.bodyBound,fixed] <;> omega

theorem first_profile {width : Nat} (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendProtectedUnlinkPhysicalCharge.profile base false destination firstKey
        (capturedInput input physical) physical=
      WordHashPhysicalEraseCallCost.protectedProfile false base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (physical.core.store.registers (.argument .live)) physical.core := rfl

theorem second_profile {width : Nat} (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendProtectedUnlinkPhysicalCharge.profile base true destination secondKey
        (capturedInput input physical) (firstReference base destination (capturedInput input physical) physical)=
      let first:=WordHashPhysicalEraseCallCost.protectedProfile false base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (physical.core.store.registers (.argument .live)) physical.core
      WordHashPhysicalEraseCallCost.protectedProfile true base.val input.limit input.frame destination
        (WordHashPhysicalErase.headCount first.1) (WordHashPhysicalErase.liveCount first.1) input.packet first.1.saved.key first.1 := by
  let saved:=capturedInput input physical
  let first:=firstReference base destination saved physical
  have h1:=WordHashCommonBackendOwnedProtectedUnlink.reference_core width base false destination firstKey
    (by trivial) saved physical
  have hc1:=WordHashCommonBackendFoundCounters.protected_counters width base false destination firstKey saved physical
  change first.core=WordHashPhysicalErase.protectedCall false base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (physical.core.store.registers (.argument .live)) physical.core at h1
  change value first (headCounter destination)=WordHashPhysicalErase.headCount first.core ∧
    value first (liveCounter destination)=WordHashPhysicalErase.liveCount first.core at hc1
  change WordHashPhysicalEraseCallCost.protectedProfile true base.val input.limit input.frame destination
    (value first (headCounter destination)) (value first (liveCounter destination)) input.packet first.core.saved.key first.core=_
  rw [hc1.1,hc1.2,h1]
  simp only [WordHashPhysicalEraseCallCost.protected_erasure]

theorem profile_positive {width : Nat} (last : Bool) (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    1≤(profile last base destination input physical).2 := by
  dsimp only [profile,WordHashPhysicalEraseCallCost.foundProfile]
  split <;> dsimp only <;> omega

theorem first_included {width : Nat} (last : Bool) (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    (WordHashCommonBackendProtectedUnlinkPhysicalCharge.profile base false destination firstKey
      (capturedInput input physical) physical).2≤(profile last base destination input physical).2 := by
  rw [first_profile]
  dsimp only [profile,WordHashPhysicalEraseCallCost.foundProfile]
  split <;> dsimp only <;> omega

theorem second_included {width : Nat} (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    (WordHashCommonBackendProtectedUnlinkPhysicalCharge.profile base true destination secondKey
      (capturedInput input physical) (firstReference base destination (capturedInput input physical) physical)).2≤
      (profile false base destination input physical).2 := by
  rw [second_profile]
  dsimp only [profile,WordHashPhysicalEraseCallCost.foundProfile]
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem charge {width : Nat} (last : Bool) (base : Word width) (destination : Bool)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedFound.charge last base destination input physical≤
      factor*(profile last base destination input physical).2 := by
  let saved:=capturedInput input physical
  let first:=firstReference base destination saved physical
  have child:=WordHashCommonBackendProtectedUnlinkPhysicalCharge.charge base false destination firstKey (by trivial) saved physical
  have hfirst:=Nat.le_trans child (Nat.mul_le_mul_left WordHashCommonBackendProtectedUnlinkPhysicalCharge.factor
    (first_included last base destination input physical))
  have hc:=fixed_bound .close
  have hp:=fixed_bound plantOperation
  have budget : 2*fixed+7≤(2*fixed+7)*(profile last base destination input physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*fixed+7) (profile_positive last base destination input physical)
  cases last with
  | true =>
    change 6+WordHashCommonBackendOwnedProtectedUnlink.charge base false destination firstKey saved physical+
      WordHashCommonBackendOwnedFound.fixedBound .close+1≤_
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega
  | false =>
    have second:=WordHashCommonBackendProtectedUnlinkPhysicalCharge.charge base true destination secondKey (by trivial) saved first
    have hsecond:=Nat.le_trans second (Nat.mul_le_mul_left WordHashCommonBackendProtectedUnlinkPhysicalCharge.factor
      (second_included base destination input physical))
    change 6+WordHashCommonBackendOwnedProtectedUnlink.charge base false destination firstKey saved physical+
      (WordHashCommonBackendOwnedProtectedUnlink.charge base true destination secondKey saved first+
        WordHashCommonBackendOwnedFound.fixedBound plantOperation+WordHashCommonBackendOwnedFound.fixedBound .close)+1≤_
    unfold factor
    rw [Nat.add_mul,Nat.add_mul]
    omega

theorem native_run_charge (width : Nat) (last : Bool) (base : Word width) (destination : Bool)
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    (WordHashCommonBackendOwnedFound.run width last base destination state ready hword).2≤
      factor*(profile last base destination input physical).2 := by
  have actual:=WordHashCommonBackendOwnedFound.run_correct_cost width last base destination state ready hword input physical h cache owned
  exact Nat.le_trans actual.2.2.2 (charge last base destination input physical)
end DynamicLexBFS.WordHashCommonBackendFoundPhysicalCharge
