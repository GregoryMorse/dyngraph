module
public import WordHashCommonBackendOwnedPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRawPut
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedPut.prepare WordHashCommonBackendBankPut.profile

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashCommonBackendOwnedPut.bodyCore base destination key payload input physical}

def finish (dataWidth : Nat) (prepared : State dataWidth×Nat)
    (changed : WordHashCommonBackendBankState.Live dataWidth×Nat) : State dataWidth×Nat :=
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 (changed.1.val,changed.2)
  (adapted.1,prepared.2+adapted.2)

theorem finish_correct_cost (dataWidth : Nat) (prepared : State dataWidth×Nat)
    (changed : WordHashCommonBackendBankState.Live dataWidth×Nat) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hc : WordHashCommonBackendCore.CoreRep dataWidth changed.1.val.backend after)
    (prior budget : Nat) (hp : prepared.2≤prior) (hn : changed.2≤budget) :
    Rep (finish dataWidth prepared changed).1.current.control {physical with core:=after} ∧
    Cache dataWidth (finish dataWidth prepared changed).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth prepared changed).1 input ∧ (finish dataWidth prepared changed).2≤prior+budget :=
  ⟨WordHashCommonBackendOwnedRefresh.with_ingress_rep dataWidth prepared.1 (changed.1.val,changed.2)
    physical after h hc,changed.1.property.1,owned,Nat.add_le_add hp hn⟩

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let prepared:=WordHashCommonBackendOwnedPut.prepare dataWidth destination key payload state
  let live : WordHashCommonBackendBankState.Live dataWidth:=
    ⟨prepared.1.current.control.bank.bank,WordHashCommonBackendOwnedPut.prepare_bank_ready dataWidth destination key payload state ready⟩
  finish dataWidth prepared (WordHashCommonBackendBankPut.profile dataWidth base destination live hword)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key payload state ready hword).1.current.control
      (reference base destination key payload input physical) ∧
    Cache dataWidth (run dataWidth base destination key payload state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key payload state ready hword).1 input ∧
    (run dataWidth base destination key payload state ready hword).2≤181+WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical := by
  let prepared:=WordHashCommonBackendOwnedPut.prepare dataWidth destination key payload state
  let live : WordHashCommonBackendBankState.Live dataWidth:=
    ⟨prepared.1.current.control.bank.bank,WordHashCommonBackendOwnedPut.prepare_bank_ready dataWidth destination key payload state ready⟩
  have hp:=WordHashCommonBackendOwnedPut.prepare_correct_cost dataWidth destination key payload state input physical h cache owned
  have hi:=hp.2.2.2.1
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at hi
  have hb:=WordHashCommonBackendBankPut.run_correct_cost dataWidth base input.limit (selectedFrame destination input physical)
    destination input.packet (meaning key input physical) (meaning payload input physical) live hword physical.core hp.1.1 hi hp.2.2.2.2.1
  rw [WordHashCommonBackendBankPut.run_erasure] at hb
  exact finish_correct_cost dataWidth prepared (WordHashCommonBackendBankPut.profile dataWidth base destination live hword)
    input physical (WordHashCommonBackendOwnedPut.bodyCore base destination key payload input physical) hp.1 hp.2.2.1 hb.1
    181 (WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical) hp.2.2.2.2.2 hb.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key payload state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key payload state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,reference base destination key payload input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedRawPut
