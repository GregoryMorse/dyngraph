module
public import WordHashCommonBackendOwnedHashInput
public import WordHashCommonBackendOwnedRefresh

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedHashed
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendBankLiveFront.hashed

def reference {dataWidth : Nat} (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalBank.hashed input.limit input.frame destination input.packet
    (WordHashControlFrames.live input.frame destination) (meaning key input physical) (word dataWidth 0) .value physical.core
  {physical with core:=core}

def bodyBound : Nat := (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57

def finish (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank) : State dataWidth×Nat :=
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  let changed:=WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value live
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 (changed.1.val,changed.2)
  (adapted.1,prepared.2+adapted.2)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand)
    (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (WordHashCommonBackendOwnedHashInput.callInput destination key input physical))
    (prior : Nat) (hc : prepared.2≤prior) :
    Rep (finish dataWidth destination prepared ready).1.current.control (reference destination key input physical) ∧
    Cache dataWidth (finish dataWidth destination prepared ready).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth destination prepared ready).1 input ∧
    (finish dataWidth destination prepared ready).2≤prior+bodyBound := by
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  let changed:=WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value live
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth input.limit input.frame destination input.packet
    (WordHashControlFrames.live input.frame destination) (meaning key input physical) (word dataWidth 0) .value
    live physical.core h.1 hi
  refine ⟨WordHashCommonBackendOwnedRefresh.with_ingress_rep dataWidth prepared.1 (changed.1.val,changed.2)
    physical _ h hp.1,changed.1.property.1,?_,Nat.add_le_add hc hp.2⟩
  intro source
  exact owned source

def run (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : State dataWidth×Nat :=
  finish dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedHashInput.plan destination key) state)
    (WordHashCommonBackendOwnedHashInput.prepare_ready dataWidth destination key state ready)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth destination key state ready).1.current.control (reference destination key input physical) ∧
    Cache dataWidth (run dataWidth destination key state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination key state ready).1 input ∧
    (run dataWidth destination key state ready).2≤174+bodyBound := by
  have hp:=WordHashCommonBackendOwnedHashInput.prepare_refines dataWidth destination key state input physical h cache owned
  exact finish_correct_cost dataWidth destination key
    (WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedHashInput.plan destination key) state)
    (WordHashCommonBackendOwnedHashInput.prepare_ready dataWidth destination key state ready)
    input physical hp.1 hp.2.2.1 hp.2.2.2.1 174 hp.2.2.2.2

theorem run_ready (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (run dataWidth destination key state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination key state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,input,reference destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedHashed
