module
public import WordHashCommonBackendOwnedInput
public import WordHashCommonBackendBankLiveFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRefresh
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendBankLiveFront.front WordHashCommonBackendOwnedInput.produce

def reference {dataWidth : Nat} (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalBank.refresh input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core
  {physical with core:=core}

theorem with_ingress_rep (dataWidth : Nat) (state : State dataWidth)
    (incoming : WordHashCommonBackendIngress.State dataWidth×Nat)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep state.current.control physical)
    (hc : WordHashCommonBackendCore.CoreRep dataWidth incoming.1.backend after) :
    Rep (WordHashCommonBackendOwnedCaller.withIngress dataWidth state incoming).1.current.control
      {physical with core:=after} := ⟨hc,h.2⟩

def finish (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank) : State dataWidth×Nat :=
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  let refreshed:=WordHashCommonBackendBankLiveFront.front dataWidth destination true live
  let result:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 (refreshed.1.val,refreshed.2)
  (result.1,prepared.2+result.2)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (WordHashCommonBackendOwnedInput.refreshInput destination input physical))
    (charge : Nat) (hc : prepared.2≤charge) :
    Rep (finish dataWidth destination prepared ready).1.current.control (reference destination input physical) ∧
    Cache dataWidth (finish dataWidth destination prepared ready).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth destination prepared ready).1 input ∧
    (finish dataWidth destination prepared ready).2≤charge+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance) := by
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  let refreshed:=WordHashCommonBackendBankLiveFront.front dataWidth destination true live
  have hp:=WordHashCommonBackendBankLiveFront.front_refines dataWidth destination true live
    (WordHashCommonBackendOwnedInput.refreshInput destination input physical) physical.core h.1 hi
  change WordHashCommonBackendCore.CoreRep dataWidth refreshed.1.val.backend
    (WordHashPhysicalBank.refresh input.frame destination (value physical (headCounter destination))
      (value physical (liveCounter destination)) input.packet physical.core) ∧ _ at hp
  refine ⟨with_ingress_rep dataWidth prepared.1 (refreshed.1.val,refreshed.2) physical _ h hp.1,
    refreshed.1.property.1,?_,Nat.add_le_add hc hp.2⟩
  intro source
  exact owned source

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) : State dataWidth×Nat :=
  finish dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination) state)
    (WordHashCommonBackendOwnedInput.refresh_bank_ready dataWidth destination state ready)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth destination state ready).1.current.control (reference destination input physical) ∧
    Cache dataWidth (run dataWidth destination state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination state ready).1 input ∧
    (run dataWidth destination state ready).2≤174+
      (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance) := by
  have hp:=WordHashCommonBackendOwnedInput.refresh_input_refines dataWidth destination state input physical h cache owned
  exact finish_correct_cost dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedInput.refreshPlan destination) state)
    (WordHashCommonBackendOwnedInput.refresh_bank_ready dataWidth destination state ready)
    input physical hp.1 hp.2.2.1 hp.2.2.2.1 174 hp.2.2.2.2

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth destination state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,input,reference destination input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedRefresh
