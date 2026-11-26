module
public import WordHashCommonBackendOwnedHashed
public import WordHashCommonBackendOwnedMaterialized

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSelectedHash
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendBankLiveFront.hashed

def plan (destination : Bool) (key : Operand) : WordHashCallerIngress.Source→Operand :=
  WordHashCommonBackendOwnedMaterialized.unlinkPlan destination key

def reference {dataWidth : Nat} (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
    (WordHashControlFrames.live (selectedFrame destination input physical) destination)
    (meaning key input physical) (word dataWidth 0) .value physical.core
  {physical with core:=core}

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand)
    (prepared : State dataWidth×Nat)
    (ready : WordHashCommonBackendBankState.Ready dataWidth prepared.1.current.control.bank.bank)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hi : WordHashCommonBackendIngress.InputRep prepared.1.current.control.bank.bank
      (WordHashCommonBackendOwnedMaterialized.callInput destination (.counter (liveCounter destination))
        key (.current (.literal 0)) (.stored (.argument .live)) input physical))
    (prior : Nat) (hc : prepared.2≤prior) :
    Rep (WordHashCommonBackendOwnedHashed.finish dataWidth destination prepared ready).1.current.control
      (reference destination key input physical) ∧
    Cache dataWidth (WordHashCommonBackendOwnedHashed.finish dataWidth destination prepared ready).1.current.control.bank.bank.backend ∧
    OwnedRep (WordHashCommonBackendOwnedHashed.finish dataWidth destination prepared ready).1 input ∧
    (WordHashCommonBackendOwnedHashed.finish dataWidth destination prepared ready).2≤prior+WordHashCommonBackendOwnedHashed.bodyBound := by
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at hi
  let live : WordHashCommonBackendBankState.Live dataWidth:=⟨prepared.1.current.control.bank.bank,ready⟩
  let changed:=WordHashCommonBackendBankLiveFront.hashed dataWidth destination .value live
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth input.limit
    (selectedFrame destination input physical) destination input.packet
    (WordHashControlFrames.live (selectedFrame destination input physical) destination)
    (meaning key input physical) (word dataWidth 0) .value live physical.core h.1 hi
  refine ⟨WordHashCommonBackendOwnedRefresh.with_ingress_rep dataWidth prepared.1 (changed.1.val,changed.2)
    physical _ h hp.1,changed.1.property.1,?_,Nat.add_le_add hc hp.2⟩
  intro source
  exact owned source

def run (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedHashed.finish dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination key) state)
    (WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination (.counter (liveCounter destination))
      key (.current (.literal 0)) (.stored (.argument .live)) state ready)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth destination key state ready).1.current.control (reference destination key input physical) ∧
    Cache dataWidth (run dataWidth destination key state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination key state ready).1 input ∧
    (run dataWidth destination key state ready).2≤174+WordHashCommonBackendOwnedHashed.bodyBound := by
  have hp:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination (.counter (liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state input physical h cache owned
  exact finish_correct_cost dataWidth destination key
    (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination key) state)
    (WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination (.counter (liveCounter destination))
      key (.current (.literal 0)) (.stored (.argument .live)) state ready)
    input physical hp.1 hp.2.2.1 hp.2.2.2.1 174 hp.2.2.2.2

theorem run_ready (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (run dataWidth destination key state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination key state ⟨cache,input,physical,h,owned⟩ input physical h cache owned
  exact ⟨hp.2.1,input,reference destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedSelectedHash
