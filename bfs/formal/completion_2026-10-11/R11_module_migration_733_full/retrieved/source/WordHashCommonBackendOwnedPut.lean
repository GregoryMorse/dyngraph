module
public import WordHashCommonBackendOwnedPayload
public import WordHashCommonBackendOwnedFixed
public import WordHashCommonBackendBankPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPut
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendOwnedPayload.run WordHashCommonBackendBankPut.profile

def source (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedInput.produce dataWidth (WordHashCommonBackendOwnedMaterialized.unlinkPlan destination key) state

theorem source_ready (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (source dataWidth destination key state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination (.counter (liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state input physical h cache owned
  exact ⟨hp.2.1,input,physical,hp.1,hp.2.2.1⟩

def prepare (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  let sourced:=source dataWidth destination key state
  let loaded:=WordHashCommonBackendOwnedPayload.run dataWidth payload sourced.1
  (loaded.1,sourced.2+loaded.2)

theorem prepare_bank_ready (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) :
    WordHashCommonBackendBankState.Ready dataWidth (prepare dataWidth destination key payload state).1.current.control.bank.bank :=
  WordHashCommonBackendOwnedPayload.bank_ready dataWidth payload (source dataWidth destination key state).1
    (source_ready dataWidth destination key state ready)
    (WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination (.counter (liveCounter destination))
      key (.current (.literal 0)) (.stored (.argument .live)) state ready)

theorem prepare_correct_cost (dataWidth : Nat) (destination : Bool) (key payload : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (prepare dataWidth destination key payload state).1.current.control physical ∧
    Cache dataWidth (prepare dataWidth destination key payload state).1.current.control.bank.bank.backend ∧
    OwnedRep (prepare dataWidth destination key payload state).1 input ∧
    WordHashCommonBackendIngress.InputRep (prepare dataWidth destination key payload state).1.current.control.bank.bank
      (WordHashCommonBackendOwnedMaterialized.callInput destination (.counter (liveCounter destination)) key
        (.current (.literal 0)) (.stored (.argument .live)) input physical) ∧
    (prepare dataWidth destination key payload state).1.current.control.bank.bank.backend.extra .address=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (meaning payload input physical) ∧
    (prepare dataWidth destination key payload state).2≤181 := by
  have hs:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination (.counter (liveCounter destination))
    key (.current (.literal 0)) (.stored (.argument .live)) state input physical h cache owned
  have hp:=WordHashCommonBackendOwnedPayload.run_correct_cost dataWidth payload (source dataWidth destination key state).1
    input physical hs.1 hs.2.1 hs.2.2.1
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_,hp.2.2.2.2.1,Nat.add_le_add hs.2.2.2.2 hp.2.2.2.2.2⟩
  intro member
  exact (congrArg (fun incoming=>incoming member) hp.2.2.2.1).trans (hs.2.2.2.1 member)

def bodyCore {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalBank.put base.val input.limit (selectedFrame destination input physical) destination input.packet
    (meaning key input physical) (meaning payload input physical) physical.core

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendCounterResult.reference destination {physical with core:=bodyCore base destination key payload input physical}

def bodyCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+7)+
    WordHashCommonBackendBankPutCore.charge base (WordHashPhysicalCaller.write (.argument .live) (meaning payload input physical)
      (WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
        (WordHashControlFrames.live (selectedFrame destination input physical) destination) (meaning key input physical)
        (word dataWidth 0) .value physical.core))+WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let prepared:=prepare dataWidth destination key payload state
  let live : WordHashCommonBackendBankState.Live dataWidth:=
    ⟨prepared.1.current.control.bank.bank,prepare_bank_ready dataWidth destination key payload state ready⟩
  let changed:=WordHashCommonBackendBankPut.profile dataWidth base destination live hword
  WordHashCommonBackendOwnedFixed.finish dataWidth destination prepared changed

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key payload state ready hword).1.current.control
      (reference base destination key payload input physical) ∧
    Cache dataWidth (run dataWidth base destination key payload state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key payload state ready hword).1 input ∧
    (run dataWidth base destination key payload state ready hword).2≤181+bodyCharge base destination key payload input physical+12 := by
  let prepared:=prepare dataWidth destination key payload state
  let live : WordHashCommonBackendBankState.Live dataWidth:=
    ⟨prepared.1.current.control.bank.bank,prepare_bank_ready dataWidth destination key payload state ready⟩
  have hp:=prepare_correct_cost dataWidth destination key payload state input physical h cache owned
  have hi:=hp.2.2.2.1
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at hi
  have hb:=WordHashCommonBackendBankPut.run_correct_cost dataWidth base input.limit (selectedFrame destination input physical)
    destination input.packet (meaning key input physical) (meaning payload input physical) live hword physical.core
    hp.1.1 hi hp.2.2.2.2.1
  rw [WordHashCommonBackendBankPut.run_erasure] at hb
  exact WordHashCommonBackendOwnedFixed.finish_correct_cost dataWidth destination prepared
    (WordHashCommonBackendBankPut.profile dataWidth base destination live hword) input physical
    (bodyCore base destination key payload input physical) hp.1 hp.2.2.1 hb.1 181
    (bodyCharge base destination key payload input physical) hp.2.2.2.2.2 hb.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key payload state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key payload state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,reference base destination key payload input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPut
