module
public import WordHashCommonBackendOwnedMaterialized
public import WordHashCommonBackendRetainedUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedUnlink
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMaterialized (selectedFrame unlinkPlan)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendUnlink.factor

def prepare (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedInput.produce dataWidth (unlinkPlan destination key) state

def preparedLive (dataWidth : Nat) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) : WordHashCommonBackendBankDepth.Live dataWidth :=
  ⟨(prepare dataWidth destination key state).1.current.control.bank,
    WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination
      (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) key (.current (.literal 0))
      (.stored (.argument .live)) state ready⟩

def finish (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (removed : WordHashCommonBackendBankDepth.Live dataWidth×Nat) : State dataWidth×Nat :=
  let finished:=WordHashCommonBackendRetainedUnlink.finishCall dataWidth destination prepared.1.current removed
  ({prepared.1 with current:=finished.1},prepared.2+finished.2)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (removed : WordHashCommonBackendBankDepth.Live dataWidth×Nat) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hc : WordHashCommonBackendCore.CoreRep dataWidth removed.1.val.bank.backend after)
    (hz : removed.1.val.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0))
    (prior charge : Nat) (hp : prepared.2≤prior) (hn : removed.2≤charge) :
    Rep (finish dataWidth destination prepared removed).1.current.control
      (WordHashCommonBackendCounterResult.reference destination {physical with core:=after}) ∧
    Cache dataWidth (finish dataWidth destination prepared removed).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth destination prepared removed).1 input ∧
    (finish dataWidth destination prepared removed).1.current.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (finish dataWidth destination prepared removed).2≤prior+(charge+12) := by
  have hf:=WordHashCommonBackendRetainedUnlink.finish_correct_cost dataWidth destination prepared.1.current
    removed physical after h hc hz charge hn
  exact ⟨hf.1,hf.2.1,owned,hf.2.2.1,Nat.add_le_add hp hf.2.2.2⟩

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let core:=WordHashPhysicalBank.unlink base.val input.limit (selectedFrame destination input physical)
    destination input.packet (meaning key input physical) physical.core
  WordHashCommonBackendCounterResult.reference destination {physical with core:=core}

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  174+(WordHashCommonBackendUnlinkCall.bodyCharge base input.limit (selectedFrame destination input physical)
    destination input.packet (meaning key input physical) physical.core+12)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth destination (prepare dataWidth destination key state)
    (WordHashCommonBackendBankUnlink.profile dataWidth base destination (preparedLive dataWidth destination key state ready) hword)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key state ready hword).1.current.control (reference base destination key input physical) ∧
    Cache dataWidth (run dataWidth base destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key state ready hword).1 input ∧
    (run dataWidth base destination key state ready hword).1.current.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (run dataWidth base destination key state ready hword).2≤charge base destination key input physical := by
  have hp:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination
    (.counter (WordHashCommonBackendCounterResult.liveCounter destination)) key (.current (.literal 0))
    (.stored (.argument .live)) state input physical h cache owned
  have hi:=hp.2.2.2.1
  rw [WordHashCommonBackendOwnedMaterialized.unlink_input] at hi
  have hu:=WordHashCommonBackendBankUnlink.run_correct_cost dataWidth base input.limit
    (selectedFrame destination input physical) destination input.packet (meaning key input physical)
    (preparedLive dataWidth destination key state ready) hword physical.core hp.1.1 hi
  rw [WordHashCommonBackendBankUnlink.run_erasure] at hu
  exact finish_correct_cost dataWidth destination (prepare dataWidth destination key state)
    (WordHashCommonBackendBankUnlink.profile dataWidth base destination (preparedLive dataWidth destination key state ready) hword)
    input physical _ hp.1 hp.2.2.1 hu.1 hu.2.1 174 _ hp.2.2.2.2 hu.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key state ⟨cache,input,physical,h,owned⟩ hword
    input physical h cache owned
  exact ⟨hp.2.1,input,reference base destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedUnlink
