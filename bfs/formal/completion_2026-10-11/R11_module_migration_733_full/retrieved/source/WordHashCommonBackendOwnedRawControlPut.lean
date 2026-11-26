module
public import WordHashCommonBackendOwnedRawPut
public import WordHashCommonBackendOwnedControlPut
public import WordHashCommonBackendOwnedOtherCounters

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRawControlPut
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedRefresh.run WordHashCommonBackendOwnedRawPut.run
  WordHashPhysicalBank.put WordHashPhysicalControl.put

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedRawPut.reference base destination key payload input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (keyStable : Stable key) (valueStable : Stable payload) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base destination key payload input physical=
      let core:=WordHashPhysicalControl.put base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
        (WordHashCommonBackendOwnedInput.meaning key input physical)
        (WordHashCommonBackendOwnedInput.meaning payload input physical) physical.core
      {physical with core:=core} := by
  have core:=WordHashCommonBackendOwnedControlPut.reference_core dataWidth base destination key payload
    keyStable valueStable input physical
  change (WordHashCommonBackendCounterResult.reference destination
    (reference base destination key payload input physical)).core=_ at core
  rw [WordHashCommonBackendCounterResult.reference_core] at core
  exact WordHashCommonBackendOwnedOtherCounters.state_ext dataWidth _ _ core rfl rfl rfl rfl

def stageCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  181+WordHashCommonBackendOwnedPut.bodyCharge base destination key payload input physical

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedControlPut.refreshBound+
    stageCharge base destination key payload input (WordHashCommonBackendOwnedRefresh.reference destination input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (refreshed : State dataWidth×Nat) (ready : Ready dataWidth refreshed.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth refreshed.2
    (WordHashCommonBackendOwnedRawPut.run dataWidth base destination key payload refreshed.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (refreshed : State dataWidth×Nat) (ready : Ready dataWidth refreshed.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep refreshed.1.current.control physical) (cache : Cache dataWidth refreshed.1.current.control.bank.bank.backend)
    (owned : OwnedRep refreshed.1 input) (prior : Nat) (hc : refreshed.2≤prior) :
    Rep (finish dataWidth base destination key payload refreshed ready hword).1.current.control
      (WordHashCommonBackendOwnedRawPut.reference base destination key payload input physical) ∧
    Cache dataWidth (finish dataWidth base destination key payload refreshed ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base destination key payload refreshed ready hword).1 input ∧
    (finish dataWidth base destination key payload refreshed ready hword).2≤prior+stageCharge base destination key payload input physical := by
  have hp:=WordHashCommonBackendOwnedRawPut.run_correct_cost dataWidth base destination key payload refreshed.1 ready hword
    input physical h cache owned
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth refreshed.2 prior
    (WordHashCommonBackendOwnedRawPut.run dataWidth base destination key payload refreshed.1 ready hword) input
    (WordHashCommonBackendOwnedRawPut.reference base destination key payload input physical)
    (stageCharge base destination key payload input physical) hc hp

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth base destination key payload (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key payload state ready hword).1.current.control (reference base destination key payload input physical) ∧
    Cache dataWidth (run dataWidth base destination key payload state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key payload state ready hword).1 input ∧
    (run dataWidth base destination key payload state ready hword).2≤charge base destination key payload input physical := by
  have hr:=WordHashCommonBackendOwnedRefresh.run_correct_cost dataWidth destination state ready input physical h cache owned
  exact finish_correct_cost dataWidth base destination key payload
    (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical) hr.1 hr.2.1 hr.2.2.1
    WordHashCommonBackendOwnedControlPut.refreshBound hr.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key payload state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key payload state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,reference base destination key payload input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedRawControlPut
