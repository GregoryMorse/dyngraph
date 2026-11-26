module
public import WordHashCommonBackendOwnedHashed
public import WordHashCommonBackendOwnedInside

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedErase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

attribute [local irreducible] WordHashCommonBackendOwnedHashed.run WordHashCommonBackendOwnedInside.run

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedInside.reference base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedInside.outputInput base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (174+WordHashCommonBackendOwnedHashed.bodyBound)+WordHashCommonBackendOwnedInside.charge base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base destination key input physical).core=
      WordHashPhysicalErase.erase base.val input.limit input.frame destination input.packet (meaning key input physical) physical.core :=
  WordHashCommonBackendOwnedInside.reference_core dataWidth base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

theorem reference_counters (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    let outcome:=WordHashPhysicalErase.eraseOutcome base.val input.limit input.frame destination input.packet
      (meaning key input physical) physical.core
    value (reference base destination key input physical) (headCounter destination)=outcome.heads ∧
    value (reference base destination key input physical) (liveCounter destination)=outcome.lives :=
  WordHashCommonBackendOwnedInside.reference_counters dataWidth base destination input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical)

def addResult (dataWidth : Nat) (beforeCost : Nat) (result : State dataWidth×Nat) : State dataWidth×Nat :=
  (result.1,beforeCost+result.2)

theorem add_result_correct (dataWidth : Nat) (beforeCost prior : Nat) (result : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (budget : Nat)
    (hc : beforeCost≤prior)
    (correct : Rep result.1.current.control physical ∧ Cache dataWidth result.1.current.control.bank.bank.backend ∧
      OwnedRep result.1 input ∧ result.2≤budget) :
    Rep (addResult dataWidth beforeCost result).1.current.control physical ∧
    Cache dataWidth (addResult dataWidth beforeCost result).1.current.control.bank.bank.backend ∧
    OwnedRep (addResult dataWidth beforeCost result).1 input ∧
    (addResult dataWidth beforeCost result).2≤prior+budget :=
  ⟨correct.1,correct.2.1,correct.2.2.1,Nat.add_le_add hc correct.2.2.2⟩

def finish (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (hashed : State dataWidth×Nat)
    (ready : Ready dataWidth hashed.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  addResult dataWidth hashed.2 (WordHashCommonBackendOwnedInside.run dataWidth base destination hashed.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (hashed : State dataWidth×Nat) (ready : Ready dataWidth hashed.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep hashed.1.current.control physical) (cache : Cache dataWidth hashed.1.current.control.bank.bank.backend)
    (owned : OwnedRep hashed.1 input) (prior : Nat) (hc : hashed.2≤prior) :
    Rep (finish dataWidth base destination hashed ready hword).1.current.control
      (WordHashCommonBackendOwnedInside.reference base destination input physical) ∧
    Cache dataWidth (finish dataWidth base destination hashed ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base destination hashed ready hword).1
      (WordHashCommonBackendOwnedInside.outputInput base destination input physical) ∧
    (finish dataWidth base destination hashed ready hword).2≤prior+WordHashCommonBackendOwnedInside.charge base destination input physical := by
  have hp:=WordHashCommonBackendOwnedInside.run_correct_cost dataWidth base destination hashed.1 ready hword input physical h cache owned
  exact add_result_correct dataWidth hashed.2 prior
    (WordHashCommonBackendOwnedInside.run dataWidth base destination hashed.1 ready hword)
    (WordHashCommonBackendOwnedInside.outputInput base destination input physical)
    (WordHashCommonBackendOwnedInside.reference base destination input physical)
    (WordHashCommonBackendOwnedInside.charge base destination input physical) hc hp

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth base destination (WordHashCommonBackendOwnedHashed.run dataWidth destination key state ready)
    (WordHashCommonBackendOwnedHashed.run_ready dataWidth destination key state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key state ready hword).1.current.control (reference base destination key input physical) ∧
    Cache dataWidth (run dataWidth base destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key state ready hword).1 (outputInput base destination key input physical) ∧
    (run dataWidth base destination key state ready hword).2≤charge base destination key input physical := by
  have hp:=WordHashCommonBackendOwnedHashed.run_correct_cost dataWidth destination key state ready input physical h cache owned
  exact finish_correct_cost dataWidth base destination (WordHashCommonBackendOwnedHashed.run dataWidth destination key state ready)
    (WordHashCommonBackendOwnedHashed.run_ready dataWidth destination key state ready) hword input
    (WordHashCommonBackendOwnedHashed.reference destination key input physical) hp.1 hp.2.1 hp.2.2.1 _ hp.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base destination key input physical,reference base destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedErase
