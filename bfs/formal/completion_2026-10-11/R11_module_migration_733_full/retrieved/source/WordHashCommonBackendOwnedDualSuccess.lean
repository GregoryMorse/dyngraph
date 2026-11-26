module
public import WordHashCommonBackendOwnedCounterRecord

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDualSuccess
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedCounterRecord.run WordHashCommonBackendOwnedControlErase.run

def retainedKey : Operand := .stored (.argument .capacity)
def retainedValue : Operand := .stored (.argument .initialized)

def recorded {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendCounterResult.reference true physical

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedControlErase.reference base false retainedKey input (recorded physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedControlErase.outputInput base false retainedKey input (recorded physical)

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    reference base input physical=
      let removed:=WordHashPhysicalControl.erase base.val input.limit input.frame false
        physical.oldHead physical.oldCount input.packet input.value physical.core
      ⟨removed.state,removed.heads,removed.lives,
        WordHashPhysicalErase.headCount physical.core,WordHashPhysicalErase.liveCount physical.core⟩ := by
  exact WordHashCommonBackendOwnedOtherCounters.packed_reference dataWidth base false retainedKey
    True.intro input (recorded physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  12+WordHashCommonBackendOwnedControlErase.charge base false retainedKey input (recorded physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (captured : State dataWidth×Nat)
    (ready : Ready dataWidth captured.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedErase.addResult dataWidth captured.2
    (WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey captured.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (captured : State dataWidth×Nat)
    (ready : Ready dataWidth captured.1) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep captured.1.current.control physical)
    (cache : Cache dataWidth captured.1.current.control.bank.bank.backend) (owned : OwnedRep captured.1 input)
    (prior : Nat) (bounded : captured.2≤prior) :
    Rep (finish dataWidth base captured ready hword).1.current.control
      (WordHashCommonBackendOwnedControlErase.reference base false retainedKey input physical) ∧
    Cache dataWidth (finish dataWidth base captured ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base captured ready hword).1
      (WordHashCommonBackendOwnedControlErase.outputInput base false retainedKey input physical) ∧
    (finish dataWidth base captured ready hword).2≤prior+
      WordHashCommonBackendOwnedControlErase.charge base false retainedKey input physical := by
  have he:=WordHashCommonBackendOwnedControlErase.run_correct_cost dataWidth base false retainedKey
    captured.1 ready hword input physical h cache owned
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth captured.2 prior
    (WordHashCommonBackendOwnedControlErase.run dataWidth base false retainedKey captured.1 ready hword)
    (WordHashCommonBackendOwnedControlErase.outputInput base false retainedKey input physical)
    (WordHashCommonBackendOwnedControlErase.reference base false retainedKey input physical)
    (WordHashCommonBackendOwnedControlErase.charge base false retainedKey input physical) bounded he

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth base (WordHashCommonBackendOwnedCounterRecord.run dataWidth true state)
    (WordHashCommonBackendOwnedCounterRecord.run_ready dataWidth true state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.current.control (reference base input physical) ∧
    Cache dataWidth (run dataWidth base state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hc:=WordHashCommonBackendOwnedCounterRecord.run_correct_cost dataWidth true state input physical h cache owned
  exact finish_correct_cost dataWidth base (WordHashCommonBackendOwnedCounterRecord.run dataWidth true state)
    (WordHashCommonBackendOwnedCounterRecord.run_ready dataWidth true state ready) hword input
    (recorded physical) hc.1 hc.2.1 hc.2.2.1 12 hc.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,reference base input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDualSuccess
