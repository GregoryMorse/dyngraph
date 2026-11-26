module
public import WordHashCommonBackendOwnedDual
public import WordHashCommonBackendOwnedRecordCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCapturedDual
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedDual.run

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedDual.outputInput base
    (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  12+WordHashCommonBackendOwnedDual.charge base
    (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical

def finish (dataWidth : Nat) (base : Word dataWidth) (captured : State dataWidth×Nat)
    (ready : Ready dataWidth captured.1) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.addResult dataWidth captured.2
    (WordHashCommonBackendOwnedDual.run dataWidth base captured.1 ready hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (captured : State dataWidth×Nat)
    (ready : Ready dataWidth captured.1) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep captured.1.current.control physical)
    (cache : Cache dataWidth captured.1.current.control.bank.bank.backend) (owned : OwnedRep captured.1 input)
    (prior : Nat) (bounded : captured.2≤prior) :
    let expected:=WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical
    Rep (finish dataWidth base captured ready hword).1.1.current.control expected.state ∧
    Cache dataWidth (finish dataWidth base captured ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base captured ready hword).1.1 (WordHashCommonBackendOwnedDual.outputInput base input physical) ∧
    (finish dataWidth base captured ready hword).1.2=expected.accepted ∧
    (finish dataWidth base captured ready hword).2≤prior+WordHashCommonBackendOwnedDual.charge base input physical := by
  have hd:=WordHashCommonBackendOwnedDual.run_correct_cost dataWidth base captured.1 ready hword input physical h cache owned
  exact WordHashCommonBackendOwnedDualResult.add_result_correct dataWidth captured.2 prior
    (WordHashCommonBackendOwnedDual.run dataWidth base captured.1 ready hword)
    (WordHashCommonBackendOwnedDual.outputInput base input physical)
    (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).state
    (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).accepted
    (WordHashCommonBackendOwnedDual.charge base input physical) bounded hd

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth base (WordHashCommonBackendOwnedRecordCapture.run dataWidth state)
    (WordHashCommonBackendOwnedRecordCapture.run_ready dataWidth state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    let expected:=WordHashPhysicalControl.dual base.val input.limit input.frame input.packet
      (physical.core.store.registers (.packet false .key)) (physical.core.store.registers (.packet false .value)) physical
    Rep (run dataWidth base state ready hword).1.1.current.control expected.state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=expected.accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have hc:=WordHashCommonBackendOwnedRecordCapture.run_correct_cost dataWidth state input physical h cache owned
  exact finish_correct_cost dataWidth base
    (WordHashCommonBackendOwnedRecordCapture.run dataWidth state)
    (WordHashCommonBackendOwnedRecordCapture.run_ready dataWidth state ready) hword
    (WordHashCommonBackendOwnedRecordCapture.outputInput input physical) physical hc.1 hc.2.1 hc.2.2.1
    12 hc.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet
      (physical.core.store.registers (.packet false .key)) (physical.core.store.registers (.packet false .value)) physical).state,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCapturedDual
