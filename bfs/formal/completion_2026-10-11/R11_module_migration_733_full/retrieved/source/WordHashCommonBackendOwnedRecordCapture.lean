module
public import WordHashCommonBackendOwnedArgumentCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRecordCapture
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def keySource : Operand := .current (.register (.packet false .key))
def valueSource : Operand := .current (.register (.packet false .value))
def retainedKey : Operand := .stored (.argument .capacity)
def retainedValue : Operand := .stored (.argument .initialized)

def outputInput {dataWidth : Nat} (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  {input with value:=physical.core.store.registers (.packet false .key),next:=physical.core.store.registers (.packet false .value)}

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let key:=WordHashCommonBackendOwnedArgumentCapture.run dataWidth .capacity keySource state
  let value:=WordHashCommonBackendOwnedArgumentCapture.run dataWidth .initialized valueSource key.1
  (value.1,key.2+value.2)

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth state).1.current.control physical ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput input physical) ∧ (run dataWidth state).2≤12 := by
  let key:=WordHashCommonBackendOwnedArgumentCapture.run dataWidth .capacity keySource state
  have hk:=WordHashCommonBackendOwnedArgumentCapture.run_correct_cost dataWidth .capacity keySource state input physical h cache owned
  have hv:=WordHashCommonBackendOwnedArgumentCapture.run_correct_cost dataWidth .initialized valueSource key.1
    (WordHashCommonBackendOwnedArgumentCapture.updated .capacity input
      (WordHashCommonBackendOwnedInput.meaning keySource input physical)) physical hk.1 hk.2.1 hk.2.2.1
  exact ⟨hv.1,hv.2.1,hv.2.2.1,Nat.add_le_add hk.2.2.2 hv.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth state input physical h cache owned
  exact ⟨hp.2.1,outputInput input physical,physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedRecordCapture
