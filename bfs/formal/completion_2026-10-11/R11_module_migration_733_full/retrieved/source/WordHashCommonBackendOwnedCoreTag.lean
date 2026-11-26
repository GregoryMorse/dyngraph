module
public import WordHashCommonBackendOwnedEraseGuards

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCoreTag
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def Current {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Prop :=
  WordHashCommonBackendControlInit.frame physical=input.frame

def reference {dataWidth : Nat} (input : Input dataWidth) : Bool := decide (input.frame.tag.val=1)

def run (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedEraseGuards.guard dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state

theorem reference_flag (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (current : Current input physical) (hword : 7<2^dataWidth) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.frame .current .tag)) physical)
      (WordHashCommonBackendPairGuard.meaning (.literal 1) physical)=reference input := by
  have tag : physical.store.registers (.frame .current .tag)=input.frame.tag :=
    congrArg (fun frame : WordHashFlatControl.Frame dataWidth=>frame.tag) current
  change decide ((physical.store.registers (.frame .current .tag)).val=(word dataWidth 1).val)=_
  rw [tag,WordHashLookupPacket.word_value dataWidth 1 (by omega)]
  rfl

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (current : Current input physical.core) (hword : 7<2^dataWidth) :
    Rep (run dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (run dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1.1 input ∧ (run dataWidth state).1.2=reference input ∧
    (run dataWidth state).2≤15 := by
  have hg:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost dataWidth
    (.register (.frame .current .tag)) (.literal 1) .equal state input physical h cache owned
  exact ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1.trans (reference_flag dataWidth input physical.core current hword),hg.2.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth state).1.1 :=
  WordHashCommonBackendOwnedEraseGuards.guard_ready dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state ready

end DynamicLexBFS.WordHashCommonBackendOwnedCoreTag
