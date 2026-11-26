module
public import WordHashCommonBackendCPUCandidateCompute
public import WordHashCommonBackendOwnedCandidateView

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidateView
open WordHashResidentProducer (Made)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUWordRead.run

def tested (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPUOwnedGuard.run dataWidth (.register (.argument .live)) (.literal 1) .equal state

def bits (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUWordRead.run dataWidth (.register (.parameter .bits)) (tested dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal state valid)

theorem bits_valid (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (bits dataWidth state valid).1 :=
  WordHashCommonBackendCPUWordRead.valid_after dataWidth (.register (.parameter .bits)) (tested dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal state valid)

def salt (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUWordRead.run dataWidth (.register (.parameter .salt)) (bits dataWidth state valid).1
    (bits_valid dataWidth state valid)

theorem salt_valid (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (salt dataWidth state valid).1 :=
  WordHashCommonBackendCPUWordRead.valid_after dataWidth (.register (.parameter .salt)) (bits dataWidth state valid).1 (bits_valid dataWidth state valid)

def capacity (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUWordRead.run dataWidth (.register (.argument .initialized)) (salt dataWidth state valid).1
    (salt_valid dataWidth state valid)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Option (Made dataWidth) :=
  ((capacity dataWidth state valid).1,if (tested dataWidth state).2 then
    some (⟨(bits dataWidth state valid).2,(salt dataWidth state valid).2⟩,(capacity dataWidth state valid).2) else none)

def charge (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUOwnedGuard.charge dataWidth (.register (.argument .live)) (.literal 1) .equal state+
    WordHashCommonBackendCPUWordRead.charge dataWidth (.register (.parameter .bits)) (tested dataWidth state).1+
    WordHashCommonBackendCPUWordRead.charge dataWidth (.register (.parameter .salt)) (bits dataWidth state valid).1+
    WordHashCommonBackendCPUWordRead.charge dataWidth (.register (.argument .initialized)) (salt dataWidth state valid).1

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth state valid).1 input physical ∧ (run dataWidth state valid).2=WordHashInteriorCandidate.view physical.core.store ∧ charge dataWidth state valid≤237 := by
  have test:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth (.register (.argument .live)) (.literal 1) .equal state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=test.1
  have rb:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth (.register (.parameter .bits)) (tested dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .live)) (.literal 1) .equal state valid) first input physical b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=rb.1
  have rs:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth (.register (.parameter .salt)) (bits dataWidth state valid).1
    (bits_valid dataWidth state valid) second input physical sb sc sk so
  obtain ⟨third,tb,tc,tk,to⟩:=rs.1
  have rc:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth (.register (.argument .initialized)) (salt dataWidth state valid).1
    (salt_valid dataWidth state valid) third input physical tb tc tk to
  have flag : (tested dataWidth state).2=decide ((physical.core.store.registers (.argument .live)).val=1) :=
    test.2.1.trans (WordHashCommonBackendOwnedCandidateView.flag_reference dataWidth physical hword)
  refine ⟨rc.1,?_,?_⟩
  · change (if (tested dataWidth state).2 then some ((⟨(bits dataWidth state valid).2,(salt dataWidth state valid).2⟩,(capacity dataWidth state valid).2) : Made dataWidth) else none)=_
    have bitsValue : (bits dataWidth state valid).2=WordHashCommonBackendPairGuard.meaning (.register (.parameter .bits)) physical.core := rb.2.1
    have saltValue : (salt dataWidth state valid).2=WordHashCommonBackendPairGuard.meaning (.register (.parameter .salt)) physical.core := rs.2.1
    have capacityValue : (capacity dataWidth state valid).2=WordHashCommonBackendPairGuard.meaning (.register (.argument .initialized)) physical.core := rc.2.1
    rw [flag,bitsValue,saltValue,capacityValue]
    simp only [WordHashInteriorCandidate.view,decide_eq_true_eq,WordHashCommonBackendPairGuard.meaning,WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot]
  · have scalar (a b c d : Nat) (ha : a≤117) (hb : b≤40) (hc : c≤40) (hd : d≤40) : a+b+c+d≤237 := by as_aux_lemma => omega
    exact scalar _ _ _ _ test.2.2 rb.2.2 rs.2.2 rc.2.2

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid).1 :=
  WordHashCommonBackendCPUWordRead.valid_after dataWidth (.register (.argument .initialized)) (salt dataWidth state valid).1
    (salt_valid dataWidth state valid)

end DynamicLexBFS.WordHashCommonBackendCPUCandidateView
