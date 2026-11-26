module
public import WordHashCommonBackendOwnedCandidateCompute

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidateResult
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashResidentProducer (Made)

def run (width : Nat) (bits raw : Word width) (state : State width) : (State width×Option (Made width))×Nat :=
  let computed:=WordHashCommonBackendOwnedCandidateCompute.run width bits raw state
  let shown:=WordHashCommonBackendOwnedCandidateView.run width computed.1
  (shown.1,computed.2+shown.2)

def reference {width : Nat} (bits raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedCandidateCompute.reference bits raw physical

theorem run_correct_cost (width : Nat) (bits raw : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width bits raw state).1.1.current.control (reference bits raw physical) ∧
    Cache width (run width bits raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width bits raw state).1.1 input ∧
    (run width bits raw state).1.2=WordHashInteriorCandidate.view (reference bits raw physical).core.store ∧
    (run width bits raw state).2≤282 := by
  have computed:=WordHashCommonBackendOwnedCandidateCompute.run_correct_cost width bits raw state input physical h cache owned hword
  have shown:=WordHashCommonBackendOwnedCandidateView.run_correct_cost width
    (WordHashCommonBackendOwnedCandidateCompute.run width bits raw state).1 input
    (reference bits raw physical) computed.1 computed.2.1 computed.2.2.1 hword
  refine ⟨shown.1,shown.2.1,shown.2.2.1,shown.2.2.2.1,?_⟩
  have first:=computed.2.2.2;have last:=shown.2.2.2.2
  change (WordHashCommonBackendOwnedCandidateCompute.run width bits raw state).2+
    (WordHashCommonBackendOwnedCandidateView.run width (WordHashCommonBackendOwnedCandidateCompute.run width bits raw state).1).2≤282
  omega

theorem run_ready (width : Nat) (bits raw : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width bits raw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width bits raw state input physical h cache owned hword
  exact ⟨result.2.1,input,reference bits raw physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCandidateResult
