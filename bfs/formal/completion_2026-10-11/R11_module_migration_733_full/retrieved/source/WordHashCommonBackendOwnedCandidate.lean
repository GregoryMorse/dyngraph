module
public import WordHashCommonBackendOwnedCandidateResult
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidate
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashResidentProducer (Made)

theorem save_supported : WordHashPhysicalStack.codeOnly WordHashInteriorCandidate.saveCode := by repeat' constructor
theorem restore_supported : WordHashPhysicalStack.codeOnly WordHashInteriorCandidate.restoreCode := by repeat' constructor

def join {S T : Type} (saved : S×Nat) (computed : (S×T)×Nat) (restored : S×Nat) : (S×T)×Nat :=
  ((restored.1,computed.1.2),saved.2+computed.2+restored.2)

theorem join_fields {S T : Type} (saved : S×Nat) (computed : (S×T)×Nat) (restored : S×Nat) :
    (join saved computed restored).1.1=restored.1 ∧
    (join saved computed restored).1.2=computed.1.2 ∧
    (join saved computed restored).2=saved.2+computed.2+restored.2 := ⟨rfl,rfl,rfl⟩

def run (width : Nat) (base bits raw : Word width) (state : State width) : (State width×Option (Made width))×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.saveCode save_supported state
  let computed:=WordHashCommonBackendOwnedCandidateResult.run width bits raw saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.restoreCode restore_supported computed.1.1
  join saved computed restored

def saved {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedStack.reference base WordHashInteriorCandidate.saveCode physical

def computed {width : Nat} (base bits raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedCandidateResult.reference bits raw (saved base physical)

def reference {width : Nat} (base bits raw : Word width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Made width) :=
  (WordHashCommonBackendOwnedStack.reference base WordHashInteriorCandidate.restoreCode (computed base bits raw physical),
    WordHashInteriorCandidate.view (computed base bits raw physical).core.store)

theorem reference_actual (width : Nat) (base bits raw : Word width) (physical : WordHashPhysicalControl.State width) :
    ((reference base bits raw physical).1.core,(reference base bits raw physical).2)=
      WordHashPhysicalProducer.candidate base.val bits raw physical.core := rfl

theorem code_lengths : WordHashInteriorCandidate.saveCode.length=6 ∧ WordHashInteriorCandidate.restoreCode.length=12 := ⟨rfl,rfl⟩

attribute [local irreducible] WordHashCommonBackendOwnedStack.profile
  WordHashCommonBackendOwnedCandidateResult.run

theorem run_fields (width : Nat) (base bits raw : Word width) (state : State width) :
    let saved:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.saveCode save_supported state
    let computed:=WordHashCommonBackendOwnedCandidateResult.run width bits raw saved.1
    let restored:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.restoreCode restore_supported computed.1.1
    (run width base bits raw state).1.1=restored.1 ∧
    (run width base bits raw state).1.2=computed.1.2 ∧
    (run width base bits raw state).2=saved.2+computed.2+restored.2 := by
  let saved:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.saveCode save_supported state
  let computed:=WordHashCommonBackendOwnedCandidateResult.run width bits raw saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.restoreCode restore_supported computed.1.1
  exact join_fields saved computed restored

theorem run_correct_cost (width : Nat) (base bits raw : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base bits raw state).1.1.current.control (reference base bits raw physical).1 ∧
    Cache width (run width base bits raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base bits raw state).1.1 input ∧
    (run width base bits raw state).1.2=(reference base bits raw physical).2 ∧ (run width base bits raw state).2≤1290 := by
  have save:=WordHashCommonBackendOwnedStack.profile_correct_cost width base WordHashInteriorCandidate.saveCode save_supported
    state input physical h cache owned
  have calculate:=WordHashCommonBackendOwnedCandidateResult.run_correct_cost width bits raw
    (WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.saveCode save_supported state).1
    input (saved base physical) save.1 save.2.1 save.2.2.1 hword
  have restore:=WordHashCommonBackendOwnedStack.profile_correct_cost width base WordHashInteriorCandidate.restoreCode restore_supported
    (WordHashCommonBackendOwnedCandidateResult.run width bits raw
      (WordHashCommonBackendOwnedStack.profile width base WordHashInteriorCandidate.saveCode save_supported state).1).1.1
    input (computed base bits raw physical) calculate.1 calculate.2.1 calculate.2.2.1
  have fields:=run_fields width base bits raw state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact restore.1
  · rw [fields.1];exact restore.2.1
  · rw [fields.1];exact restore.2.2.1
  · rw [fields.2.1];exact calculate.2.2.2.1
  · rw [fields.2.2]
    have a:=save.2.2.2;have b:=calculate.2.2.2.2;have c:=restore.2.2.2
    rw [code_lengths.1] at a
    rw [code_lengths.2] at c
    omega

theorem run_ready (width : Nat) (base bits raw : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base bits raw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base bits raw state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base bits raw physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCandidate
