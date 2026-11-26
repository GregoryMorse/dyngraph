module
public import WordHashCommonBackendOwnedCandidateCode
public import WordHashCommonBackendOwnedCandidateGuard
public import WordHashCommonBackendOwnedCandidateView

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidateCompute
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def loaded {width : Nat} (bits raw : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedCandidateCode.reference bits raw WordHashInteriorCandidate.inputCode physical

def reference {width : Nat} (bits raw : Word width) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width :=
  {physical with core:=WordHashPhysicalProducer.compute bits raw physical.core}

theorem reference_cases (width : Nat) (bits raw : Word width) (physical : WordHashPhysicalControl.State width) :
    reference bits raw physical=
      if WordHashInteriorCandidate.valid (loaded bits raw physical).core.store then
        WordHashCommonBackendOwnedCandidateCode.reference bits raw WordHashInteriorCandidate.bodyCode (loaded bits raw physical)
      else loaded bits raw physical := by
  unfold reference loaded WordHashCommonBackendOwnedCandidateCode.reference WordHashPhysicalProducer.compute WordHashInteriorCandidate.compute
  dsimp only
  split <;> rfl

def branch {S : Type} (prepared : S×Nat) (checked : (S×Bool)×Nat) (body : S→S×Nat) : S×Nat :=
  if checked.1.2 then
    let changed:=body checked.1.1
    (changed.1,prepared.2+checked.2+changed.2+1)
  else (checked.1.1,prepared.2+checked.2+1)

theorem branch_correct {S : Type} (prepared : S×Nat) (checked : (S×Bool)×Nat) (body : S→S×Nat)
    (post : S→Prop) (reject : checked.1.2=false→post checked.1.1)
    (accept : checked.1.2=true→post (body checked.1.1).1)
    (firstCost : prepared.2≤72) (testCost : checked.2≤31) (lastCost : (body checked.1.1).2≤144) :
    post (branch prepared checked body).1 ∧ (branch prepared checked body).2≤248 := by
  cases accepted : checked.1.2 with
  | false =>
    simp only [branch,accepted,Bool.false_eq_true,ite_false]
    exact ⟨reject accepted,by omega⟩
  | true =>
    simp only [branch,accepted,ite_true]
    exact ⟨accept accepted,by omega⟩

def run (width : Nat) (bits raw : Word width) (state : State width) : State width×Nat :=
  let prepared:=WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state
  let checked:=WordHashCommonBackendOwnedCandidateGuard.run width prepared.1
  branch prepared checked (fun current=>WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.bodyCode current)

theorem code_lengths : WordHashInteriorCandidate.inputCode.length=3 ∧ WordHashInteriorCandidate.bodyCode.length=6 := ⟨rfl,rfl⟩

attribute [local irreducible] WordHashCommonBackendOwnedCandidateCode.run
  WordHashCommonBackendOwnedCandidateGuard.run branch

theorem run_correct_cost (width : Nat) (bits raw : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width bits raw state).1.current.control (reference bits raw physical) ∧
    Cache width (run width bits raw state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width bits raw state).1 input ∧ (run width bits raw state).2≤248 := by
  have prepared:=WordHashCommonBackendOwnedCandidateCode.run_correct_cost width bits raw WordHashInteriorCandidate.inputCode
    state input physical h cache owned hword
  have checked:=WordHashCommonBackendOwnedCandidateGuard.run_correct_cost width
    (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1 input
    (loaded bits raw physical) prepared.1 prepared.2.1 prepared.2.2.1
  have changed:=WordHashCommonBackendOwnedCandidateCode.run_correct_cost width bits raw WordHashInteriorCandidate.bodyCode
    (WordHashCommonBackendOwnedCandidateGuard.run width
      (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1).1.1
    input (loaded bits raw physical) checked.1 checked.2.1 checked.2.2.1 hword
  have a:=prepared.2.2.2;have b:=checked.2.2.2.2;have c:=changed.2.2.2
  rw [code_lengths.1] at a
  rw [code_lengths.2] at c
  let post : State width→Prop:=fun current=>Rep current.current.control (reference bits raw physical) ∧
    Cache width current.current.control.bank.bank.backend ∧ OwnedRep current input
  have reject : (WordHashCommonBackendOwnedCandidateGuard.run width
      (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1).1.2=false→
      post (WordHashCommonBackendOwnedCandidateGuard.run width
        (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1).1.1 := by
    intro accepted
    have flag:=checked.2.2.2.1.symm.trans accepted
    have same : reference bits raw physical=loaded bits raw physical := by
      rw [reference_cases,flag]
      rfl
    change Rep _ (reference bits raw physical) ∧ _ ∧ _
    rw [same]
    exact ⟨checked.1,checked.2.1,checked.2.2.1⟩
  have accept : (WordHashCommonBackendOwnedCandidateGuard.run width
      (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1).1.2=true→
      post (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.bodyCode
        (WordHashCommonBackendOwnedCandidateGuard.run width
          (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1).1.1).1 := by
    intro accepted
    have flag:=checked.2.2.2.1.symm.trans accepted
    have same : reference bits raw physical=
        WordHashCommonBackendOwnedCandidateCode.reference bits raw WordHashInteriorCandidate.bodyCode (loaded bits raw physical) := by
      rw [reference_cases,flag]
      rfl
    change Rep _ (reference bits raw physical) ∧ _ ∧ _
    rw [same]
    exact ⟨changed.1,changed.2.1,changed.2.2.1⟩
  have result:=branch_correct
    (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state)
    (WordHashCommonBackendOwnedCandidateGuard.run width
      (WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.inputCode state).1)
    (fun current=>WordHashCommonBackendOwnedCandidateCode.run width bits raw WordHashInteriorCandidate.bodyCode current)
    post reject accept a b c
  exact ⟨result.1.1,result.1.2.1,result.1.2.2,result.2⟩

theorem run_ready (width : Nat) (bits raw : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width bits raw state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width bits raw state input physical h cache owned hword
  exact ⟨result.2.1,input,reference bits raw physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCandidateCompute
