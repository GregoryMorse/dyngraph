module
public import WordHashCommonBackendCPUOwnedMigrating
public import WordHashCommonBackendOwnedCoreBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreBody
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedCoreTag.run WordHashCommonBackendCPUOwnedCoreTag.charge
  WordHashCommonBackendCPUOwnedMigrating.run WordHashCommonBackendCPUOwnedMigrating.profile WordHashCommonBackendCPUOwnedMigrating.bound
  WordHashCommonBackendCPUOwnedNonMigrating.run WordHashCommonBackendCPUOwnedNonMigrating.profile WordHashCommonBackendCPUOwnedNonMigrating.bound

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUFlow.branch
    (fun state valid=>WordHashCommonBackendCPUOwnedMigrating.run dataWidth base edit state valid hword)
    (fun state valid=>WordHashCommonBackendCPUOwnedNonMigrating.run dataWidth base edit state valid hword)
    (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state) (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid)

def profile (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base edit state valid hword,WordHashCommonBackendCPUFlow.branchCost
    (fun state valid=>(WordHashCommonBackendCPUOwnedMigrating.profile dataWidth base edit state valid hword).2)
    (fun state valid=>(WordHashCommonBackendCPUOwnedNonMigrating.profile dataWidth base edit state valid hword).2)
    (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state) (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid)
    (WordHashCommonBackendCPUOwnedCoreTag.charge dataWidth state))

def bound (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  117+(if input.frame.tag.val=1 then WordHashCommonBackendCPUOwnedMigrating.bound dataWidth base edit input (WordHashPhysicalCore.control input.frame physical)
    else WordHashCommonBackendCPUOwnedNonMigrating.bound dataWidth base edit input (WordHashPhysicalCore.control input.frame physical))

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control (WordHashPhysicalCore.control input.frame physical))
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (current : WordHashCommonBackendOwnedCoreTag.Current input physical) :
    Spec dataWidth (run dataWidth base edit state valid hword) (WordHashCommonBackendOwnedCoreBody.reference base edit input physical)
      (WordHashCommonBackendOwnedCoreBody.outputInput base edit input physical) ∧
      (profile dataWidth base edit state valid hword).2≤bound dataWidth base edit input physical := by
  have checked:=WordHashCommonBackendCPUOwnedCoreTag.correct_cost dataWidth state view input
    (WordHashPhysicalCore.control input.frame physical) bank control cache owned current hword
  obtain ⟨middle,b,c,k,o⟩:=checked.1
  have yes:=WordHashCommonBackendCPUOwnedMigrating.correct_cost dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
    (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword middle input (WordHashPhysicalCore.control input.frame physical) b c k o
  have no:=WordHashCommonBackendCPUOwnedNonMigrating.correct_cost dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
    (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword middle input (WordHashPhysicalCore.control input.frame physical) b c k o
  have selected:=WordHashCommonBackendCPUConditional.compose (fun actual saved target=>Spec dataWidth actual target saved)
    (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).2 (WordHashCommonBackendOwnedCoreTag.reference input)
    (WordHashCommonBackendCPUOwnedMigrating.run dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword)
    (WordHashCommonBackendCPUOwnedNonMigrating.run dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword)
    (WordHashCommonBackendOwnedMigrating.outputInput base edit input (WordHashPhysicalCore.control input.frame physical))
    (WordHashCommonBackendOwnedNonMigrating.outputInput base edit input (WordHashPhysicalCore.control input.frame physical))
    (WordHashCommonBackendOwnedMigrating.reference base edit input (WordHashPhysicalCore.control input.frame physical))
    (WordHashCommonBackendOwnedNonMigrating.reference base edit input (WordHashPhysicalCore.control input.frame physical))
    (WordHashCommonBackendCPUOwnedCoreTag.charge dataWidth state)
    (WordHashCommonBackendCPUOwnedMigrating.profile dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword).2
    (WordHashCommonBackendCPUOwnedNonMigrating.profile dataWidth base edit (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword).2 117
    (WordHashCommonBackendCPUOwnedMigrating.bound dataWidth base edit input (WordHashPhysicalCore.control input.frame physical))
    (WordHashCommonBackendCPUOwnedNonMigrating.bound dataWidth base edit input (WordHashPhysicalCore.control input.frame physical))
    checked.2.1 yes.1 no.1 checked.2.2 yes.2 no.2
  have same : (if WordHashCommonBackendOwnedCoreTag.reference input then
      WordHashCommonBackendOwnedMigrating.reference base edit input (WordHashPhysicalCore.control input.frame physical)
      else WordHashCommonBackendOwnedNonMigrating.reference base edit input (WordHashPhysicalCore.control input.frame physical))=
      WordHashCommonBackendOwnedCoreBody.reference base edit input physical := by
    by_cases active : input.frame.tag.val=1
    · simpa only [WordHashCommonBackendOwnedCoreTag.reference,active,decide_true,ite_true] using
        WordHashCommonBackendOwnedCoreBody.migrating_reference dataWidth base edit input physical active
    · have body:=WordHashCommonBackendOwnedNonMigrating.reference_body dataWidth base edit input physical active
      cases edit <;> simpa only [WordHashCommonBackendOwnedCoreTag.reference,active,decide_false,Bool.false_eq_true,ite_false,
        WordHashCommonBackendOwnedCoreBody.reference,WordHashCommonBackendOwnedCoreBody.logicalEdit] using body
  rw [same] at selected
  simpa only [run,profile,bound,WordHashCommonBackendCPUFlow.branch,WordHashCommonBackendCPUFlow.branchCost,
    WordHashCommonBackendOwnedCoreBody.outputInput,WordHashCommonBackendOwnedCoreTag.reference,decide_eq_true_eq] using selected

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base edit state valid hword).1 := by
  cases flag : (WordHashCommonBackendCPUOwnedCoreTag.run dataWidth state).2 with
  | true =>
    simp only [run,WordHashCommonBackendCPUFlow.branch,flag,ite_true]
    exact WordHashCommonBackendCPUOwnedMigrating.valid_after dataWidth base edit _ (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword
  | false =>
    simp only [run,WordHashCommonBackendCPUFlow.branch,flag,Bool.false_eq_true,ite_false]
    exact WordHashCommonBackendCPUOwnedNonMigrating.valid_after dataWidth base edit _ (WordHashCommonBackendCPUOwnedCoreTag.valid_after dataWidth state valid) hword

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreBody
