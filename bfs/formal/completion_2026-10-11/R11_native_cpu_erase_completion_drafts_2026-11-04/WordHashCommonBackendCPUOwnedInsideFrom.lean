module
public import WordHashCommonBackendCPUOwnedInsideLoaded

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedInsideFrom
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedInside (fromInput fromReference)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  let absent:=WordHashCommonBackendCPUEraseGuards.missing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.missing dataWidth state valid
  if absent.2 then WordHashCommonBackendCPUContextCounters.run dataWidth destination absent.1 absentValid else
    WordHashCommonBackendCPUOwnedInsideLoaded.run dataWidth base destination (WordHashCommonBackendCPUEraseFront.loadedRun dataWidth absent.1)
      (WordHashCommonBackendCPUOwnedEraseReady.loaded dataWidth base absent.1 absentValid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let absent:=WordHashCommonBackendCPUEraseGuards.missing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.missing dataWidth state valid
  (run dataWidth base destination state valid hword,
    WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state+
    if absent.2 then (WordHashCommonBackendCPUContextCounters.profile dataWidth destination absent.1).2 else
      (WordHashCommonBackendCPUEraseFront.loadedProfile dataWidth absent.1).2+
      (WordHashCommonBackendCPUOwnedInsideLoaded.profile dataWidth base destination (WordHashCommonBackendCPUEraseFront.loadedRun dataWidth absent.1)
        (WordHashCommonBackendCPUOwnedEraseReady.loaded dataWidth base absent.1 absentValid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  117+(if WordHashInteriorStore.test WordHashWordErase.missing physical.core.store then 96 else
    WordHashCommonROMNativeCall.allowance+167+WordHashCommonBackendCPUOwnedInsideLoaded.bound dataWidth base destination input
      {physical with core:=WordHashPhysicalErase.loaded base.val physical.core})

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedInsideLoaded.run WordHashCommonBackendCPUOwnedInsideLoaded.profile
  WordHashCommonBackendCPUContextCounters.run WordHashCommonBackendCPUContextCounters.profile

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination state valid hword) (fromInput base destination input physical) (fromReference base destination input physical) ∧
      (profile dataWidth base destination state valid hword).2≤bound dataWidth base destination input physical := by
  let absent:=WordHashCommonBackendCPUEraseGuards.missing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.missing dataWidth state valid
  have guard:=WordHashCommonBackendCPUOwnedEraseFront.missing_correct_cost dataWidth state logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=guard.1
  have recorded:=WordHashCommonBackendCPUContextCounters.correct_cost dataWidth destination absent.1 absentValid middle input physical b c k o
  have loaded:=WordHashCommonBackendCPUOwnedEraseFront.loaded_correct_cost dataWidth base absent.1 middle input physical b c k o
  obtain ⟨following,fb,fc,fk,fo⟩:=loaded.1
  have finished:=WordHashCommonBackendCPUOwnedInsideLoaded.correct_cost dataWidth base destination
    (WordHashCommonBackendCPUEraseFront.loadedRun dataWidth absent.1) (WordHashCommonBackendCPUOwnedEraseReady.loaded dataWidth base absent.1 absentValid) hword
    following input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core} fb fc fk fo
  have select {S I R : Type} (relation : S→I→R→Prop) (flag expected : Bool) (yes no : S)
      (yesInput noInput : I) (yesReference noReference : R) (before yesCost noCost beforeBound yesBound noBound : Nat)
      (chosen : flag=expected) (yesCorrect : relation yes yesInput yesReference) (noCorrect : relation no noInput noReference)
      (hb : before≤beforeBound) (hy : yesCost≤yesBound) (hn : noCost≤noBound) :
      relation (if flag then yes else no) (if expected then yesInput else noInput) (if expected then yesReference else noReference) ∧
        before+(if flag then yesCost else noCost)≤beforeBound+(if expected then yesBound else noBound) := by
    as_aux_lemma =>
      rw [chosen]
      cases expected with
      | true => simpa only [ite_true] using And.intro yesCorrect (Nat.add_le_add hb hy)
      | false => simpa only [Bool.false_eq_true,ite_false] using And.intro noCorrect (Nat.add_le_add hb hn)
  exact select (Result dataWidth) _ _ _ _ _ _ _ _ _ _ _ _ _ _ guard.2.1 recorded.1 finished.1 guard.2.2 recorded.2
    (Nat.add_le_add loaded.2 finished.2)

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedInsideFrom
