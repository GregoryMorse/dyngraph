module
public import WordHashCommonBackendCPUOwnedEraseReady

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedInsideLoaded
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedInside (afterLoadInput afterLoadReference successReference)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  let absent:=WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid
  let synced:=WordHashCommonBackendCPUContextCounters.run dataWidth destination absent.1 absentValid
  let syncedValid:=WordHashCommonBackendCPUContextCounters.valid_after dataWidth destination absent.1 absentValid
  if absent.2 then synced else
    let last:=WordHashCommonBackendCPUEraseLast.run dataWidth synced
    WordHashCommonBackendCPUOwnedFound.run dataWidth last.2 base destination last.1
      (WordHashCommonBackendCPUOwnedEraseReady.last dataWidth synced syncedValid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let absent:=WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid
  let synced:=WordHashCommonBackendCPUContextCounters.run dataWidth destination absent.1 absentValid
  let syncedValid:=WordHashCommonBackendCPUContextCounters.valid_after dataWidth destination absent.1 absentValid
  (run dataWidth base destination state valid hword,
    WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state+
    (WordHashCommonBackendCPUContextCounters.profile dataWidth destination absent.1).2+
    if absent.2 then 0 else
      let last:=WordHashCommonBackendCPUEraseLast.run dataWidth synced
      (WordHashCommonBackendCPUEraseLast.profile dataWidth synced.val).2+
      (WordHashCommonBackendCPUOwnedFound.profile dataWidth last.2 base destination last.1
        (WordHashCommonBackendCPUOwnedEraseReady.last dataWidth synced syncedValid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  117+96+(if WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store then 0 else
    173+WordHashCommonBackendCPUOwnedFound.bound dataWidth (WordHashPhysicalErase.isLast physical.core) base destination input
      (WordHashCommonBackendContextCounters.reference destination physical))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedFound.run WordHashCommonBackendCPUOwnedFound.profile
  WordHashCommonBackendCPUContextCounters.run WordHashCommonBackendCPUContextCounters.profile
  WordHashCommonBackendCPUEraseLast.run WordHashCommonBackendCPUEraseLast.profile

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination state valid hword) (afterLoadInput destination input physical) (afterLoadReference base destination input physical) ∧
      (profile dataWidth base destination state valid hword).2≤bound dataWidth base destination input physical := by
  let absent:=WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state
  let absentValid:=WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid
  let synced:=WordHashCommonBackendCPUContextCounters.run dataWidth destination absent.1 absentValid
  let syncedValid:=WordHashCommonBackendCPUContextCounters.valid_after dataWidth destination absent.1 absentValid
  have guard:=WordHashCommonBackendCPUOwnedEraseFront.load_missing_correct_cost dataWidth state logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=guard.1
  have recorded:=WordHashCommonBackendCPUContextCounters.correct_cost dataWidth destination absent.1 absentValid middle input physical b c k o
  obtain ⟨next,bn,cn,kn,on⟩:=recorded.1
  have last:=WordHashCommonBackendCPUOwnedEraseFront.last_correct_cost dataWidth synced next input
    (WordHashCommonBackendContextCounters.reference destination physical) bn cn kn on
  obtain ⟨following,fb,fc,fk,fo⟩:=last.1
  have lastEq:=last.2.1
  rw [WordHashCommonBackendContextCounters.reference_core] at lastEq
  have found:=WordHashCommonBackendCPUOwnedFound.correct_cost dataWidth (WordHashCommonBackendCPUEraseLast.run dataWidth synced).2 base destination
    (WordHashCommonBackendCPUEraseLast.run dataWidth synced).1 (WordHashCommonBackendCPUOwnedEraseReady.last dataWidth synced syncedValid) hword
    following input (WordHashCommonBackendContextCounters.reference destination physical) fb fc fk fo
  have referenceEq:=congrArg (fun decision=>WordHashCommonBackendOwnedFound.reference decision base destination input
    (WordHashCommonBackendContextCounters.reference destination physical)) lastEq
  have represented:=Eq.mp (congrArg (fun target=>Result dataWidth
    (WordHashCommonBackendCPUOwnedFound.run dataWidth (WordHashCommonBackendCPUEraseLast.run dataWidth synced).2 base destination
      (WordHashCommonBackendCPUEraseLast.run dataWidth synced).1 (WordHashCommonBackendCPUOwnedEraseReady.last dataWidth synced syncedValid) hword)
    (WordHashCommonBackendOwnedFound.capturedInput input (WordHashCommonBackendContextCounters.reference destination physical)) target) referenceEq) found.1
  have costEq:=congrArg (fun decision=>WordHashCommonBackendCPUOwnedFound.bound dataWidth decision base destination input
    (WordHashCommonBackendContextCounters.reference destination physical)) lastEq
  have bounded:=Eq.mp (congrArg (fun amount=>(WordHashCommonBackendCPUOwnedFound.profile dataWidth
    (WordHashCommonBackendCPUEraseLast.run dataWidth synced).2 base destination (WordHashCommonBackendCPUEraseLast.run dataWidth synced).1
    (WordHashCommonBackendCPUOwnedEraseReady.last dataWidth synced syncedValid) hword).2≤amount) costEq) found.2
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
  exact select (Result dataWidth) _ _ _ _ _ _ _ _ _ 0 _ _ 0 _ guard.2.1 recorded.1 represented
    (Nat.add_le_add guard.2.2 recorded.2) (Nat.le_refl 0) (Nat.add_le_add last.2.2 bounded)

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedInsideLoaded
