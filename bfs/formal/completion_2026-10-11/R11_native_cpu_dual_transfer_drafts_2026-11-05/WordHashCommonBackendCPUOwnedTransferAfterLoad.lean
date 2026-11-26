module
public import WordHashCommonBackendCPUOwnedTransferLoad
public import WordHashCommonBackendOwnedTransferAfterLoad

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferAfterLoad
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  let checked:=WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state
  if checked.2 then (checked.1,false) else WordHashCommonBackendCPUOwnedCapturedDual.run dataWidth base checked.1
    (WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state
  (run dataWidth base state valid hword,WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state+
    (if checked.2 then 0 else (WordHashCommonBackendCPUOwnedCapturedDual.profile dataWidth base checked.1
      (WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid) hword).2))

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  117+(if WordHashCommonBackendOwnedTransferAfterLoad.missing physical then 0 else WordHashCommonBackendCPUOwnedCapturedDual.bound dataWidth base input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedCapturedDual.run WordHashCommonBackendCPUOwnedCapturedDual.profile WordHashCommonBackendCPUOwnedCapturedDual.bound
  WordHashCommonBackendCPUEraseGuards.loadMissing

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedTransferAfterLoad.outputInput base input physical)
      (WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedTransferAfterLoad.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have checked:=WordHashCommonBackendCPUOwnedEraseFront.load_missing_correct_cost dataWidth state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=checked.1
  have called:=WordHashCommonBackendCPUOwnedCapturedDual.correct_cost dataWidth base (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1
    (WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid) hword middle input physical b c k o
  have flag : (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).2=WordHashCommonBackendOwnedTransferAfterLoad.missing physical := checked.2.1
  have selected:=WordHashCommonBackendCPUConditional.compose
    (fun (actual : Live dataWidth × Bool) (saved : Input dataWidth) (target : WordHashPhysicalControl.Outcome dataWidth)=>
      Result dataWidth actual.1 saved target.state ∧ actual.2=target.accepted)
    (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).2 (WordHashCommonBackendOwnedTransferAfterLoad.missing physical)
    ((WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1,false)
    (WordHashCommonBackendCPUOwnedCapturedDual.run dataWidth base (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1
      (WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid) hword)
    input (WordHashCommonBackendOwnedCapturedDual.outputInput base input physical)
    ⟨physical,false⟩ (WordHashCommonBackendOwnedTransferAfterLoad.successReference base input physical)
    (WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state) 0
    (WordHashCommonBackendCPUOwnedCapturedDual.profile dataWidth base (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1
      (WordHashCommonBackendCPUOwnedEraseReady.loadMissing dataWidth state valid) hword).2
    117 0 (WordHashCommonBackendCPUOwnedCapturedDual.bound dataWidth base input physical)
    flag ⟨checked.1,rfl⟩ ⟨called.1,called.2.1⟩ checked.2.2 (Nat.le_refl 0) called.2.2
  exact ⟨selected.1.1,selected.1.2,selected.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedTransferAfterLoad
