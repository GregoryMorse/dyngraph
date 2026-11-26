module
public import WordHashCommonBackendCPUOwnedDualSuccess
public import WordHashCommonBackendOwnedDualAfterPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedDualAfterPut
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
  let checked:=WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state
  if checked.2 then (checked.1,false) else
    (WordHashCommonBackendCPUOwnedDualSuccess.run dataWidth base checked.1 (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth state valid) hword,true)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state
  (run dataWidth base state valid hword,WordHashCommonBackendCPUOwnedDualGuard.charge dataWidth state+
    (if checked.2 then 0 else (WordHashCommonBackendCPUOwnedDualSuccess.profile dataWidth base checked.1
      (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth state valid) hword).2))

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  117+(if WordHashCommonBackendOwnedDualGuard.missing physical then 0 else WordHashCommonBackendCPUOwnedDualSuccess.bound dataWidth base input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits
  WordHashCommonBackendCPUOwnedDualSuccess.run WordHashCommonBackendCPUOwnedDualSuccess.profile WordHashCommonBackendCPUOwnedDualSuccess.bound
  WordHashCommonBackendCPUOwnedDualGuard.run WordHashCommonBackendCPUOwnedDualGuard.charge

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedDualAfterPut.outputInput base input physical)
      (WordHashCommonBackendOwnedDualAfterPut.reference base input physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedDualAfterPut.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have checked:=WordHashCommonBackendCPUOwnedDualGuard.correct_cost dataWidth state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=checked.1
  have success:=WordHashCommonBackendCPUOwnedDualSuccess.correct_cost dataWidth base (WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state).1
    (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth state valid) hword middle input physical b c k o
  have selected:=WordHashCommonBackendCPUConditional.compose
    (fun (actual : Live dataWidth × Bool) (saved : Input dataWidth) (target : WordHashPhysicalControl.Outcome dataWidth)=>
      Result dataWidth actual.1 saved target.state ∧ actual.2=target.accepted)
    (WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state).2 (WordHashCommonBackendOwnedDualGuard.missing physical)
    ((WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state).1,false)
    (WordHashCommonBackendCPUOwnedDualSuccess.run dataWidth base (WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth state valid) hword,true)
    input (WordHashCommonBackendOwnedDualSuccess.outputInput base input physical)
    ⟨physical,false⟩ ⟨WordHashCommonBackendOwnedDualSuccess.reference base input physical,true⟩
    (WordHashCommonBackendCPUOwnedDualGuard.charge dataWidth state) 0
    (WordHashCommonBackendCPUOwnedDualSuccess.profile dataWidth base (WordHashCommonBackendCPUOwnedDualGuard.run dataWidth state).1
      (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth state valid) hword).2
    117 0 (WordHashCommonBackendCPUOwnedDualSuccess.bound dataWidth base input physical)
    checked.2.1 ⟨checked.1,rfl⟩ ⟨success.1,rfl⟩ checked.2.2 (Nat.le_refl 0) success.2
  exact ⟨selected.1.1,selected.1.2,selected.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedDualAfterPut
