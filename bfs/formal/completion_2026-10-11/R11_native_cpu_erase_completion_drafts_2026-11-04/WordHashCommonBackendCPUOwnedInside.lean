module
public import WordHashCommonBackendCPUOwnedInsideFrom

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedInside
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedInsideFrom.run dataWidth base destination (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword)
    (WordHashCommonBackendCPUOwnedEraseReady.searched dataWidth base state valid hword) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination state valid hword,(WordHashCommonBackendCPUEraseFront.searchedProfile dataWidth base state hword).2+
    (WordHashCommonBackendCPUOwnedInsideFrom.profile dataWidth base destination (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword)
      (WordHashCommonBackendCPUOwnedEraseReady.searched dataWidth base state valid hword) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonROMNativeCall.allowance+743+WordHashCommonBackendCPULookupLoop.factor*
    (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2+
    WordHashCommonBackendCPUOwnedInsideFrom.bound dataWidth base destination input {physical with core:=WordHashPhysicalErase.searched base.val physical.core}

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination state valid hword) (WordHashCommonBackendOwnedInside.outputInput base destination input physical)
      (WordHashCommonBackendOwnedInside.reference base destination input physical) ∧
      (profile dataWidth base destination state valid hword).2≤bound dataWidth base destination input physical := by
  have searched:=WordHashCommonBackendCPUOwnedEraseFront.searched_correct_cost dataWidth base state hword logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=searched.1
  have finished:=WordHashCommonBackendCPUOwnedInsideFrom.correct_cost dataWidth base destination
    (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword) (WordHashCommonBackendCPUOwnedEraseReady.searched dataWidth base state valid hword) hword
    middle input {physical with core:=WordHashPhysicalErase.searched base.val physical.core} b c k o
  exact ⟨finished.1,Nat.add_le_add searched.2 finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedInside
