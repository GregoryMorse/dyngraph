module
public import WordHashCommonBackendCPUOwnedFixedBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFixed
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedFixed (Operation)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedFixedBody.run dataWidth destination operation (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid)
    (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)

def profile (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth destination operation state valid,(WordHashCommonBackendCPUOwnedRefresh.profile dataWidth destination state valid).2+
    (WordHashCommonBackendCPUOwnedFixedBody.profile dataWidth destination operation (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid)
      (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)).2)

def bound (operation : Operation) : Nat := 2*WordHashCommonROMNativeCall.allowance+3635+WordHashCommonBackendCPUOwnedFixedBody.bound operation

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth destination operation state valid) input (WordHashCommonBackendOwnedFixed.reference base destination operation input physical) ∧
      (profile dataWidth destination operation state valid).2≤bound operation := by
  have refreshed:=WordHashCommonBackendCPUOwnedRefresh.correct_cost dataWidth destination state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=refreshed.1
  have changed:=WordHashCommonBackendCPUOwnedFixedBody.correct_cost dataWidth base destination operation
    (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid) (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)
    middle input (WordHashCommonBackendOwnedRefresh.reference destination input physical) b c k o
  exact ⟨changed.1,Nat.add_le_add refreshed.2 changed.2⟩

theorem valid_after (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination operation state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth (WordHashLookupPacket.word dataWidth 0) destination operation state
    ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

theorem bound_eq (operation : Operation) : bound operation=6*WordHashCommonROMNativeCall.allowance+
    (match operation with | .plant _ _ _ => 7910 | .close => 7476) := by
  cases operation with
  | plant location key value =>
    unfold bound WordHashCommonBackendCPUOwnedFixedBody.bound WordHashCommonBackendCPUFixedBank.bound
      WordHashCommonBackendCPUFixedFront.bound WordHashCommonBackendCPUBankFront.hashedBound WordHashCommonBackendCPUBankFront.frontBound
    dsimp only
    omega
  | close =>
    unfold bound WordHashCommonBackendCPUOwnedFixedBody.bound WordHashCommonBackendCPUFixedBank.bound
      WordHashCommonBackendCPUFixedFront.bound WordHashCommonBackendCPUBankFront.frontBound
    dsimp only
    omega

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFixed
