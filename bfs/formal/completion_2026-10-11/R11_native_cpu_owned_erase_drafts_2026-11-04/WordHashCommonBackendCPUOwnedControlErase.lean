module
public import WordHashCommonBackendCPUOwnedSelectedHash
public import WordHashCommonBackendOwnedControlErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedControlErase
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def prepared (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedSelectedHash.run dataWidth destination key (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid)
    (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)

theorem preparedValid (dataWidth : Nat) (destination : Bool) (key : Operand) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (prepared dataWidth destination key state valid) :=
  WordHashCommonBackendCPUOwnedSelectedHash.valid_after dataWidth destination key (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid)
    (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedInside.run dataWidth base destination (prepared dataWidth destination key state valid)
    (preparedValid dataWidth destination key state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination key state valid hword,(WordHashCommonBackendCPUOwnedRefresh.profile dataWidth destination state valid).2+
    (WordHashCommonBackendCPUOwnedSelectedHash.profile dataWidth destination key (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid)
      (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)).2+
    (WordHashCommonBackendCPUOwnedInside.profile dataWidth base destination (prepared dataWidth destination key state valid)
      (preparedValid dataWidth destination key state valid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (2*WordHashCommonROMNativeCall.allowance+3635)+(2*WordHashCommonROMNativeCall.allowance+4069)+
    WordHashCommonBackendCPUOwnedInside.bound dataWidth base destination input (WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base destination key state valid hword) (WordHashCommonBackendOwnedControlErase.outputInput base destination key input physical)
      (WordHashCommonBackendOwnedControlErase.reference base destination key input physical) ∧
      (profile dataWidth base destination key state valid hword).2≤bound dataWidth base destination key input physical := by
  have refreshed:=WordHashCommonBackendCPUOwnedRefresh.correct_cost dataWidth destination state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=refreshed.1
  have hashed:=WordHashCommonBackendCPUOwnedSelectedHash.correct_cost dataWidth destination key
    (WordHashCommonBackendCPUOwnedRefresh.run dataWidth destination state valid) (WordHashCommonBackendCPUOwnedRefresh.valid_after dataWidth destination state valid)
    middle input (WordHashCommonBackendOwnedRefresh.reference destination input physical) b c k o
  obtain ⟨following,fb,fc,fk,fo⟩:=hashed.1
  have finished:=WordHashCommonBackendCPUOwnedInside.correct_cost dataWidth base destination (prepared dataWidth destination key state valid)
    (preparedValid dataWidth destination key state valid) hword following input
    (WordHashCommonBackendOwnedControlErase.preparedReference destination key input physical) fb fc fk fo
  exact ⟨finished.1,Nat.add_le_add (Nat.add_le_add refreshed.2 hashed.2) finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedControlErase
