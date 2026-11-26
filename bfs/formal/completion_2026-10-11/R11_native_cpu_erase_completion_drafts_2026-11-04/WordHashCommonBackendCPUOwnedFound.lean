module
public import WordHashCommonBackendCPUOwnedFoundTail

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFound
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedFound (keySource firstKey capturedInput firstReference)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  let captured:=WordHashCommonBackendCPUOwnedFirstKey.run dataWidth keySource state valid
  let capturedValid:=WordHashCommonBackendCPUOwnedFirstKey.valid_after dataWidth keySource state valid
  let first:=WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base false destination firstKey captured capturedValid hword
  WordHashCommonBackendCPUOwnedFoundTail.run dataWidth last base destination first
    (WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base false destination firstKey captured capturedValid hword) hword

def profile (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let captured:=WordHashCommonBackendCPUOwnedFirstKey.run dataWidth keySource state valid
  let capturedValid:=WordHashCommonBackendCPUOwnedFirstKey.valid_after dataWidth keySource state valid
  let first:=WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base false destination firstKey captured capturedValid hword
  (run dataWidth last base destination state valid hword,(WordHashCommonBackendCPUOwnedFirstKey.profile dataWidth keySource state).2+
    (WordHashCommonBackendCPUOwnedProtectedUnlink.profile dataWidth base false destination firstKey captured capturedValid hword).2+
    (WordHashCommonBackendCPUOwnedFoundTail.profile dataWidth last base destination first
      (WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base false destination firstKey captured capturedValid hword) hword).2)

def bound (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  let captured:=capturedInput input physical
  48+WordHashCommonBackendCPUOwnedFoundTail.protectedBound dataWidth base false destination firstKey captured physical+
    WordHashCommonBackendCPUOwnedFoundTail.bound dataWidth last base destination captured (firstReference base destination captured physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth last base destination state valid hword) (capturedInput input physical) (WordHashCommonBackendOwnedFound.reference last base destination input physical) ∧
      (profile dataWidth last base destination state valid hword).2≤bound dataWidth last base destination input physical := by
  let captured:=WordHashCommonBackendCPUOwnedFirstKey.run dataWidth keySource state valid
  let capturedValid:=WordHashCommonBackendCPUOwnedFirstKey.valid_after dataWidth keySource state valid
  have saved:=WordHashCommonBackendCPUOwnedFirstKey.correct_cost dataWidth keySource state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=saved.1
  have first:=WordHashCommonBackendCPUOwnedProtectedUnlink.correct_cost dataWidth base false destination firstKey captured capturedValid hword
    middle (capturedInput input physical) physical b c k o
  obtain ⟨following,fb,fc,fk,fo⟩:=first.1
  have finished:=WordHashCommonBackendCPUOwnedFoundTail.correct_cost dataWidth last base destination
    (WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base false destination firstKey captured capturedValid hword)
    (WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base false destination firstKey captured capturedValid hword) hword
    following (capturedInput input physical) (firstReference base destination (capturedInput input physical) physical) fb fc fk fo
  exact ⟨finished.1,Nat.add_le_add (Nat.add_le_add saved.2 first.2.2) finished.2⟩

theorem valid_after (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth last base destination state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth last base destination state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFound
