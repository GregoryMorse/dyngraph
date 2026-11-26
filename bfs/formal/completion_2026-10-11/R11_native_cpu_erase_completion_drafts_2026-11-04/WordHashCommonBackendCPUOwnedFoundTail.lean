module
public import WordHashCommonBackendCPUOwnedFirstKey
public import WordHashCommonBackendOwnedFound

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFoundTail
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedFound (secondKey plantOperation)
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
  if last then WordHashCommonBackendCPUOwnedFixed.run dataWidth destination .close state valid else
    let second:=WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base true destination secondKey state valid hword
    let secondValid:=WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base true destination secondKey state valid hword
    let planted:=WordHashCommonBackendCPUOwnedFixed.run dataWidth destination plantOperation second secondValid
    WordHashCommonBackendCPUOwnedFixed.run dataWidth destination .close planted
      (WordHashCommonBackendCPUOwnedFixed.valid_after dataWidth destination plantOperation second secondValid)

def profile (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth last base destination state valid hword,
    if last then (WordHashCommonBackendCPUOwnedFixed.profile dataWidth destination .close state valid).2 else
      let second:=WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base true destination secondKey state valid hword
      let secondValid:=WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base true destination secondKey state valid hword
      let planted:=WordHashCommonBackendCPUOwnedFixed.run dataWidth destination plantOperation second secondValid
      (WordHashCommonBackendCPUOwnedProtectedUnlink.profile dataWidth base true destination secondKey state valid hword).2+
      (WordHashCommonBackendCPUOwnedFixed.profile dataWidth destination plantOperation second secondValid).2+
      (WordHashCommonBackendCPUOwnedFixed.profile dataWidth destination .close planted
        (WordHashCommonBackendCPUOwnedFixed.valid_after dataWidth destination plantOperation second secondValid)).2)

def protectedBound (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : WordHashCommonBackendOwnedInput.Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  7*WordHashCommonROMNativeCall.allowance+16619+(3*WordHashCommonROMNativeCall.allowance+9682)*
    WordHashCommonBackendCPUOwnedProtectedUnlink.visits dataWidth base again destination key input physical

def bound (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  if last then WordHashCommonBackendCPUOwnedFixed.bound .close else
    protectedBound dataWidth base true destination secondKey input physical+
    WordHashCommonBackendCPUOwnedFixed.bound plantOperation+WordHashCommonBackendCPUOwnedFixed.bound .close

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth last base destination state valid hword) input (WordHashCommonBackendOwnedFound.tailReference last base destination input physical) ∧
      (profile dataWidth last base destination state valid hword).2≤bound dataWidth last base destination input physical := by
  cases last with
  | true => exact WordHashCommonBackendCPUOwnedFixed.correct_cost dataWidth base destination .close state valid logical input physical bank control cache owned
  | false =>
    let second:=WordHashCommonBackendCPUOwnedProtectedUnlink.run dataWidth base true destination secondKey state valid hword
    let secondValid:=WordHashCommonBackendCPUOwnedProtectedUnlink.valid_after dataWidth base true destination secondKey state valid hword
    have removed:=WordHashCommonBackendCPUOwnedProtectedUnlink.correct_cost dataWidth base true destination secondKey state valid hword logical input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=removed.1
    have planted:=WordHashCommonBackendCPUOwnedFixed.correct_cost dataWidth base destination plantOperation second secondValid
      middle input (WordHashCommonBackendOwnedProtectedUnlink.reference base true destination secondKey input physical) b c k o
    obtain ⟨following,fb,fc,fk,fo⟩:=planted.1
    have closed:=WordHashCommonBackendCPUOwnedFixed.correct_cost dataWidth base destination .close
      (WordHashCommonBackendCPUOwnedFixed.run dataWidth destination plantOperation second secondValid)
      (WordHashCommonBackendCPUOwnedFixed.valid_after dataWidth destination plantOperation second secondValid)
      following input _ fb fc fk fo
    exact ⟨closed.1,Nat.add_le_add (Nat.add_le_add removed.2.2 planted.2) closed.2⟩

theorem valid_after (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth last base destination state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth last base destination state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFoundTail
