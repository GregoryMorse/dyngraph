module
public import WordHashCommonBackendCPUOwnedRawPut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedPut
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

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCounterResult.run dataWidth destination (WordHashCommonBackendCPUOwnedRawPut.run dataWidth base destination key payload state valid hword)
    (WordHashCommonBackendCPUOwnedRawPut.valid_after dataWidth base destination key payload state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base destination key payload state valid hword,(WordHashCommonBackendCPUOwnedRawPut.profile dataWidth base destination key payload state valid hword).2+
    (WordHashCommonBackendCPUCounterResult.profile dataWidth destination (WordHashCommonBackendCPUOwnedRawPut.run dataWidth base destination key payload state valid hword)).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedRawPut.bound dataWidth base destination key payload input physical+96

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base destination key payload state valid hword) input
      (WordHashCommonBackendOwnedPut.reference base destination key payload input physical) ∧
      (profile dataWidth base destination key payload state valid hword).2≤bound dataWidth base destination key payload input physical := by
  have placed:=WordHashCommonBackendCPUOwnedRawPut.correct_cost dataWidth base destination key payload state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=placed.1
  have recorded:=WordHashCommonBackendCPUCounterResult.correct_cost dataWidth destination
    (WordHashCommonBackendCPUOwnedRawPut.run dataWidth base destination key payload state valid hword)
    (WordHashCommonBackendCPUOwnedRawPut.valid_after dataWidth base destination key payload state valid hword)
    middle input (WordHashCommonBackendOwnedRawPut.reference base destination key payload input physical) b c k o
  exact ⟨recorded.1,Nat.add_le_add placed.2 recorded.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key payload : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base destination key payload state valid hword) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base destination key payload state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedPut
