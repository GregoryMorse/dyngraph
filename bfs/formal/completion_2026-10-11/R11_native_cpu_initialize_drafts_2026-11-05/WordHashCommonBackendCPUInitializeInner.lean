module
public import WordHashCommonBackendCPUInitializeSeed
public import WordHashCommonBackendCPUInitializeResult
public import WordHashCommonBackendOwnedInitializeInner

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeInner
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitializeSeed.run WordHashCommonBackendCPUInitializeResult.run

def seeded (dataWidth : Nat) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUInitializeSeed.run dataWidth draw state valid

def run (dataWidth : Nat) (draw : Word dataWidth) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializeResult.run dataWidth frame (seeded dataWidth draw state valid) (WordHashCommonBackendCPUInitializeSeed.valid_after dataWidth draw state valid)

def charge (dataWidth : Nat) (draw : Word dataWidth) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializeSeed.charge dataWidth draw state valid+
    WordHashCommonBackendCPUInitializeResult.charge dataWidth frame (seeded dataWidth draw state valid) (WordHashCommonBackendCPUInitializeSeed.valid_after dataWidth draw state valid)

def bound : Nat := WordHashCommonBackendCPUInitializeSeed.bound+WordHashCommonBackendCPUInitializeResult.bound

theorem correct_cost (dataWidth : Nat) (draw : Word dataWidth) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth draw frame state valid).1 input (WordHashCommonBackendOwnedInitializeInner.reference draw frame physical).1 ∧
      (run dataWidth draw frame state valid).2=(WordHashCommonBackendOwnedInitializeInner.reference draw frame physical).2 ∧ charge dataWidth draw frame state valid≤bound := by
  have first:=WordHashCommonBackendCPUInitializeSeed.correct_cost dataWidth draw state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have last:=WordHashCommonBackendCPUInitializeResult.correct_cost dataWidth frame (seeded dataWidth draw state valid) (WordHashCommonBackendCPUInitializeSeed.valid_after dataWidth draw state valid)
    middle input (WordHashCommonBackendOwnedInitializeSeed.reference draw physical) b c k o
  exact ⟨last.1,last.2.1,Nat.add_le_add first.2 last.2.2⟩

theorem valid_after (dataWidth : Nat) (draw : Word dataWidth) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth draw frame state valid).1 :=
  WordHashCommonBackendCPUInitializeResult.valid_after dataWidth frame (seeded dataWidth draw state valid) (WordHashCommonBackendCPUInitializeSeed.valid_after dataWidth draw state valid)

end DynamicLexBFS.WordHashCommonBackendCPUInitializeInner
