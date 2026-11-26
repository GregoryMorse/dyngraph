module
public import WordHashCommonBackendCPUCandidateCode
public import WordHashCommonBackendOwnedInitializeSeed

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeSeed
open WordHashLookupPacket (Word word)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCandidateCode.run

def run (dataWidth : Nat) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateCode.run dataWidth (word dataWidth 2) draw WordHashInteriorInitialize.seedCode state valid

def charge (dataWidth : Nat) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCandidateCode.charge dataWidth (word dataWidth 2) draw WordHashInteriorInitialize.seedCode state valid

def bound : Nat := 192*WordHashInteriorInitialize.seedCode.length

theorem correct_cost (dataWidth : Nat) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth draw state valid) input (WordHashCommonBackendOwnedInitializeSeed.reference draw physical) ∧ charge dataWidth draw state valid≤bound :=
  WordHashCommonBackendCPUCandidateCode.correct_cost dataWidth (word dataWidth 2) draw WordHashInteriorInitialize.seedCode state valid view input physical bank control cache owned hword

theorem valid_after (dataWidth : Nat) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth draw state valid) :=
  WordHashCommonBackendCPUCandidateCode.valid_after dataWidth (word dataWidth 2) draw WordHashInteriorInitialize.seedCode state valid

end DynamicLexBFS.WordHashCommonBackendCPUInitializeSeed
