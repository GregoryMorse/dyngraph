module
public import WordHashCommonBackendCPUFramePreparation
public import WordHashCommonBackendOwnedMetadataBody

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUMetadataPrepared
open WordHashLookupPacket (Word Packet)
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
  WordHashCommonROMNativeCall.allowance

open WordHashCommonBackendOwnedMetadataInput (plan callInput)
attribute [local irreducible] WordHashCommonBackendOwnedInput.profile
def run (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInputRuntime.run dataWidth (plan frame params) WordHashCommonBackendIngress.sources state valid
def charge (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) :=
  (WordHashCommonBackendCPUInputRuntime.profile dataWidth (plan frame params) WordHashCommonBackendIngress.sources state).2
theorem correct_cost (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth frame params state valid) input physical ∧
      WordHashCommonBackendCPUIngress.InputRep dataWidth (run dataWidth frame params state valid).val (callInput frame params input) ∧ charge dataWidth frame params state≤1392 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth (plan frame params) WordHashCommonBackendIngress.sources state view input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have specification:=WordHashCommonBackendOwnedMetadataInput.input_refines dataWidth frame params view input physical control cache owned
  exact ⟨⟨_,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,
    WordHashCommonBackendCPUIngress.input_to_memory dataWidth _ _ _ actual.1 specification.2.2.2.1,actual.2.2.2.2⟩
theorem incoming (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPUBankEntry.Incoming dataWidth (run dataWidth frame params state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact ⟨callInput frame params input,(correct_cost dataWidth frame params state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).2.1⟩
theorem valid_after (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth frame params state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth frame params state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUMetadataPrepared
