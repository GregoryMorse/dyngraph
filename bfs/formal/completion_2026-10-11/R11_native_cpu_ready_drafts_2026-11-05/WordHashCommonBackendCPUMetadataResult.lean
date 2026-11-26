module
public import WordHashCommonBackendCPUMetadataBody
public import WordHashCommonBackendOwnedMetadataResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUMetadataResult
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

attribute [local irreducible] WordHashCommonBackendCPUMetadataBody.run WordHashCommonBackendCPUFrameRead.run
def run (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUFrameRead.run dataWidth (WordHashCommonBackendCPUMetadataBody.run dataWidth frame params lane state valid)
    (WordHashCommonBackendCPUMetadataBody.valid_after dataWidth frame params lane state valid)
def charge (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUMetadataBody.charge dataWidth frame params lane state valid+
    WordHashCommonBackendCPUFrameRead.charge dataWidth (WordHashCommonBackendCPUMetadataBody.run dataWidth frame params lane state valid)
      (WordHashCommonBackendCPUMetadataBody.valid_after dataWidth frame params lane state valid)
def bound : Nat := WordHashCommonROMNativeCall.allowance+2560


theorem correct_cost (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth frame params lane state valid).1 (input) (WordHashCommonBackendOwnedMetadataResult.reference frame params lane physical).1 ∧
      (run dataWidth frame params lane state valid).2=(WordHashCommonBackendOwnedMetadataResult.reference frame params lane physical).2 ∧ charge dataWidth frame params lane state valid≤bound := by
  have changed:=WordHashCommonBackendCPUMetadataBody.correct_cost dataWidth frame params lane state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=changed.1
  have read:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth (WordHashCommonBackendCPUMetadataBody.run dataWidth frame params lane state valid)
    (WordHashCommonBackendCPUMetadataBody.valid_after dataWidth frame params lane state valid) middle input (WordHashCommonBackendOwnedMetadataBody.reference frame params lane physical) b c k o
  have scalar (a b allowance : Nat) (ha : a≤allowance+1960) (hb : b≤600) : a+b≤allowance+2560 := by as_aux_lemma => omega
  exact ⟨read.1,read.2.1,scalar _ _ _ changed.2 read.2.2⟩

theorem valid_after (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth frame params lane state valid).1 :=
  WordHashCommonBackendCPUFrameRead.valid_after dataWidth (WordHashCommonBackendCPUMetadataBody.run dataWidth frame params lane state valid)
    (WordHashCommonBackendCPUMetadataBody.valid_after dataWidth frame params lane state valid)

end DynamicLexBFS.WordHashCommonBackendCPUMetadataResult
