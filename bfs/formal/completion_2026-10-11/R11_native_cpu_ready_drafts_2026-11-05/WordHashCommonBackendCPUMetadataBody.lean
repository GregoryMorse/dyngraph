module
public import WordHashCommonBackendCPUMetadataPrepared

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUMetadataBody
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

open WordHashCommonBackendOwnedMetadataInput (callInput)
attribute [local irreducible] WordHashCommonBackendCPUMetadataPrepared.run WordHashCommonBackendCPUOwnedIngress.run WordHashCommonBackendCPURawCaller.run
def prepared (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUMetadataPrepared.run dataWidth frame params state valid
def entered (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth frame params state valid) (WordHashCommonBackendCPUMetadataPrepared.incoming dataWidth frame params state valid)
theorem entered_valid (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (entered dataWidth frame params state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth frame params state valid)
    (WordHashCommonBackendCPUMetadataPrepared.incoming dataWidth frame params state valid) (WordHashCommonBackendCPUMetadataPrepared.valid_after dataWidth frame params state valid)
def run (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPURawCaller.run dataWidth (.frameMetadata lane) (entered dataWidth frame params state valid)
def charge (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUMetadataPrepared.charge dataWidth frame params state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth frame params state valid)+
    WordHashCommonBackendCPURawCaller.charge dataWidth (.frameMetadata lane) (entered dataWidth frame params state valid)
theorem correct_cost (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth frame params lane state valid) input (WordHashCommonBackendOwnedMetadataBody.reference frame params lane physical) ∧ charge dataWidth frame params lane state valid≤WordHashCommonROMNativeCall.allowance+1960 := by
  have preparation:=WordHashCommonBackendCPUMetadataPrepared.correct_cost dataWidth frame params state valid view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=preparation.1
  have ingress:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth frame params state valid)
    (WordHashCommonBackendCPUMetadataPrepared.incoming dataWidth frame params state valid) first input (callInput frame params input) physical b c k o preparation.2.1
  obtain ⟨second,sb,sc,sk,so⟩:=ingress.1
  have called:=WordHashCommonBackendCPURawCaller.correct_cost dataWidth (.frameMetadata lane) (entered dataWidth frame params state valid) second input
    (WordHashCommonBackendOwnedIngress.reference WordHashInteriorFrame.loadCode (callInput frame params input) physical) sb sc sk so
  have same : WordHashCommonBackendOwnedRawCaller.reference (.frameMetadata lane)
      (WordHashCommonBackendOwnedIngress.reference WordHashInteriorFrame.loadCode (callInput frame params input) physical)=
      WordHashCommonBackendOwnedMetadataBody.reference frame params lane physical := by
    unfold WordHashCommonBackendOwnedRawCaller.reference WordHashCommonBackendOwnedIngress.reference WordHashCommonBackendOwnedMetadataBody.reference
    rw [WordHashCommonBackendOwnedMetadataInput.ingress_exact]
    rfl
  rw [same] at called
  have count:=ingress.2
  rw [WordHashCommonBackendOwnedFrameInput.load_code_length] at count
  have scalar (a b c allowance : Nat) (ha : a≤1392) (hb : b≤27*19) (hc : c≤allowance+55) : a+b+c≤allowance+1960 := by as_aux_lemma => omega
  exact ⟨called.1,scalar _ _ _ _ preparation.2.2 count called.2⟩
theorem valid_after (dataWidth : Nat) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth frame params lane state valid) :=
  WordHashCommonBackendCPURawCaller.valid_after dataWidth (.frameMetadata lane) (entered dataWidth frame params state valid) (entered_valid dataWidth frame params state valid)

end DynamicLexBFS.WordHashCommonBackendCPUMetadataBody
