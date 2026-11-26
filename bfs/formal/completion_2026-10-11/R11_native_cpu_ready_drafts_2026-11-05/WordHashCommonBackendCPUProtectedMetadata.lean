module
public import WordHashCommonBackendCPUMetadataResult
public import WordHashCommonBackendCPUReturnStack
public import WordHashCommonBackendOwnedMetadata

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProtectedMetadata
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

open WordHashCommonBackendOwnedPreparation (saveCode restoreCode save_supported restore_supported)
attribute [local irreducible] WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUMetadataResult.run WordHashCommonBackendCPUReturnStack.run
def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := WordHashCommonBackendCPUCoreList.run dataWidth base saveCode save_supported state
def selected (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUMetadataResult.run dataWidth frame params lane (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)
def run (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReturnStack.run dataWidth base restoreCode restore_supported (selected dataWidth base frame params lane state valid)
def charge (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
    WordHashCommonBackendCPUMetadataResult.charge dataWidth frame params lane (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)+
    WordHashCommonBackendCPUReturnStack.charge dataWidth base restoreCode restore_supported (selected dataWidth base frame params lane state valid)
def bound : Nat := 448*saveCode.length+WordHashCommonBackendCPUMetadataResult.bound+448*restoreCode.length


theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base frame params lane state valid).1 (input) (WordHashCommonBackendOwnedMetadata.reference base frame params lane physical).1 ∧
      (run dataWidth base frame params lane state valid).2=(WordHashCommonBackendOwnedMetadata.reference base frame params lane physical).2 ∧ charge dataWidth base frame params lane state valid≤bound := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode save_supported state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=save.1
  have choose:=WordHashCommonBackendCPUMetadataResult.correct_cost dataWidth frame params lane (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) first input (WordHashCommonBackendOwnedPreparation.saved base physical) b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=choose.1
  have restore:=WordHashCommonBackendCPUReturnStack.correct_cost dataWidth base restoreCode restore_supported (selected dataWidth base frame params lane state valid)
    second input (WordHashCommonBackendOwnedMetadata.chosen base frame params lane physical).1 sb sc sk so
  exact ⟨restore.1,restore.2.1.trans choose.2.1,Nat.add_le_add (Nat.add_le_add save.2 choose.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (params : WordHashSeedMetadata.Params dataWidth) (lane : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base frame params lane state valid).1 :=
  WordHashCommonBackendCPUReturnStack.valid_after dataWidth base restoreCode restore_supported (selected dataWidth base frame params lane state valid)
    (WordHashCommonBackendCPUMetadataResult.valid_after dataWidth frame params lane (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid))

end DynamicLexBFS.WordHashCommonBackendCPUProtectedMetadata
