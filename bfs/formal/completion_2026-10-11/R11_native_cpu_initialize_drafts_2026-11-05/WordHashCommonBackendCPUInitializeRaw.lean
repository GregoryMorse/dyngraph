module
public import WordHashCommonBackendCPUInitializeInner
public import WordHashCommonBackendCPUReturnStack
public import WordHashCommonBackendOwnedInitializeRaw

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeRaw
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
open WordHashCommonBackendOwnedPreparation (saveCode restoreCode save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUInitializeInner.run WordHashCommonBackendCPUReturnStack.run

def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := WordHashCommonBackendCPUCoreList.run dataWidth base saveCode save_supported state

def selected (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializeInner.run dataWidth draw frame (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)

def run (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReturnStack.run dataWidth base restoreCode restore_supported (selected dataWidth base frame draw state valid)

def charge (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
    WordHashCommonBackendCPUInitializeInner.charge dataWidth draw frame (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)+
    WordHashCommonBackendCPUReturnStack.charge dataWidth base restoreCode restore_supported (selected dataWidth base frame draw state valid)

def bound : Nat := 448*saveCode.length+WordHashCommonBackendCPUInitializeInner.bound+448*restoreCode.length

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base frame draw state valid).1 input (WordHashCommonBackendOwnedInitializeRaw.reference base frame draw physical).1 ∧
      (run dataWidth base frame draw state valid).2=(WordHashCommonBackendOwnedInitializeRaw.reference base frame draw physical).2 ∧ charge dataWidth base frame draw state valid≤bound := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode save_supported state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=save.1
  have choose:=WordHashCommonBackendCPUInitializeInner.correct_cost dataWidth draw frame (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) first input (WordHashCommonBackendOwnedPreparation.saved base physical) b c k o hword
  obtain ⟨second,sb,sc,sk,so⟩:=choose.1
  have restore:=WordHashCommonBackendCPUReturnStack.correct_cost dataWidth base restoreCode restore_supported (selected dataWidth base frame draw state valid)
    second input (WordHashCommonBackendOwnedInitializeRaw.chosen base frame draw physical).1 sb sc sk so
  exact ⟨restore.1,restore.2.1.trans choose.2.1,Nat.add_le_add (Nat.add_le_add save.2 choose.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base frame draw state valid).1 :=
  WordHashCommonBackendCPUReturnStack.valid_after dataWidth base restoreCode restore_supported (selected dataWidth base frame draw state valid)
    (WordHashCommonBackendCPUInitializeInner.valid_after dataWidth draw frame (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid))

end DynamicLexBFS.WordHashCommonBackendCPUInitializeRaw
