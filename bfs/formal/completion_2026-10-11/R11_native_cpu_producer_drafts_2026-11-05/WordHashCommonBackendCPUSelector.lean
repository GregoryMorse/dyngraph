module
public import WordHashCommonBackendCPUSelectorCode
public import WordHashCommonBackendOwnedSelector

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUSelector
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedSelector (saveCode restoreCode save_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUOwnedFrame.run
  WordHashCommonBackendCPUSelectorCode.run WordHashCommonBackendCPUOptionStack.run

def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := WordHashCommonBackendCPUCoreList.run dataWidth base saveCode save_supported state
def normalized (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOwnedFrame.run dataWidth .normalize (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)

theorem normalized_valid (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (normalized dataWidth base state valid) := WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize
      (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)

def selected (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUSelectorCode.run dataWidth (normalized dataWidth base state valid) (normalized_valid dataWidth base state valid)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Option (Word dataWidth) :=
  WordHashCommonBackendCPUOptionStack.run dataWidth base restoreCode restore_supported (selected dataWidth base state valid)

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
    (WordHashCommonBackendCPUOwnedFrame.profile dataWidth .normalize (saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)).2+
    WordHashCommonBackendCPUSelectorCode.charge dataWidth (normalized dataWidth base state valid) (normalized_valid dataWidth base state valid)+
    WordHashCommonBackendCPUOptionStack.charge dataWidth base restoreCode restore_supported (selected dataWidth base state valid)

def bound : Nat := 448*saveCode.length+(WordHashCommonROMNativeCall.allowance+1960)+WordHashCommonBackendCPUSelectorCode.bound+448*restoreCode.length

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base state valid).1 input (WordHashCommonBackendOwnedSelector.reference base input physical).1 ∧
      (run dataWidth base state valid).2=(WordHashCommonBackendOwnedSelector.reference base input physical).2 ∧ charge dataWidth base state valid≤bound := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode save_supported state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=save.1
  have normalize:=WordHashCommonBackendCPUOwnedFrame.correct_cost dataWidth .normalize (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) first input
    (WordHashCommonBackendOwnedSelector.saved base physical) b c k o
  obtain ⟨second,sb,sc,sk,so⟩:=normalize.1
  have choose:=WordHashCommonBackendCPUSelectorCode.correct_cost dataWidth (normalized dataWidth base state valid) (normalized_valid dataWidth base state valid)
    second input (WordHashCommonBackendOwnedSelector.normalized base input physical) sb sc sk so hword
  obtain ⟨third,tb,tc,tk,to⟩:=choose.1
  have restore:=WordHashCommonBackendCPUOptionStack.correct_cost dataWidth base restoreCode restore_supported (selected dataWidth base state valid)
    third input (WordHashCommonBackendOwnedSelector.selected base input physical).1 tb tc tk to
  exact ⟨restore.1,restore.2.1.trans choose.2.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add save.2 normalize.2) choose.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base state valid).1 :=
  WordHashCommonBackendCPUOptionStack.valid_after dataWidth base restoreCode restore_supported (selected dataWidth base state valid)
    (WordHashCommonBackendCPUSelectorCode.valid_after dataWidth (normalized dataWidth base state valid) (normalized_valid dataWidth base state valid))

end DynamicLexBFS.WordHashCommonBackendCPUSelector
