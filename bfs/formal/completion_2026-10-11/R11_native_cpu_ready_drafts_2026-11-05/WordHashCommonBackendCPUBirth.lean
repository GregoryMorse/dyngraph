module
public import WordHashCommonBackendCPUBirthInner
public import WordHashCommonBackendCPUReturnStack
public import WordHashCommonBackendOwnedBirth

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBirth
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
attribute [local irreducible] WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUBirthInner.run WordHashCommonBackendCPUReturnStack.run
def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := WordHashCommonBackendCPUCoreList.run dataWidth base saveCode save_supported state
def selected (dataWidth : Nat) (base : Word dataWidth) (current next : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUBirthInner.run dataWidth current next (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)
def run (dataWidth : Nat) (base : Word dataWidth) (current : Frame dataWidth) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match prepared with
  | none => (state,none)
  | some next => WordHashCommonBackendCPUReturnStack.run dataWidth base restoreCode restore_supported (selected dataWidth base current next state valid)
def charge (dataWidth : Nat) (base : Word dataWidth) (current : Frame dataWidth) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match prepared with
  | none => 0
  | some next => (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
      WordHashCommonBackendCPUBirthInner.charge dataWidth current next (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)+
      WordHashCommonBackendCPUReturnStack.charge dataWidth base restoreCode restore_supported (selected dataWidth base current next state valid)
def bound : Nat := 448*saveCode.length+WordHashCommonBackendCPUBirthInner.bound+448*restoreCode.length


theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (current : Frame dataWidth) (prepared : Option (Frame dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base current prepared state valid).1 (input) (WordHashCommonBackendOwnedBirth.reference base current prepared physical).1 ∧
      (run dataWidth base current prepared state valid).2=(WordHashCommonBackendOwnedBirth.reference base current prepared physical).2 ∧ charge dataWidth base current prepared state valid≤bound := by
  cases prepared with
  | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.zero_le _⟩
  | some next =>
    have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode save_supported state view input physical bank control cache owned
    obtain ⟨first,b,c,k,o⟩:=save.1
    have choose:=WordHashCommonBackendCPUBirthInner.correct_cost dataWidth current next (saved dataWidth base state)
      (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) first input (WordHashCommonBackendOwnedPreparation.saved base physical) b c k o hword
    obtain ⟨second,sb,sc,sk,so⟩:=choose.1
    have restore:=WordHashCommonBackendCPUReturnStack.correct_cost dataWidth base restoreCode restore_supported (selected dataWidth base current next state valid)
      second input (WordHashCommonBackendOwnedBirth.chosen base current next physical).1 sb sc sk so
    exact ⟨restore.1,restore.2.1.trans choose.2.1,Nat.add_le_add (Nat.add_le_add save.2 choose.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (current : Frame dataWidth) (prepared : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base current prepared state valid).1 := by
  cases prepared with
  | none => exact valid
  | some next =>
    exact WordHashCommonBackendCPUReturnStack.valid_after dataWidth base restoreCode restore_supported (selected dataWidth base current next state valid)
      (WordHashCommonBackendCPUBirthInner.valid_after dataWidth current next (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid))

end DynamicLexBFS.WordHashCommonBackendCPUBirth
