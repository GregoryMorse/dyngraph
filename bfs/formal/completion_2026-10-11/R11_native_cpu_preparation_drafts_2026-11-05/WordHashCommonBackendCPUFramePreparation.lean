module
public import WordHashCommonBackendCPUPreparationInner
public import WordHashCommonBackendOwnedPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFramePreparation
open WordHashLookupPacket (Word)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUPreparationInner.run WordHashCommonBackendCPUOptionStack.run

def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) := WordHashCommonBackendCPUCoreList.run dataWidth base saveCode save_supported state
def chosen (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUPreparationInner.run dataWidth limit supply (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)
def run (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOptionStack.run dataWidth base restoreCode restore_supported (chosen dataWidth base limit supply state valid)

def charge (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode save_supported state).2+
    WordHashCommonBackendCPUPreparationInner.charge dataWidth limit supply (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid)+
    WordHashCommonBackendCPUOptionStack.charge dataWidth base restoreCode restore_supported (chosen dataWidth base limit supply state valid)
def bound : Nat := 448*saveCode.length+WordHashCommonBackendCPUPreparationInner.bound+448*restoreCode.length

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit supply state valid).1 input (WordHashCommonBackendOwnedPreparation.reference base limit supply input physical).1 ∧
      (run dataWidth base limit supply state valid).2=(WordHashCommonBackendOwnedPreparation.reference base limit supply input physical).2 ∧ charge dataWidth base limit supply state valid≤bound := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode save_supported state view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=save.1
  have choose:=WordHashCommonBackendCPUPreparationInner.correct_cost dataWidth limit supply (saved dataWidth base state)
    (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid) first input (WordHashCommonBackendOwnedPreparation.saved base physical) b c k o hword
  obtain ⟨second,sb,sc,sk,so⟩:=choose.1
  have restore:=WordHashCommonBackendCPUOptionStack.correct_cost dataWidth base restoreCode restore_supported (chosen dataWidth base limit supply state valid)
    second input (WordHashCommonBackendOwnedPreparation.chosen base limit supply input physical).1 sb sc sk so
  exact ⟨restore.1,restore.2.1.trans choose.2.1,Nat.add_le_add (Nat.add_le_add save.2 choose.2.2) restore.2.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base limit supply state valid).1 :=
  WordHashCommonBackendCPUOptionStack.valid_after dataWidth base restoreCode restore_supported (chosen dataWidth base limit supply state valid)
    (WordHashCommonBackendCPUPreparationInner.valid_after dataWidth limit supply (saved dataWidth base state) (WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode save_supported state valid))

theorem stored_actual (dataWidth : Nat) (base limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base limit supply state valid).1.val.core.memory
      (WordHashPhysicalPreparation.prepare base.val limit input.frame supply physical.core).1 ∧
      (run dataWidth base limit supply state valid).2=(WordHashPhysicalPreparation.prepare base.val limit input.frame supply physical.core).2 := by
  have correct:=correct_cost dataWidth base limit supply state valid view input physical bank control cache owned hword
  obtain ⟨following,b,c,_,_⟩:=correct.1
  have same:=WordHashCommonBackendOwnedPreparation.reference_actual dataWidth base limit supply input physical hword
  have sameCore : (WordHashCommonBackendOwnedPreparation.reference base limit supply input physical).1.core=
      (WordHashPhysicalPreparation.prepare base.val limit input.frame supply physical.core).1 := congrArg Prod.fst same
  have sameOutput : (WordHashCommonBackendOwnedPreparation.reference base limit supply input physical).2=
      (WordHashPhysicalPreparation.prepare base.val limit input.frame supply physical.core).2 := congrArg Prod.snd same
  have actual:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [sameCore] at actual
  exact ⟨actual,correct.2.1.trans sameOutput⟩

end DynamicLexBFS.WordHashCommonBackendCPUFramePreparation
