module
public import WordHashCommonBackendCPUOwnedTransferAfterLoad
public import WordHashCommonBackendOwnedTransfer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedTransfer
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUOwnedTransferAfterLoad.run dataWidth base (WordHashCommonBackendCPUOwnedTransferLoad.run dataWidth state valid)
    (WordHashCommonBackendCPUOwnedTransferLoad.valid_after dataWidth state valid) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedTransferLoad.profile dataWidth state valid).2+
    (WordHashCommonBackendCPUOwnedTransferAfterLoad.profile dataWidth base (WordHashCommonBackendCPUOwnedTransferLoad.run dataWidth state valid)
      (WordHashCommonBackendCPUOwnedTransferLoad.valid_after dataWidth state valid) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (6*WordHashCommonROMNativeCall.allowance+7380)+WordHashCommonBackendCPUOwnedTransferAfterLoad.bound dataWidth base input
    (WordHashCommonBackendOwnedTransfer.loadedReference base input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedTransfer.outputInput base input physical)
      (WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashPhysicalControl.transfer base.val input.limit input.frame input.packet physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have loaded:=WordHashCommonBackendCPUOwnedTransferLoad.correct_cost dataWidth base state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=loaded.1
  have finished:=WordHashCommonBackendCPUOwnedTransferAfterLoad.correct_cost dataWidth base (WordHashCommonBackendCPUOwnedTransferLoad.run dataWidth state valid)
    (WordHashCommonBackendCPUOwnedTransferLoad.valid_after dataWidth state valid) hword middle input
    (WordHashCommonBackendOwnedTransfer.loadedReference base input physical) b c k o
  change Result dataWidth _ _ (WordHashCommonBackendOwnedTransfer.reference base input physical).state ∧
    _=(WordHashCommonBackendOwnedTransfer.reference base input physical).accepted ∧ _ at finished
  rw [WordHashCommonBackendOwnedTransfer.reference_exact] at finished
  exact ⟨finished.1,finished.2.1,Nat.add_le_add loaded.2 finished.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedTransfer
