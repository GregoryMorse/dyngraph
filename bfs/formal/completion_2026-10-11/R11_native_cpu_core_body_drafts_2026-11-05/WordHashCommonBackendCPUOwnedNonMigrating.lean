module
public import WordHashCommonBackendCPUOwnedCoreSpec
public import WordHashCommonBackendOwnedNonMigrating

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedNonMigrating
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedSinglePut.run dataWidth base state valid hword
  | .erase => WordHashCommonBackendCPUOwnedSingleErase.run dataWidth base state valid hword

def profile (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedSinglePut.profile dataWidth base state valid hword
  | .erase => WordHashCommonBackendCPUOwnedSingleErase.profile dataWidth base state valid hword

def bound (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  match edit with
  | .put => WordHashCommonBackendCPUOwnedSinglePut.bound dataWidth base input physical
  | .erase => WordHashCommonBackendCPUOwnedSingleErase.bound dataWidth base input physical

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (run dataWidth base edit state valid hword) (WordHashCommonBackendOwnedNonMigrating.reference base edit input physical)
      (WordHashCommonBackendOwnedNonMigrating.outputInput base edit input physical) ∧
      (profile dataWidth base edit state valid hword).2≤bound dataWidth base edit input physical := by
  cases edit with
  | put =>
    have actual:=WordHashCommonBackendCPUOwnedSinglePut.correct_cost dataWidth base state valid hword view input physical bank control cache owned
    exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ actual.1
      (WordHashCommonBackendOwnedSingleBindings.put_finish_core dataWidth base input physical)
      (WordHashCommonBackendOwnedSingleBindings.put_finish_frame dataWidth base input physical)
      (WordHashCommonBackendOwnedOutputHeap.put_heap dataWidth base input physical) actual.2.1,actual.2.2⟩
  | erase =>
    have actual:=WordHashCommonBackendCPUOwnedSingleErase.correct_cost dataWidth base state valid hword view input physical bank control cache owned
    exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.of_result dataWidth _ _ _ _ actual.1
      (WordHashCommonBackendOwnedSingleBindings.erase_finish_core dataWidth base input physical)
      (WordHashCommonBackendOwnedSingleBindings.erase_finish_frame dataWidth base input physical)
      (WordHashCommonBackendOwnedOutputHeap.erase_heap dataWidth base input physical) actual.2.1,actual.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base edit state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base edit state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUOwnedCoreSpec.valid dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedNonMigrating
