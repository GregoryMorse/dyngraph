module
public import WordHashCommonBackendCPUCommitResult
public import WordHashCommonBackendOwnedProtectedFinish

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProtectedFinish
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUProtectedCore.run WordHashCommonBackendCPUOwnedCommit.run

def called (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUProtectedCore.run dataWidth base kind args state valid hword

def run (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  (WordHashCommonBackendCPUOwnedCommit.run dataWidth (called dataWidth base kind args state valid hword).1
    (WordHashCommonBackendCPUProtectedCore.valid_after dataWidth base kind args state valid hword),(called dataWidth base kind args state valid hword).2)

def charge (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  WordHashCommonBackendCPUProtectedCore.charge dataWidth base kind args state valid hword+
    WordHashCommonBackendCPUOwnedCommit.charge dataWidth (called dataWidth base kind args state valid hword).1
      (WordHashCommonBackendCPUProtectedCore.valid_after dataWidth base kind args state valid hword)

def bound (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUProtectedCore.bound dataWidth base kind args physical+(WordHashCommonROMNativeCall.allowance+3476)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (run dataWidth base kind args state valid hword) (WordHashCommonBackendOwnedProtectedFinish.reference base kind args physical)
      (WordHashCommonBackendOwnedProtectedFinish.outputInput base kind args physical) ∧ charge dataWidth base kind args state valid hword≤bound dataWidth base kind args physical := by
  have call:=WordHashCommonBackendCPUProtectedCore.correct_cost dataWidth base kind args state valid hword view input physical bank control cache owned
  have finish:=WordHashCommonBackendCPUCommitResult.correct_cost dataWidth (called dataWidth base kind args state valid hword)
    (WordHashCommonBackendCPUProtectedCore.valid_after dataWidth base kind args state valid hword)
    (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical)
    (WordHashCommonBackendOwnedProtectedCall.outputInput base kind args physical) call.1
  exact ⟨finish.1,Nat.add_le_add call.2 finish.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base kind args state valid hword).1 :=
  WordHashCommonBackendCPUOwnedCommit.valid_after dataWidth (called dataWidth base kind args state valid hword).1
    (WordHashCommonBackendCPUProtectedCore.valid_after dataWidth base kind args state valid hword)

end DynamicLexBFS.WordHashCommonBackendCPUProtectedFinish
