module
public import WordHashCommonBackendCPUProtectedRestore
public import WordHashCommonBackendOwnedProtectedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProtectedCore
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
open WordHashCommonBackendOwnedProtectedCall (saveCode restoreCode savedPhysical calledPhysical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCoreList.run WordHashCommonBackendCPUCoreCall.run

def saved (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreList.run dataWidth base saveCode (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state

theorem saved_valid (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (saved dataWidth base state) :=
  WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base saveCode (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state valid

def called (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUCoreCall.run dataWidth base kind args (saved dataWidth base state) (saved_valid dataWidth base state valid) hword

def run (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  let result:=called dataWidth base kind args state valid hword
  (WordHashCommonBackendCPUCoreList.run dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations) result.1,result.2)

def charge (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base saveCode (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state).2+
    WordHashCommonBackendCPUCoreCall.charge dataWidth base kind args (saved dataWidth base state) (saved_valid dataWidth base state valid) hword+
    (WordHashCommonBackendCPUResume.listProfile dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations)
      (called dataWidth base kind args state valid hword).1).2

def bound (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  448*saveCode.length+WordHashCommonBackendCPUCoreCall.bound dataWidth base kind args (savedPhysical base physical)+448*restoreCode.length

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (run dataWidth base kind args state valid hword) (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical)
      (WordHashCommonBackendOwnedProtectedCall.outputInput base kind args physical) ∧ charge dataWidth base kind args state valid hword≤bound dataWidth base kind args physical := by
  have save:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base saveCode (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations)
    state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=save.1
  have call:=WordHashCommonBackendCPUCoreCall.correct_cost dataWidth base kind args (saved dataWidth base state) (saved_valid dataWidth base state valid) hword
    middle input (savedPhysical base physical) b c k o
  have restore:=WordHashCommonBackendCPUProtectedRestore.correct_cost dataWidth base (called dataWidth base kind args state valid hword)
    (calledPhysical base kind args physical) (WordHashCommonBackendOwnedProtectedCall.outputInput base kind args physical) call.1
  exact ⟨restore.1,Nat.add_le_add (Nat.add_le_add save.2 call.2) restore.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base kind args state valid hword).1 :=
  WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base restoreCode (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations)
    (called dataWidth base kind args state valid hword).1
    (WordHashCommonBackendCPUCoreCall.valid_after dataWidth base kind args (saved dataWidth base state) (saved_valid dataWidth base state valid) hword)

end DynamicLexBFS.WordHashCommonBackendCPUProtectedCore
