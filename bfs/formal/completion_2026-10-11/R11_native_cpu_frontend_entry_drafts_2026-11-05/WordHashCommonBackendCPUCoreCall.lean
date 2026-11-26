module
public import WordHashCommonBackendCPUOwnedMarshal
public import WordHashCommonBackendOwnedCoreCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCoreCall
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedMarshal.run WordHashCommonBackendCPUCore.run

def staged (dataWidth : Nat) (args : Arguments dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedMarshal.run dataWidth args state valid

def run (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUCore.run dataWidth base kind (staged dataWidth args state valid) hword

def charge (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedMarshal.charge dataWidth args state valid+
    (WordHashCommonBackendCPUCore.profile dataWidth base kind (staged dataWidth args state valid) hword).2

def bound (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  3525+WordHashCommonBackendCPUCore.bound dataWidth base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Spec dataWidth (run dataWidth base kind args state valid hword) (WordHashCommonBackendOwnedCoreCall.reference base kind args physical)
      (WordHashCommonBackendOwnedCoreCall.outputInput base kind args physical) ∧ charge dataWidth base kind args state valid hword≤bound dataWidth base kind args physical := by
  have staging:=WordHashCommonBackendCPUOwnedMarshal.correct_cost dataWidth args state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,_⟩:=staging.1
  have called:=WordHashCommonBackendCPUCore.correct_cost dataWidth base kind (staged dataWidth args state valid) hword middle
    (WordHashCommonBackendOwnedMarshal.reference args physical).core b c.1 k
  exact ⟨called.1,Nat.add_le_add staging.2 called.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base kind args state valid hword).1 :=
  WordHashCommonBackendCPUCore.valid_after dataWidth base kind (staged dataWidth args state valid) hword

end DynamicLexBFS.WordHashCommonBackendCPUCoreCall
