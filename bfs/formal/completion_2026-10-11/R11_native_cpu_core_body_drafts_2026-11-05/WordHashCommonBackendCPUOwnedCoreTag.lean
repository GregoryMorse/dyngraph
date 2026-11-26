module
public import WordHashCommonBackendCPUOwnedNonMigrating
public import WordHashCommonBackendOwnedCoreTag

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreTag
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUPairGuard.run dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state

def charge (dataWidth : Nat) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input)
    (current : WordHashCommonBackendOwnedCoreTag.Current input physical.core) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth state).1 input physical ∧ (run dataWidth state).2=WordHashCommonBackendOwnedCoreTag.reference input ∧ charge dataWidth state≤117 := by
  obtain ⟨following,b,c,k,s,flag,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.pair_correct_cost dataWidth
    (.register (.frame .current .tag)) (.literal 1) .equal state view physical.core bank control.1 cache
  rw [WordHashCommonBackendOwnedCoreTag.reference_flag dataWidth input physical.core current hword] at flag
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth state).1 view following input physical physical.core control owned b c k s
  exact ⟨result,flag,cost⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  obtain ⟨following,b,c,k,s,_,_⟩:=WordHashCommonBackendCPUPutMutationFrame.pair_correct_cost dataWidth
    (.register (.frame .current .tag)) (.literal 1) .equal state view physical.core bank control.1 cache
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth state).1 view following input physical physical.core control owned b c k s)

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreTag
