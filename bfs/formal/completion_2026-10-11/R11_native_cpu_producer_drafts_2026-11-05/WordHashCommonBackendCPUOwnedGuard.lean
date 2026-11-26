module
public import WordHashCommonBackendCPUWordRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedGuard
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashInteriorUnlinkCost (Source)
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

def run (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUPairGuard.run dataWidth left right comparison state

def charge (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUPairGuard.charge dataWidth left right comparison state

theorem correct_cost (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth left right comparison state).1 input physical ∧
      (run dataWidth left right comparison state).2=WordHashCommonBackendGuard.reference comparison
        (WordHashCommonBackendPairGuard.meaning left physical.core) (WordHashCommonBackendPairGuard.meaning right physical.core) ∧
      charge dataWidth left right comparison state≤117 := by
  obtain ⟨following,b,c,k,s,flag,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.pair_correct_cost dataWidth left right comparison state view physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ view following input physical physical.core control owned b c k s,flag,cost⟩

theorem valid_after (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth left right comparison state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth left right comparison state view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedGuard
