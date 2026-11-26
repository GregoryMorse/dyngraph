module
public import WordHashCommonBackendCPUCandidateCode
public import WordHashCommonBackendOwnedCandidateGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCandidateGuard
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedGuard.run

def low (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPUOwnedGuard.run dataWidth (.literal 1) (.register (.argument .start)) .less state
def high (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPUOwnedGuard.run dataWidth (.register (.argument .start)) (.literal dataWidth) .less (low dataWidth state).1

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool := ((high dataWidth state).1,(low dataWidth state).2 && (high dataWidth state).2)

def charge (dataWidth : Nat) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedGuard.charge dataWidth (.literal 1) (.register (.argument .start)) .less state+
    WordHashCommonBackendCPUOwnedGuard.charge dataWidth (.register (.argument .start)) (.literal dataWidth) .less (low dataWidth state).1

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth state).1 input physical ∧ (run dataWidth state).2=WordHashInteriorCandidate.valid physical.core.store ∧ charge dataWidth state≤234 := by
  have first:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth (.literal 1) (.register (.argument .start)) .less state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have last:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth (.register (.argument .start)) (.literal dataWidth) .less (low dataWidth state).1 middle input physical b c k o
  refine ⟨last.1,?_,Nat.add_le_add first.2.2 last.2.2⟩
  exact WordHashCommonBackendOwnedCandidateGuard.flags_congr _ _ _ _ first.2.1 last.2.1

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state).1 :=
  WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.argument .start)) (.literal dataWidth) .less (low dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.literal 1) (.register (.argument .start)) .less state valid)

end DynamicLexBFS.WordHashCommonBackendCPUCandidateGuard
