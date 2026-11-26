module
public import WordHashCommonBackendCPUPreparationCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationTest
open WordHashInteriorPreparation (Test)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def operands : Test→WordHashInteriorUnlinkCost.Source × WordHashInteriorUnlinkCost.Source × WordHashCommonPrimitive.Comparison
  | .full => (.register (.frame .current .count),.register (.frame .current .oldCapacity),.equal)
  | .smallDouble => (.register (.argument .start),.literal 4,.less)
  | .low => (.register (.frame .current .oldCapacity),.literal 8,.less)
  | .dense => (.literal 0,.literal 0,.equal)
  | .same => (.register (.argument .capacity),.register (.argument .start),.equal)
  | .positive => (.literal 0,.register (.argument .capacity),.less)
  | .exceeds => (.register (.parameter .bits),.register (.argument .capacity),.less)
  | .firstFree => (.register (.frame .current .firstReserved),.literal 0,.equal)
  | .secondFree => (.register (.frame .current .secondReserved),.literal 0,.equal)

def run (dataWidth : Nat) (condition : Test) (state : Live dataWidth) :=
  match condition with
  | .dense => WordHashCommonBackendCPUComputedGuard.run dataWidth false (.register (.frame .current .oldCapacity)) (.literal 4) (.frame .current .count) .less state
  | condition => WordHashCommonBackendCPUOwnedGuard.run dataWidth (operands condition).1 (operands condition).2.1 (operands condition).2.2 state

def charge (dataWidth : Nat) (condition : Test) (state : Live dataWidth) :=
  match condition with
  | .dense => WordHashCommonBackendCPUComputedGuard.charge dataWidth false (.register (.frame .current .oldCapacity)) (.literal 4) (.frame .current .count) .less state
  | condition => WordHashCommonBackendCPUOwnedGuard.charge dataWidth (operands condition).1 (operands condition).2.1 (operands condition).2.2 state

theorem correct_cost (dataWidth : Nat) (condition : Test) (state : Live dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth condition state).1 input physical ∧
      (run dataWidth condition state).2=WordHashPhysicalPreparation.test physical.core.store condition ∧ charge dataWidth condition state≤197 := by
  have paired:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth (operands condition).1 (operands condition).2.1 (operands condition).2.2 state view input physical bank control cache owned
  cases condition with
  | dense => exact WordHashCommonBackendCPUComputedGuard.correct_cost dataWidth false (.register (.frame .current .oldCapacity)) (.literal 4) (.frame .current .count) .less state view input physical bank control cache owned
  | full | smallDouble | low | same | positive | exceeds | firstFree | secondFree =>
    all_goals
      exact ⟨paired.1,paired.2.1,Nat.le_trans paired.2.2 (by decide)⟩

theorem valid_after (dataWidth : Nat) (condition : Test) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth condition state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth condition state view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUPreparationTest
