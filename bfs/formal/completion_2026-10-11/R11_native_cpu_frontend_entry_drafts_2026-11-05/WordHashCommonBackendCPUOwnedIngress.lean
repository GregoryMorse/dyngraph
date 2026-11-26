module
public import WordHashCommonBackendCPUOwnedArguments

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedIngress
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input Instruction)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUBankEntry (Incoming)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUIngress.after

theorem ready (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) (seen : Incoming dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth code) state.val) := by
  obtain ⟨args,observed⟩:=seen
  exact WordHashCommonBackendCPUIngress.ready_state dataWidth code state args observed

def run (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) (seen : Incoming dataWidth state) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth code) state.val,ready dataWidth code state seen⟩

def charge (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) : Nat := WordHashCommonBackendCPUIngress.charge dataWidth code state

theorem run_eq (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) (seen : Incoming dataWidth state)
    (args : Input dataWidth) (observed : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val args) :
    run dataWidth code state seen=WordHashCommonBackendCPUIngress.run dataWidth code state args observed := rfl

theorem correct_cost (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) (seen : Incoming dataWidth state)
    (view : State dataWidth) (saved args : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved)
    (observed : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val args) :
    Result dataWidth (run dataWidth code state seen) saved (WordHashCommonBackendOwnedIngress.reference code args physical) ∧
      charge dataWidth code state≤27*code.length := by
  have actual:=WordHashCommonBackendCPUIngress.correct_cost dataWidth code state args observed view physical.core bank control.1 cache
  rw [←run_eq dataWidth code state seen args observed] at actual
  have old:=WordHashCommonBackendOwnedIngress.run_correct_cost dataWidth code view saved args physical control cache owned
    (WordHashCommonBackendCPUIngress.input_from_memory dataWidth state.val view args bank observed)
  have same : WordHashCommonBackendCPUIngress.after dataWidth code view=(WordHashCommonBackendOwnedIngress.run dataWidth code view).1 := by
    unfold WordHashCommonBackendCPUIngress.after
    rfl
  rw [←same] at old
  exact ⟨⟨WordHashCommonBackendCPUIngress.after dataWidth code view,actual.1,old.1,actual.2.2.1,old.2.2.1⟩,actual.2.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (code : List Instruction) (state : Live dataWidth) (seen : Incoming dataWidth state)
    (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth code state seen) := by
  obtain ⟨view,bank,cache,saved,physical,control,owned⟩:=valid
  obtain ⟨args,observed⟩:=seen
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ saved _
    (correct_cost dataWidth code state ⟨args,observed⟩ view saved args physical bank control cache owned observed).1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedIngress
