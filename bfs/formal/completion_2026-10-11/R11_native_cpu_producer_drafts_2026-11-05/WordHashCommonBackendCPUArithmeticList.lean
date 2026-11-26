module
public import WordHashCommonBackendCPUDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUArithmeticList
open WordHashCommonBackendRegisterArithmetic (Op)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedArithmetic.run

def run (dataWidth : Nat) : List Op→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth
  | [],state,_ => state
  | op::rest,state,valid => run dataWidth rest (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)

def charge (dataWidth : Nat) : List Op→(state : Live dataWidth)→Valid dataWidth state→Nat
  | [],_,_ => 0
  | op::rest,state,valid => WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op state+
    charge dataWidth rest (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)

theorem correct_cost (dataWidth : Nat) (code : List Op) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth code state valid) input (WordHashCommonBackendOwnedArithmetic.referenceList code physical) ∧ charge dataWidth code state valid≤192*code.length := by
  induction code generalizing state view physical with
  | nil => exact ⟨⟨view,bank,control,cache,owned⟩,Nat.le_refl 0⟩
  | cons op rest ih =>
    have first:=WordHashCommonBackendCPUOwnedArithmetic.correct_cost dataWidth op state valid view input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=first.1
    have tail:=ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid) middle
      (WordHashCommonBackendOwnedArithmetic.reference op physical) b c k o
    refine ⟨tail.1,?_⟩
    have scalar (a b n : Nat) (ha : a≤192) (hb : b≤192*n) : a+b≤192*(n+1) := by as_aux_lemma => omega
    exact scalar _ _ _ first.2 tail.2

theorem valid_after (dataWidth : Nat) (code : List Op) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth code state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _
    (correct_cost dataWidth code state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUArithmeticList
