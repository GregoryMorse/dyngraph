module
public import WordHashCommonBackendCPUArithmeticCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedArithmetic
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendCPUArithmeticCode (program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendOwnedArithmetic.run

def raw (dataWidth : Nat) (op : Op) (state : Live dataWidth) := WordHashCommonBackendCPUTargetRuntime.run (program dataWidth op) state.val

def profile (dataWidth : Nat) (op : Op) (state : Live dataWidth) := WordHashCommonBackendCPUTarget.execute (program dataWidth op) state.val

theorem profile_correct_cost (dataWidth : Nat) (op : Op) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    let following:=(WordHashCommonBackendOwnedArithmetic.run dataWidth op view).1
    Rep dataWidth (profile dataWidth op state).1.core.memory following ∧
      WordHashCommonBackendControlState.Rep following.current.control (WordHashCommonBackendOwnedArithmetic.reference op physical) ∧
      Cache dataWidth (backend dataWidth following) ∧ OwnedRep following input ∧ (profile dataWidth op state).2≤192 := by
  have actual:=WordHashCommonBackendCPUArithmeticCode.correct_cost dataWidth op state.val view physical.core bank control.1 cache
  have specification:=WordHashCommonBackendOwnedArithmetic.run_correct_cost dataWidth op view input physical control cache owned
  exact ⟨actual.1,specification.1,specification.2.1,specification.2.2.1,actual.2⟩

theorem erasure (dataWidth : Nat) (op : Op) (state : Live dataWidth) : (profile dataWidth op state).1=raw dataWidth op state :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem ready (dataWidth : Nat) (op : Op) (state : Live dataWidth) (valid : Valid dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth op state) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=profile_correct_cost dataWidth op state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨(WordHashCommonBackendOwnedArithmetic.run dataWidth op view).1,_,actual.1,actual.2.1.1,actual.2.2.1⟩

def run (dataWidth : Nat) (op : Op) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth := ⟨raw dataWidth op state,ready dataWidth op state valid⟩

def charge (dataWidth : Nat) (op : Op) (state : Live dataWidth) : Nat := (profile dataWidth op state).2

theorem correct_cost (dataWidth : Nat) (op : Op) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth op state valid) input (WordHashCommonBackendOwnedArithmetic.reference op physical) ∧ charge dataWidth op state≤192 := by
  have actual:=profile_correct_cost dataWidth op state view input physical bank control cache owned
  rw [erasure] at actual
  exact ⟨⟨(WordHashCommonBackendOwnedArithmetic.run dataWidth op view).1,actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1⟩,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (op : Op) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth op state valid) := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _
    (correct_cost dataWidth op state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedArithmetic
