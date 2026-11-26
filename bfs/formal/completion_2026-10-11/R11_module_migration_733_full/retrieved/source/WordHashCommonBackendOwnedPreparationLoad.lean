module
public import WordHashCommonBackendOwnedPreparationCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationLoad
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def code : List WordHashInteriorPreparation.Instruction := [.destination,.requested,.limit]

theorem code_length : code.length=3 := rfl

def reference {width : Nat} (destination requested limit : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedPreparationCode.reference destination requested limit code physical

theorem reference_actual (width : Nat) (destination requested limit : Word width) (physical : WordHashPhysicalControl.State width) :
    (reference destination requested limit physical).core=
      WordHashPhysicalPreparation.loadInputs destination requested limit physical.core := rfl

def run (width : Nat) (destination requested limit : Word width) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedPreparationCode.run width destination requested limit code state

theorem run_correct_cost (width : Nat) (destination requested limit : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width destination requested limit state).1.current.control (reference destination requested limit physical) ∧
    Cache width (run width destination requested limit state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width destination requested limit state).1 input ∧ (run width destination requested limit state).2≤72 := by
  have result:=WordHashCommonBackendOwnedPreparationCode.run_correct_cost width destination requested limit code
    state input physical h cache owned hword
  have count : 24*code.length=72 := by decide
  rw [count] at result
  exact result

theorem run_ready (width : Nat) (destination requested limit : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width destination requested limit state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width destination requested limit state input physical h cache owned hword
  exact ⟨result.2.1,input,reference destination requested limit physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationLoad
