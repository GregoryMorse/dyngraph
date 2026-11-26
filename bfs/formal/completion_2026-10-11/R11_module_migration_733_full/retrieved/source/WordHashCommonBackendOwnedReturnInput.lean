module
public import WordHashCommonBackendOwnedIngress
public import WordHashCommonBackendIncomingBuild

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReturnInput
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def plan : Source→WordHashCommonBackendOwnedInput.Operand
  | .frame field => .stored (.frame field)
  | source => .current (.register (WordHashCommonBackendIncomingBuild.location source))

def input {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) : Input width :=
  {WordHashCommonBackendIncomingBuild.input physical.core with frame:=oldInput.frame}

theorem plan_meaning (width : Nat) (oldInput : Input width) (physical : WordHashPhysicalControl.State width)
    (source : Source) :
    WordHashCommonBackendOwnedInput.meaning (plan source) oldInput physical=
      WordHashCallerIngress.read (input oldInput physical) source := by
  cases source with
  | frame field => rfl
  | packet field => exact (WordHashCommonBackendIncomingBuild.read_input physical.core (.packet field)).symm
  | argument field => cases field <;> rfl

def prepare (width : Nat) (state : State width) : State width×Nat :=
  WordHashCommonBackendOwnedInput.produce width plan state

theorem prepare_correct_cost (width : Nat) (state : State width) (oldInput : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state oldInput) :
    Rep (prepare width state).1.current.control physical ∧
    Cache width (prepare width state).1.current.control.bank.bank.backend ∧
    OwnedRep (prepare width state).1 oldInput ∧
    WordHashCommonBackendIngress.InputRep (prepare width state).1.current.control.bank.bank (input oldInput physical) ∧
    (prepare width state).2≤174 := by
  have result:=WordHashCommonBackendOwnedInput.initialized_values width plan state oldInput physical h cache owned
  refine ⟨result.1,result.2.1,result.2.2.1,?_,result.2.2.2.2⟩
  intro source
  exact (result.2.2.2.1 source).trans
    (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout width WordHashCommonROMLayout.budget))
      (plan_meaning width oldInput physical source))

end DynamicLexBFS.WordHashCommonBackendOwnedReturnInput
