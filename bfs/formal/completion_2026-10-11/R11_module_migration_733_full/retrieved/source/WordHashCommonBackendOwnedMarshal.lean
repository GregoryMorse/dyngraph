module
public import WordHashCommonBackendOwnedArguments
public import WordHashCommonBackendOwnedIngress

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMarshal
open WordHashCallerIngress (Input Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def run (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth) : State dataWidth×Nat :=
  let prepared:=WordHashCommonBackendOwnedArguments.prepare dataWidth args state
  let entered:=WordHashCommonBackendOwnedIngress.run dataWidth WordHashCallerIngress.program prepared.1
  (entered.1,prepared.2+entered.2)

def reference {dataWidth : Nat} (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedIngress.reference WordHashCallerIngress.program
    (WordHashCommonBackendOwnedArguments.input args physical.core.store.heap) physical

theorem run_correct_cost (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) :
    Rep (run dataWidth args state).1.current.control (reference args physical) ∧
    Cache dataWidth (run dataWidth args state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth args state).1 oldInput ∧ (run dataWidth args state).2≤648 := by
  have prepared:=WordHashCommonBackendOwnedArguments.prepare_correct_cost dataWidth args state oldInput physical h cache owned
  have entered:=WordHashCommonBackendOwnedIngress.run_correct_cost dataWidth WordHashCallerIngress.program
    (WordHashCommonBackendOwnedArguments.prepare dataWidth args state).1 oldInput
    (WordHashCommonBackendOwnedArguments.input args physical.core.store.heap) physical
    prepared.1 prepared.2.1 prepared.2.2.1 prepared.2.2.2.1
  refine ⟨entered.1,entered.2.1,entered.2.2.1,?_⟩
  have count:=Nat.add_le_add prepared.2.2.2.2 entered.2.2.2.2
  rw [WordHashCallerIngress.program_length] at count
  exact count

theorem run_ready (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth args state).1 := by
  obtain ⟨cache,oldInput,physical,h,owned⟩:=ready
  have result:=run_correct_cost dataWidth args state oldInput physical h cache owned
  exact ⟨result.2.1,oldInput,reference args physical,result.1,result.2.2.1⟩

theorem output_read (dataWidth : Nat) (args : Arguments dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (source : Source) :
    WordHashCallerIngress.read (WordHashCommonBackendIncomingBuild.input (reference args physical).core) source=
      WordHashCommonBackendOwnedArguments.read args source := by
  rw [WordHashCommonBackendIncomingBuild.read_input]
  change (WordHashCallerIngress.run (WordHashCommonBackendOwnedArguments.input args physical.core.store.heap)
    WordHashCallerIngress.program physical.core.store).registers (WordHashCommonBackendIncomingBuild.location source)=_
  rw [WordHashCallerIngress.program,WordHashCallerIngress.register_output,
    ite_eq_left (WordHashCallerLayout.locations_complete (WordHashCommonBackendIncomingBuild.location source))]
  cases source <;> rfl

end DynamicLexBFS.WordHashCommonBackendOwnedMarshal
