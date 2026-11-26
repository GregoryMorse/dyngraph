module
public import WordHashCommonBackendOwnedReturnInput
public import WordHashReturnFrameSource

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReturn
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def reference {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width :=
  WordHashCommonBackendOwnedIngress.reference WordHashCallerIngress.returnProgram
    (WordHashCommonBackendOwnedReturnInput.input oldInput physical) physical

def run (width : Nat) (state : State width) : State width×Nat :=
  let prepared:=WordHashCommonBackendOwnedReturnInput.prepare width state
  let returned:=WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.returnProgram prepared.1
  (returned.1,prepared.2+returned.2)

theorem run_correct_cost (width : Nat) (state : State width) (oldInput : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state oldInput) :
    Rep (run width state).1.current.control (reference oldInput physical) ∧
    Cache width (run width state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1 oldInput ∧ (run width state).2≤264 := by
  have prepared:=WordHashCommonBackendOwnedReturnInput.prepare_correct_cost width state oldInput physical h cache owned
  have returned:=WordHashCommonBackendOwnedIngress.run_correct_cost width WordHashCallerIngress.returnProgram
    (WordHashCommonBackendOwnedReturnInput.prepare width state).1 oldInput
    (WordHashCommonBackendOwnedReturnInput.input oldInput physical) physical
    prepared.1 prepared.2.1 prepared.2.2.1 prepared.2.2.2.1
  refine ⟨returned.1,returned.2.1,returned.2.2.1,?_⟩
  have first:=prepared.2.2.2.2
  have second:=returned.2.2.2.2
  rw [WordHashReturnFrameSource.return_length] at second
  change (WordHashCommonBackendOwnedReturnInput.prepare width state).2+
    (WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.returnProgram
      (WordHashCommonBackendOwnedReturnInput.prepare width state).1).2≤264
  omega

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1 := by
  obtain ⟨cache,oldInput,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state oldInput physical h cache owned
  exact ⟨result.2.1,oldInput,reference oldInput physical,result.1,result.2.2.1⟩

theorem reference_output {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) :
    (reference oldInput physical).core=
      WordHashPhysicalStep.output oldInput.limit oldInput.packet oldInput.value oldInput.frame physical.core := by
  have same:=WordHashReturnFrameSource.return_same_frame
    (WordHashCommonBackendOwnedReturnInput.input oldInput physical)
    (WordHashMaterializedSetup.source oldInput.limit oldInput.frame physical.core.store.heap oldInput.packet
      (WordHashLookupPacket.word width 0) oldInput.value (WordHashLookupPacket.word width 0)) rfl physical.core.store
  exact congrArg (fun store=>{physical.core with store:=store}) same

end DynamicLexBFS.WordHashCommonBackendOwnedReturn
