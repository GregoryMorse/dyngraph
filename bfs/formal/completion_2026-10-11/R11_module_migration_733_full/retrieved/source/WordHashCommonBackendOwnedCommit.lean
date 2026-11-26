module
public import WordHashCommonBackendOwnedReturn
public import WordHashCommonBackendOwnedRawCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCommit
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def reference {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width :=
  WordHashCommonBackendOwnedRawCaller.reference .commit (WordHashCommonBackendOwnedReturn.reference oldInput physical)

def outputInput {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) : Input width :=
  WordHashCommonBackendIncomingBuild.input (reference oldInput physical).core

def run (width : Nat) (state : State width) : State width×Nat :=
  let returned:=WordHashCommonBackendOwnedReturn.run width state
  let committed:=WordHashCommonBackendOwnedRawCaller.captured width .commit returned.1
  (committed.1,returned.2+committed.2)

theorem run_correct_cost (width : Nat) (state : State width) (oldInput : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state oldInput) :
    Rep (run width state).1.current.control (reference oldInput physical) ∧
    Cache width (run width state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1 (outputInput oldInput physical) ∧
    (run width state).2≤467+WordHashCommonROMNativeCall.allowance := by
  have returned:=WordHashCommonBackendOwnedReturn.run_correct_cost width state oldInput physical h cache owned
  have committed:=WordHashCommonBackendOwnedRawCaller.captured_correct_cost width .commit
    (WordHashCommonBackendOwnedReturn.run width state).1 oldInput
    (WordHashCommonBackendOwnedReturn.reference oldInput physical) returned.1 returned.2.1 returned.2.2.1
  refine ⟨committed.1,committed.2.1,committed.2.2.1,?_⟩
  have first:=returned.2.2.2
  have second:=committed.2.2.2
  change (WordHashCommonBackendOwnedReturn.run width state).2+
    (WordHashCommonBackendOwnedRawCaller.captured width .commit
      (WordHashCommonBackendOwnedReturn.run width state).1).2≤467+WordHashCommonROMNativeCall.allowance
  omega

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1 := by
  obtain ⟨cache,oldInput,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state oldInput physical h cache owned
  exact ⟨result.2.1,outputInput oldInput physical,reference oldInput physical,result.1,result.2.2.1⟩

theorem reference_finish {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) :
    (reference oldInput physical).core=
      WordHashPhysicalStep.finish oldInput.limit oldInput.packet oldInput.value oldInput.frame physical.core := by
  exact congrArg (WordHashPhysicalCaller.raw WordHashCallerIR.commitCode)
    (WordHashCommonBackendOwnedReturn.reference_output oldInput physical)

theorem reference_heap {width : Nat} (oldInput : Input width) (physical : WordHashPhysicalControl.State width) :
    (reference oldInput physical).core.store.heap=physical.core.store.heap := by
  rw [reference_finish]
  exact WordHashPhysicalStep.finish_retains_ram oldInput.limit oldInput.packet oldInput.value oldInput.frame physical.core

theorem run_core_correct_cost (width : Nat) (state : State width) (ready : Ready width state)
    (oldInput : Input width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashCommonBackendCore.CoreRep width state.current.control.bank.bank.backend physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state oldInput) :
    let finished:=WordHashPhysicalStep.finish oldInput.limit oldInput.packet oldInput.value oldInput.frame physical
    WordHashCommonBackendCore.CoreRep width (run width state).1.current.control.bank.bank.backend finished ∧
    Cache width (run width state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1 (WordHashCommonBackendIncomingBuild.input finished) ∧
    (run width state).2≤467+WordHashCommonROMNativeCall.allowance := by
  obtain ⟨_,_,witness,represented,_⟩:=ready
  let model : WordHashPhysicalControl.State width:={witness with core:=physical}
  have controls : Rep state.current.control model := by
    refine ⟨h,?_⟩
    intro counter
    cases counter <;> exact represented.2 _
  have result:=run_correct_cost width state oldInput model controls cache owned
  have finished:=reference_finish oldInput model
  have core:=result.1.1
  rw [finished] at core
  have copied:=result.2.2.1
  change OwnedRep (run width state).1
    (WordHashCommonBackendIncomingBuild.input (reference oldInput model).core) at copied
  rw [finished] at copied
  exact ⟨core,result.2.1,copied,result.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCommit
