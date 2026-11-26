module
public import WordHashCommonBackendOwnedInitializeInput
public import WordHashCommonBackendOwnedRawCaller
public import WordHashCommonBackendOwnedIngress
public import WordHashPhysicalFinishFrame
public import WordHashReturnFrameSource

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeReturn
open WordHashLookupPacket (Word word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def outputReference {width : Nat} (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedIngress.reference WordHashCallerIngress.returnProgram
    (WordHashCommonBackendOwnedInitializeInput.callInput frame input physical) physical

def reference {width : Nat} (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedRawCaller.reference .returnOutput (outputReference frame input physical)

def outputInput {width : Nat} (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendIncomingBuild.input (reference frame input physical).core

def run (width : Nat) (frame : Frame width) (state : State width) : State width×Nat :=
  let prepared:=WordHashCommonBackendOwnedInput.produce width (WordHashCommonBackendOwnedInitializeInput.plan frame) state
  let returned:=WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.returnProgram prepared.1
  let called:=WordHashCommonBackendOwnedRawCaller.captured width .returnOutput returned.1
  (called.1,prepared.2+returned.2+called.2)

def bound : Nat := 467+WordHashCommonROMNativeCall.allowance

attribute [local irreducible] WordHashCommonBackendOwnedInput.produce WordHashCommonBackendOwnedIngress.run
  WordHashCommonBackendOwnedRawCaller.captured

theorem run_fields (width : Nat) (frame : Frame width) (state : State width) :
    let prepared:=WordHashCommonBackendOwnedInput.produce width (WordHashCommonBackendOwnedInitializeInput.plan frame) state
    let returned:=WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.returnProgram prepared.1
    let called:=WordHashCommonBackendOwnedRawCaller.captured width .returnOutput returned.1
    (run width frame state).1=called.1 ∧ (run width frame state).2=prepared.2+returned.2+called.2 := by
  rw [run]
  exact ⟨rfl,rfl⟩

theorem reference_output (width : Nat) (frame : Frame width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    (reference frame input physical).core=WordHashPhysicalCaller.raw WordHashCallerIR.returnCode
      (WordHashPhysicalStep.output input.limit input.packet input.value frame physical.core) := by
  have same:=WordHashReturnFrameSource.return_same_frame
    (WordHashCommonBackendOwnedInitializeInput.callInput frame input physical)
    (WordHashMaterializedSetup.source input.limit frame physical.core.store.heap input.packet
      (word width 0) input.value (word width 0)) rfl physical.core.store
  exact congrArg (fun store : WordHashFlatCaller.Store width=>
    WordHashPhysicalCaller.raw WordHashCallerIR.returnCode ({physical.core with store:=store} : WordHashPhysicalStack.State width)) same

theorem run_correct_cost (width : Nat) (frame : Frame width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width frame state).1.current.control (reference frame input physical) ∧
    Cache width (run width frame state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width frame state).1 (outputInput frame input physical) ∧ (run width frame state).2≤bound := by
  have prepared:=WordHashCommonBackendOwnedInitializeInput.input_refines width frame state input physical h cache owned
  have returned:=WordHashCommonBackendOwnedIngress.run_correct_cost width WordHashCallerIngress.returnProgram
    (WordHashCommonBackendOwnedInput.produce width (WordHashCommonBackendOwnedInitializeInput.plan frame) state).1 input
    (WordHashCommonBackendOwnedInitializeInput.callInput frame input physical) physical
    prepared.1 prepared.2.1 prepared.2.2.1 prepared.2.2.2.1
  have called:=WordHashCommonBackendOwnedRawCaller.captured_correct_cost width .returnOutput
    (WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.returnProgram
      (WordHashCommonBackendOwnedInput.produce width (WordHashCommonBackendOwnedInitializeInput.plan frame) state).1).1
    input (outputReference frame input physical) returned.1 returned.2.1 returned.2.2.1
  have fields:=run_fields width frame state
  refine ⟨?_,?_,?_,?_⟩
  · rw [fields.1];exact called.1
  · rw [fields.1];exact called.2.1
  · rw [fields.1];exact called.2.2.1
  · rw [fields.2]
    have first:=prepared.2.2.2.2
    have middle:=returned.2.2.2.2
    rw [WordHashReturnFrameSource.return_length] at middle
    have last:=called.2.2.2
    unfold bound
    omega

theorem run_ready (width : Nat) (frame : Frame width) (state : State width) (ready : Ready width state) :
    Ready width (run width frame state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width frame state input physical h cache owned
  exact ⟨result.2.1,outputInput frame input physical,reference frame input physical,result.1,result.2.2.1⟩
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeReturn
