module
public import WordHashCommonBackendOwnedInitializeBody
public import WordHashCommonBackendOwnedCurrentFrameResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeResult
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def run (width : Nat) (frame : Frame width) (state : State width) :
    (State width×Frame width)×Nat :=
  let changed:=WordHashCommonBackendOwnedInitializeBody.run width frame state
  let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
  WordHashCommonBackendOwnedCurrentFrameResult.join changed read

def reference {width : Nat} (frame : Frame width)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Frame width :=
  let changed:=WordHashCommonBackendOwnedInitializeBody.reference frame physical
  (changed,(WordHashFlatABI.view changed.core.store).frame)

def bound : Nat := WordHashCommonBackendOwnedInitializeBody.bound+347

attribute [local irreducible] WordHashCommonBackendOwnedInitializeBody.run WordHashCommonBackendOwnedFrameRead.run

theorem run_fields (width : Nat) (frame : Frame width) (state : State width) :
    let changed:=WordHashCommonBackendOwnedInitializeBody.run width frame state
    let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
    (run width frame state).1=read.1 ∧ (run width frame state).2=changed.2+read.2 :=
  WordHashCommonBackendOwnedCurrentFrameResult.join_fields
    (WordHashCommonBackendOwnedInitializeBody.run width frame state)
    (WordHashCommonBackendOwnedFrameRead.run width (WordHashCommonBackendOwnedInitializeBody.run width frame state).1)

theorem reference_actual (width : Nat) (frame : Frame width)
    (physical : WordHashPhysicalControl.State width) :
    ((reference frame physical).1.core,(reference frame physical).2)=
      let actual:=WordHashPhysicalFrame.raw (WordHashCommonBackendOwnedInitializeInput.context physical)
        WordHashResidentLifecycle.initializeCode frame physical.core
      (actual.core,actual.frame) := rfl

theorem run_correct_cost (width : Nat) (frame : Frame width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run width frame state).1.1.current.control (reference frame physical).1 ∧
    Cache width (run width frame state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width frame state).1.1 input ∧
    (run width frame state).1.2=(reference frame physical).2 ∧
    (run width frame state).2≤bound := by
  have changed:=WordHashCommonBackendOwnedInitializeBody.run_correct_cost width frame state input physical h cache owned
  have read:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width
    (WordHashCommonBackendOwnedInitializeBody.run width frame state).1 input
    (WordHashCommonBackendOwnedInitializeBody.reference frame physical) changed.1 changed.2.1 changed.2.2.1
  have fields:=run_fields width frame state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact read.1
  · rw [fields.1];exact read.2.1
  · rw [fields.1];exact read.2.2.1
  · rw [fields.1];exact read.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add changed.2.2.2 read.2.2.2.2

theorem run_ready (width : Nat) (frame : Frame width)
    (state : State width) (ready : Ready width state) : Ready width (run width frame state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width frame state input physical h cache owned
  exact ⟨result.2.1,input,(reference frame physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedInitializeResult
