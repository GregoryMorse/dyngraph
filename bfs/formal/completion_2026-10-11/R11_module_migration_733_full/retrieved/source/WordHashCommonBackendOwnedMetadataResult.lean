module
public import WordHashCommonBackendOwnedMetadataBody
public import WordHashCommonBackendOwnedCurrentFrameResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMetadataResult
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def run (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : State width) :
    (State width×Frame width)×Nat :=
  let changed:=WordHashCommonBackendOwnedMetadataBody.run width frame params lane state
  let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
  WordHashCommonBackendOwnedCurrentFrameResult.join changed read

def reference {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Frame width :=
  let changed:=WordHashCommonBackendOwnedMetadataBody.reference frame params lane physical
  (changed,(WordHashFlatABI.view changed.core.store).frame)

def bound : Nat := WordHashCommonBackendOwnedMetadataBody.bound+347

attribute [local irreducible] WordHashCommonBackendOwnedMetadataBody.run WordHashCommonBackendOwnedFrameRead.run

theorem run_fields (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : State width) :
    let changed:=WordHashCommonBackendOwnedMetadataBody.run width frame params lane state
    let read:=WordHashCommonBackendOwnedFrameRead.run width changed.1
    (run width frame params lane state).1=read.1 ∧ (run width frame params lane state).2=changed.2+read.2 :=
  WordHashCommonBackendOwnedCurrentFrameResult.join_fields
    (WordHashCommonBackendOwnedMetadataBody.run width frame params lane state)
    (WordHashCommonBackendOwnedFrameRead.run width (WordHashCommonBackendOwnedMetadataBody.run width frame params lane state).1)

theorem reference_actual (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : WordHashPhysicalControl.State width) :
    ((reference frame params lane physical).1.core,(reference frame params lane physical).2)=
      let actual:=WordHashPhysicalFrame.raw (WordHashCommonBackendOwnedMetadataInput.context params)
        (WordHashResidentLifecycle.metadataCode lane) frame physical.core
      (actual.core,actual.frame) := rfl

theorem run_correct_cost (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run width frame params lane state).1.1.current.control (reference frame params lane physical).1 ∧
    Cache width (run width frame params lane state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width frame params lane state).1.1 input ∧
    (run width frame params lane state).1.2=(reference frame params lane physical).2 ∧
    (run width frame params lane state).2≤bound := by
  have changed:=WordHashCommonBackendOwnedMetadataBody.run_correct_cost width frame params lane state input physical h cache owned
  have read:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width
    (WordHashCommonBackendOwnedMetadataBody.run width frame params lane state).1 input
    (WordHashCommonBackendOwnedMetadataBody.reference frame params lane physical) changed.1 changed.2.1 changed.2.2.1
  have fields:=run_fields width frame params lane state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact read.1
  · rw [fields.1];exact read.2.1
  · rw [fields.1];exact read.2.2.1
  · rw [fields.1];exact read.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add changed.2.2.2 read.2.2.2.2

theorem run_ready (width : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (ready : Ready width state) : Ready width (run width frame params lane state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width frame params lane state input physical h cache owned
  exact ⟨result.2.1,input,(reference frame params lane physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedMetadataResult
