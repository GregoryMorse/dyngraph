module
public import WordHashCommonBackendOwnedMetadataResult
public import WordHashCommonBackendOwnedPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedMetadata
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedPreparation (saveCode restoreCode save_supported restore_supported saved join)

def chosen {width : Nat} (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedMetadataResult.reference frame params lane (saved base physical)

def reference {width : Nat} (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Frame width :=
  let result:=chosen base frame params lane physical
  (WordHashCommonBackendOwnedStack.reference base restoreCode result.1,result.2)

def run (width : Nat) (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) : (State width×Frame width)×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let selected:=WordHashCommonBackendOwnedMetadataResult.run width frame params lane saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  join saved selected restored

def bound : Nat := 56*saveCode.length+WordHashCommonBackendOwnedMetadataResult.bound+56*restoreCode.length

attribute [local irreducible] WordHashCommonBackendOwnedStack.profile WordHashCommonBackendOwnedMetadataResult.run

theorem run_fields (width : Nat) (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) :
    let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
    let selected:=WordHashCommonBackendOwnedMetadataResult.run width frame params lane saved.1
    let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
    (run width base frame params lane state).1.1=restored.1 ∧ (run width base frame params lane state).1.2=selected.1.2 ∧
    (run width base frame params lane state).2=saved.2+selected.2+restored.2 := by
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let selected:=WordHashCommonBackendOwnedMetadataResult.run width frame params lane saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  exact WordHashCommonBackendOwnedPreparation.join_fields saved selected restored

section
attribute [local irreducible] WordHashCommonBackendOwnedMetadataResult.reference WordHashPhysicalFrame.raw

theorem reference_actual (width : Nat) (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (physical : WordHashPhysicalControl.State width) :
    ((reference base frame params lane physical).1.core,(reference base frame params lane physical).2)=
      let actual:=WordHashPhysicalLifecycle.metadata base.val frame params lane physical.core
      (actual.core,actual.frame) := by
  have result:=WordHashCommonBackendOwnedMetadataResult.reference_actual width frame params lane (saved base physical)
  simpa only [reference,chosen,saved,WordHashCommonBackendOwnedStack.reference,WordHashPhysicalLifecycle.metadata,
      WordHashCommonBackendOwnedMetadataInput.context,saveCode,restoreCode] using
    congrArg (fun pair : WordHashPhysicalStack.State width×Frame width=>
      (WordHashPhysicalStack.run base.val restoreCode pair.1,pair.2)) result
end

theorem run_correct_cost (width : Nat) (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run width base frame params lane state).1.1.current.control (reference base frame params lane physical).1 ∧
    Cache width (run width base frame params lane state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base frame params lane state).1.1 input ∧
    (run width base frame params lane state).1.2=(reference base frame params lane physical).2 ∧
    (run width base frame params lane state).2≤bound := by
  have first:=WordHashCommonBackendOwnedStack.profile_correct_cost width base saveCode save_supported state input physical h cache owned
  have middle:=WordHashCommonBackendOwnedMetadataResult.run_correct_cost width frame params lane
    (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1 input
    (saved base physical) first.1 first.2.1 first.2.2.1
  have last:=WordHashCommonBackendOwnedStack.profile_correct_cost width base restoreCode restore_supported
    (WordHashCommonBackendOwnedMetadataResult.run width frame params lane
      (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1).1.1 input
    (chosen base frame params lane physical).1 middle.1 middle.2.1 middle.2.2.1
  have fields:=run_fields width base frame params lane state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact last.1
  · rw [fields.1];exact last.2.1
  · rw [fields.1];exact last.2.2.1
  · rw [fields.2.1];exact middle.2.2.2.1
  · rw [fields.2.2]
    exact Nat.add_le_add (Nat.add_le_add first.2.2.2 middle.2.2.2.2) last.2.2.2

theorem run_ready (width : Nat) (base : Word width) (frame : Frame width) (params : WordHashSeedMetadata.Params width)
    (lane : Bool) (state : State width) (ready : Ready width state) : Ready width (run width base frame params lane state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base frame params lane state input physical h cache owned
  exact ⟨result.2.1,input,(reference base frame params lane physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedMetadata
