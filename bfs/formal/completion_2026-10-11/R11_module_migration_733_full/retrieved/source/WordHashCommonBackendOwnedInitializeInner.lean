module
public import WordHashCommonBackendOwnedInitializeSeed
public import WordHashCommonBackendOwnedInitializeResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeInner
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def run (width : Nat) (draw : Word width) (frame : Frame width) (state : State width) : (State width×Frame width)×Nat :=
  let seeded:=WordHashCommonBackendOwnedInitializeSeed.run width draw state
  let initialized:=WordHashCommonBackendOwnedInitializeResult.run width frame seeded.1
  (initialized.1,seeded.2+initialized.2)

def reference {width : Nat} (draw : Word width) (frame : Frame width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedInitializeResult.reference frame (WordHashCommonBackendOwnedInitializeSeed.reference draw physical)

def bound : Nat := 96+WordHashCommonBackendOwnedInitializeResult.bound

attribute [local irreducible] WordHashCommonBackendOwnedInitializeSeed.run WordHashCommonBackendOwnedInitializeResult.run

theorem run_fields (width : Nat) (draw : Word width) (frame : Frame width) (state : State width) :
    let seeded:=WordHashCommonBackendOwnedInitializeSeed.run width draw state
    let initialized:=WordHashCommonBackendOwnedInitializeResult.run width frame seeded.1
    (run width draw frame state).1=initialized.1 ∧ (run width draw frame state).2=seeded.2+initialized.2 := by
  rw [run]
  exact ⟨rfl,rfl⟩

theorem reference_actual (width : Nat) (draw : Word width) (frame : Frame width) (physical : WordHashPhysicalControl.State width) :
    ((reference draw frame physical).1.core,(reference draw frame physical).2)=
      let actual:=WordHashPhysicalInitialize.inner draw frame physical.core
      (actual.core,actual.frame) := rfl

theorem run_correct_cost (width : Nat) (draw : Word width) (frame : Frame width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width draw frame state).1.1.current.control (reference draw frame physical).1 ∧
    Cache width (run width draw frame state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width draw frame state).1.1 input ∧
    (run width draw frame state).1.2=(reference draw frame physical).2 ∧
    (run width draw frame state).2≤bound := by
  have seeded:=WordHashCommonBackendOwnedInitializeSeed.run_correct_cost width draw state input physical h cache owned hword
  have initialized:=WordHashCommonBackendOwnedInitializeResult.run_correct_cost width frame
    (WordHashCommonBackendOwnedInitializeSeed.run width draw state).1 input
    (WordHashCommonBackendOwnedInitializeSeed.reference draw physical) seeded.1 seeded.2.1 seeded.2.2.1
  have fields:=run_fields width draw frame state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact initialized.1
  · rw [fields.1];exact initialized.2.1
  · rw [fields.1];exact initialized.2.2.1
  · rw [fields.1];exact initialized.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add seeded.2.2.2 initialized.2.2.2.2

theorem run_ready (width : Nat) (draw : Word width) (frame : Frame width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) : Ready width (run width draw frame state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width draw frame state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference draw frame physical).1,result.1,result.2.2.1⟩
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeInner
