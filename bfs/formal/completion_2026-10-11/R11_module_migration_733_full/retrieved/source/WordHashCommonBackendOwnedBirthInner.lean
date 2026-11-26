module
public import WordHashCommonBackendOwnedBirthLoad
public import WordHashCommonBackendOwnedBirthChoice
public import WordHashCommonBackendOwnedBranchReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBirthInner
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def reference {width : Nat} (current prepared : Frame width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option Bool :=
  let loaded:=WordHashCommonBackendOwnedBirthLoad.reference current prepared physical
  (loaded,WordHashInteriorLifecycle.choose loaded.core.store)

def run (width : Nat) (current prepared : Frame width) (state : State width) : (State width×Option Bool)×Nat :=
  let loaded:=WordHashCommonBackendOwnedBirthLoad.run width current prepared state
  let selected:=WordHashCommonBackendOwnedBirthChoice.run width loaded.1
  WordHashCommonBackendOwnedBranchReturn.prepend loaded selected

attribute [local irreducible] WordHashCommonBackendOwnedBirthLoad.run WordHashCommonBackendOwnedBirthChoice.run

theorem run_fields (width : Nat) (current prepared : Frame width) (state : State width) :
    let loaded:=WordHashCommonBackendOwnedBirthLoad.run width current prepared state
    let selected:=WordHashCommonBackendOwnedBirthChoice.run width loaded.1
    (run width current prepared state).1=selected.1 ∧ (run width current prepared state).2=loaded.2+selected.2 :=
  WordHashCommonBackendOwnedBranchReturn.prefix_fields
    (WordHashCommonBackendOwnedBirthLoad.run width current prepared state)
    (WordHashCommonBackendOwnedBirthChoice.run width (WordHashCommonBackendOwnedBirthLoad.run width current prepared state).1)

theorem reference_actual (width : Nat) (current prepared : Frame width) (physical : WordHashPhysicalControl.State width) :
    ((reference current prepared physical).1.core,(reference current prepared physical).2)=
      WordHashPhysicalLifecycle.birthInner current prepared physical.core := rfl

theorem run_correct_cost (width : Nat) (current prepared : Frame width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width current prepared state).1.1.current.control (reference current prepared physical).1 ∧
    Cache width (run width current prepared state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width current prepared state).1.1 input ∧
    (run width current prepared state).1.2=(reference current prepared physical).2 ∧
    (run width current prepared state).2≤194 := by
  have loaded:=WordHashCommonBackendOwnedBirthLoad.run_correct_cost width current prepared state input physical h cache owned
  have selected:=WordHashCommonBackendOwnedBirthChoice.run_correct_cost width
    (WordHashCommonBackendOwnedBirthLoad.run width current prepared state).1 input
    (WordHashCommonBackendOwnedBirthLoad.reference current prepared physical) loaded.1 loaded.2.1 loaded.2.2.1 hword
  have fields:=run_fields width current prepared state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact selected.1
  · rw [fields.1];exact selected.2.1
  · rw [fields.1];exact selected.2.2.1
  · rw [fields.1];exact selected.2.2.2.1
  · rw [fields.2]
    exact Nat.add_le_add loaded.2.2.2 selected.2.2.2.2

theorem run_ready (width : Nat) (current prepared : Frame width) (state : State width) (ready : Ready width state)
    (hword : 7<2^width) : Ready width (run width current prepared state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width current prepared state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference current prepared physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedBirthInner
