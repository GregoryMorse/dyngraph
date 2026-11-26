module
public import WordHashCommonBackendOwnedPreparationInner
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparation
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def saveCode:=WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations
def restoreCode:=WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations

theorem save_supported : WordHashPhysicalStack.codeOnly saveCode := WordHashPhysicalStack.save_only WordHashCallerLayout.locations
theorem restore_supported : WordHashPhysicalStack.codeOnly restoreCode := WordHashPhysicalStack.restore_only WordHashCallerLayout.locations

def saved {width : Nat} (base : Word width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedStack.reference base saveCode physical

def chosen {width : Nat} (base limit : Word width) (supply : Option (Word width)) (input : Input width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedPreparationInner.reference limit supply input (saved base physical)

def reference {width : Nat} (base limit : Word width) (supply : Option (Word width)) (input : Input width)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Option (Frame width) :=
  (WordHashCommonBackendOwnedStack.reference base restoreCode (chosen base limit supply input physical).1,
    (chosen base limit supply input physical).2)

def bound : Nat := 56*saveCode.length+WordHashCommonBackendOwnedPreparationInner.bound+56*restoreCode.length

def join {S T : Type} (saved : S×Nat) (chosen : (S×T)×Nat) (restored : S×Nat) : (S×T)×Nat :=
  ((restored.1,chosen.1.2),saved.2+chosen.2+restored.2)

theorem join_fields {S T : Type} (saved : S×Nat) (chosen : (S×T)×Nat) (restored : S×Nat) :
    (join saved chosen restored).1.1=restored.1 ∧ (join saved chosen restored).1.2=chosen.1.2 ∧
    (join saved chosen restored).2=saved.2+chosen.2+restored.2 := ⟨rfl,rfl,rfl⟩

def run (width : Nat) (base limit : Word width) (supply : Option (Word width)) (state : State width) :
    (State width×Option (Frame width))×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let chosen:=WordHashCommonBackendOwnedPreparationInner.run width limit supply saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported chosen.1.1
  join saved chosen restored

attribute [local irreducible] WordHashCommonBackendOwnedStack.profile WordHashCommonBackendOwnedPreparationInner.run

theorem run_fields (width : Nat) (base limit : Word width) (supply : Option (Word width)) (state : State width) :
    let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
    let chosen:=WordHashCommonBackendOwnedPreparationInner.run width limit supply saved.1
    let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported chosen.1.1
    (run width base limit supply state).1.1=restored.1 ∧ (run width base limit supply state).1.2=chosen.1.2 ∧
    (run width base limit supply state).2=saved.2+chosen.2+restored.2 := by
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let chosen:=WordHashCommonBackendOwnedPreparationInner.run width limit supply saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported chosen.1.1
  exact join_fields saved chosen restored

section
attribute [local irreducible] WordHashCommonBackendOwnedPreparationInner.reference WordHashPhysicalPreparation.inner

theorem reference_actual (width : Nat) (base limit : Word width) (supply : Option (Word width))
    (input : Input width) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    ((reference base limit supply input physical).1.core,(reference base limit supply input physical).2)=
      WordHashPhysicalPreparation.prepare base.val limit input.frame supply physical.core := by
  have result:=WordHashCommonBackendOwnedPreparationInner.reference_actual width limit supply input (saved base physical) hword
  simpa only [reference,chosen,saved,WordHashCommonBackendOwnedStack.reference,
      WordHashPhysicalPreparation.prepare,saveCode,restoreCode] using
    congrArg (fun pair : WordHashPhysicalStack.State width×Option (Frame width)=>
      (WordHashPhysicalStack.run base.val restoreCode pair.1,pair.2)) result

end

theorem run_correct_cost (width : Nat) (base limit : Word width) (supply : Option (Word width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit supply state).1.1.current.control (reference base limit supply input physical).1 ∧
    Cache width (run width base limit supply state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit supply state).1.1 input ∧
    (run width base limit supply state).1.2=(reference base limit supply input physical).2 ∧
    (run width base limit supply state).2≤bound := by
  have save:=WordHashCommonBackendOwnedStack.profile_correct_cost width base saveCode save_supported state input physical h cache owned
  have choose:=WordHashCommonBackendOwnedPreparationInner.run_correct_cost width limit supply
    (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1 input
    (saved base physical) save.1 save.2.1 save.2.2.1 hword
  have restore:=WordHashCommonBackendOwnedStack.profile_correct_cost width base restoreCode restore_supported
    (WordHashCommonBackendOwnedPreparationInner.run width limit supply
      (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1).1.1
    input (chosen base limit supply input physical).1 choose.1 choose.2.1 choose.2.2.1
  have fields:=run_fields width base limit supply state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact restore.1
  · rw [fields.1];exact restore.2.1
  · rw [fields.1];exact restore.2.2.1
  · rw [fields.2.1];exact choose.2.2.2.1
  · rw [fields.2.2]
    exact Nat.add_le_add (Nat.add_le_add save.2.2.2 choose.2.2.2.2) restore.2.2.2

theorem run_ready (width : Nat) (base limit : Word width) (supply : Option (Word width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base limit supply state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit supply state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base limit supply input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparation
