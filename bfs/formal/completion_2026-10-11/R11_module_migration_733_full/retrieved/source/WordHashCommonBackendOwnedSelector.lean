module
public import WordHashCommonBackendOwnedSelectorCode
public import WordHashCommonBackendOwnedFrame
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSelector
open WordHashLookupPacket (Word)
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

def normalized {width : Nat} (base : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedFrame.reference .normalize input (saved base physical)

def selected {width : Nat} (base : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedSelectorCode.reference (normalized base input physical)

def reference {width : Nat} (base : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Word width) :=
  (WordHashCommonBackendOwnedStack.reference base restoreCode (selected base input physical).1,(selected base input physical).2)

def bound : Nat := 56*saveCode.length+WordHashCommonBackendOwnedFrame.bound+162+56*restoreCode.length

def join {S T : Type} (saved normalized : S×Nat) (selected : (S×T)×Nat) (restored : S×Nat) : (S×T)×Nat :=
  ((restored.1,selected.1.2),saved.2+normalized.2+selected.2+restored.2)

theorem join_fields {S T : Type} (saved normalized : S×Nat) (selected : (S×T)×Nat) (restored : S×Nat) :
    (join saved normalized selected restored).1.1=restored.1 ∧
    (join saved normalized selected restored).1.2=selected.1.2 ∧
    (join saved normalized selected restored).2=saved.2+normalized.2+selected.2+restored.2 := ⟨rfl,rfl,rfl⟩

def run (width : Nat) (base : Word width) (state : State width) : (State width×Option (Word width))×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let normalized:=WordHashCommonBackendOwnedFrame.run width .normalize saved.1
  let selected:=WordHashCommonBackendOwnedSelectorCode.run width normalized.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  join saved normalized selected restored

theorem normalize_reference (width : Nat) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedFrame.reference .normalize input physical=
      {physical with core:=(WordHashPhysicalFrame.normalize input.frame physical.core).core} := by
  unfold WordHashCommonBackendOwnedFrame.reference WordHashPhysicalFrame.normalize
  rfl

attribute [local irreducible] WordHashCommonBackendOwnedStack.profile
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedSelectorCode.run

theorem run_fields (width : Nat) (base : Word width) (state : State width) :
    let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
    let normalized:=WordHashCommonBackendOwnedFrame.run width .normalize saved.1
    let selected:=WordHashCommonBackendOwnedSelectorCode.run width normalized.1
    let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
    (run width base state).1.1=restored.1 ∧ (run width base state).1.2=selected.1.2 ∧
      (run width base state).2=saved.2+normalized.2+selected.2+restored.2 := by
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let normalized:=WordHashCommonBackendOwnedFrame.run width .normalize saved.1
  let selected:=WordHashCommonBackendOwnedSelectorCode.run width normalized.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  exact join_fields saved normalized selected restored

theorem reference_actual (width : Nat) (base : Word width) (input : Input width) (physical : WordHashPhysicalControl.State width) :
    ((reference base input physical).1.core,(reference base input physical).2)=
      WordHashPhysicalProducer.selector base.val input.frame physical.core := by
  unfold reference selected normalized
  rw [normalize_reference]
  simp only [saved,saveCode,restoreCode,WordHashCommonBackendOwnedStack.reference,
    WordHashCommonBackendOwnedSelectorCode.reference,WordHashPhysicalProducer.selector]

theorem run_correct_cost (width : Nat) (base : Word width) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base state).1.1.current.control (reference base input physical).1 ∧
    Cache width (run width base state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base state).1.1 input ∧
    (run width base state).1.2=(reference base input physical).2 ∧ (run width base state).2≤bound := by
  have save:=WordHashCommonBackendOwnedStack.profile_correct_cost width base saveCode save_supported
    state input physical h cache owned
  have normalize:=WordHashCommonBackendOwnedFrame.run_correct_cost width .normalize
    (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1 input
    (saved base physical) save.1 save.2.1 save.2.2.1
  have choose:=WordHashCommonBackendOwnedSelectorCode.run_correct_cost width
    (WordHashCommonBackendOwnedFrame.run width .normalize
      (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1).1
    input (normalized base input physical) normalize.1 normalize.2.1 normalize.2.2.1 hword
  have restore:=WordHashCommonBackendOwnedStack.profile_correct_cost width base restoreCode restore_supported
    (WordHashCommonBackendOwnedSelectorCode.run width
      (WordHashCommonBackendOwnedFrame.run width .normalize
        (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1).1).1.1
    input (selected base input physical).1 choose.1 choose.2.1 choose.2.2.1
  have fields:=run_fields width base state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact restore.1
  · rw [fields.1];exact restore.2.1
  · rw [fields.1];exact restore.2.2.1
  · rw [fields.2.1];exact choose.2.2.2.1
  · rw [fields.2.2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add save.2.2.2 normalize.2.2.2) choose.2.2.2.2) restore.2.2.2

theorem run_ready (width : Nat) (base : Word width) (state : State width)
    (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedSelector
