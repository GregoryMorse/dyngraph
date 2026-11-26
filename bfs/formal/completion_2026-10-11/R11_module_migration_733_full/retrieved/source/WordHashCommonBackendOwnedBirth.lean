module
public import WordHashCommonBackendOwnedBirthInner
public import WordHashCommonBackendOwnedPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBirth
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedPreparation (saveCode restoreCode save_supported restore_supported saved join)

def chosen {width : Nat} (base : Word width) (current next : Frame width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedBirthInner.reference current next (saved base physical)

def reference {width : Nat} (base : Word width) (current : Frame width) (prepared : Option (Frame width))
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Option Bool :=
  match prepared with
  | none => (physical,none)
  | some next =>
    let result:=chosen base current next physical
    (WordHashCommonBackendOwnedStack.reference base restoreCode result.1,result.2)

def charged {S T : Type} (result : (S×T)×Nat) : (S×T)×Nat := (result.1,result.2+1)

theorem charged_fields {S T : Type} (result : (S×T)×Nat) :
    (charged result).1=result.1 ∧ (charged result).2=result.2+1 := ⟨rfl,rfl⟩

def someRun (width : Nat) (base : Word width) (current next : Frame width) (state : State width) : (State width×Option Bool)×Nat :=
  let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let selected:=WordHashCommonBackendOwnedBirthInner.run width current next saved.1
  let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  charged (join saved selected restored)

def run (width : Nat) (base : Word width) (current : Frame width) (prepared : Option (Frame width)) (state : State width) :
    (State width×Option Bool)×Nat :=
  match prepared with
  | none => ((state,none),1)
  | some next => someRun width base current next state

def bound : Nat := 56*saveCode.length+194+56*restoreCode.length+1

attribute [local irreducible] WordHashCommonBackendOwnedStack.profile WordHashCommonBackendOwnedBirthInner.run

theorem some_fields (width : Nat) (base : Word width) (current next : Frame width) (state : State width) :
    let saved:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
    let selected:=WordHashCommonBackendOwnedBirthInner.run width current next saved.1
    let restored:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
    (someRun width base current next state).1.1=restored.1 ∧
    (someRun width base current next state).1.2=selected.1.2 ∧
    (someRun width base current next state).2=saved.2+selected.2+restored.2+1 := by
  have generic : ∀ {S T : Type} (a : S×Nat) (b : (S×T)×Nat) (c : S×Nat),
      (charged (join a b c)).1.1=c.1 ∧ (charged (join a b c)).1.2=b.1.2 ∧
      (charged (join a b c)).2=a.2+b.2+c.2+1 := by
    intro S T a b c
    exact ⟨rfl,rfl,rfl⟩
  let first:=WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state
  let selected:=WordHashCommonBackendOwnedBirthInner.run width current next first.1
  let last:=WordHashCommonBackendOwnedStack.profile width base restoreCode restore_supported selected.1.1
  exact generic first selected last

section
attribute [local irreducible] WordHashCommonBackendOwnedBirthInner.reference WordHashPhysicalLifecycle.birthInner

theorem reference_actual (width : Nat) (base : Word width) (current : Frame width) (prepared : Option (Frame width))
    (physical : WordHashPhysicalControl.State width) :
    ((reference base current prepared physical).1.core,(reference base current prepared physical).2)=
      WordHashPhysicalLifecycle.birth base.val current prepared physical.core := by
  cases prepared with
  | none => rfl
  | some next =>
    have result:=WordHashCommonBackendOwnedBirthInner.reference_actual width current next (saved base physical)
    simpa only [reference,chosen,saved,WordHashCommonBackendOwnedStack.reference,WordHashPhysicalLifecycle.birth,
      saveCode,restoreCode] using
      congrArg (fun pair : WordHashPhysicalStack.State width×Option Bool=>
        (WordHashPhysicalStack.run base.val restoreCode pair.1,pair.2)) result

end

theorem some_correct_cost (width : Nat) (base : Word width) (current next : Frame width) (state : State width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (someRun width base current next state).1.1.current.control (reference base current (some next) physical).1 ∧
    Cache width (someRun width base current next state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (someRun width base current next state).1.1 input ∧
    (someRun width base current next state).1.2=(reference base current (some next) physical).2 ∧
    (someRun width base current next state).2≤bound := by
  have first:=WordHashCommonBackendOwnedStack.profile_correct_cost width base saveCode save_supported state input physical h cache owned
  have middle:=WordHashCommonBackendOwnedBirthInner.run_correct_cost width current next
    (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1 input
    (saved base physical) first.1 first.2.1 first.2.2.1 hword
  have last:=WordHashCommonBackendOwnedStack.profile_correct_cost width base restoreCode restore_supported
    (WordHashCommonBackendOwnedBirthInner.run width current next
      (WordHashCommonBackendOwnedStack.profile width base saveCode save_supported state).1).1.1 input
    (chosen base current next physical).1 middle.1 middle.2.1 middle.2.2.1
  have fields:=some_fields width base current next state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact last.1
  · rw [fields.1];exact last.2.1
  · rw [fields.1];exact last.2.2.1
  · rw [fields.2.1];exact middle.2.2.2.1
  · rw [fields.2.2]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first.2.2.2 middle.2.2.2.2) last.2.2.2) 1

theorem run_correct_cost (width : Nat) (base : Word width) (current : Frame width) (prepared : Option (Frame width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base current prepared state).1.1.current.control (reference base current prepared physical).1 ∧
    Cache width (run width base current prepared state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base current prepared state).1.1 input ∧
    (run width base current prepared state).1.2=(reference base current prepared physical).2 ∧
    (run width base current prepared state).2≤bound := by
  cases prepared with
  | none => exact ⟨h,cache,owned,rfl,by change 1≤bound;unfold bound;omega⟩
  | some next => exact some_correct_cost width base current next state input physical h cache owned hword

theorem run_ready (width : Nat) (base : Word width) (current : Frame width) (prepared : Option (Frame width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base current prepared state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base current prepared state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base current prepared physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedBirth
