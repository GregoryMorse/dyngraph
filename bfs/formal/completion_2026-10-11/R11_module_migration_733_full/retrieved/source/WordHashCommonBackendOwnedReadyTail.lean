module
public import WordHashCommonBackendOwnedInstall
public import WordHashCommonBackendOwnedReservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReadyTail
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def reference {width : Nat} (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Frame width) :=
  match prepared with
  | none => (physical,none)
  | some next =>
    let installed:=WordHashCommonBackendOwnedInstall.reference base next made creation physical
    (installed.1,some installed.2)

def run (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (state : State width) : (State width×Option (Frame width))×Nat :=
  match prepared with
  | none => ((state,none),1)
  | some next =>
    let installed:=WordHashCommonBackendOwnedInstall.run width base next made creation state
    let returned:=WordHashCommonBackendOwnedReservation.someResult installed
    (returned.1,returned.2+1)

def bound : Nat := WordHashCommonBackendOwnedInstall.bound+2

def physical {width : Nat} (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (state : WordHashPhysicalStack.State width) :
    WordHashPhysicalStack.State width×Option (Frame width) :=
  match prepared with
  | none => (state,none)
  | some next =>
    let installed:=WordHashPhysicalLifecycle.install base.val next made creation state
    (installed.core,some installed.frame)

section
attribute [local irreducible] WordHashCommonBackendOwnedInstall.reference WordHashPhysicalLifecycle.install

theorem reference_actual (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (state : WordHashPhysicalControl.State width) :
    ((reference base made prepared creation state).1.core,(reference base made prepared creation state).2)=
      physical base made prepared creation state.core := by
  cases prepared with
  | none => rfl
  | some next =>
    have result:=WordHashCommonBackendOwnedInstall.reference_actual width base next made creation state
    exact congrArg (fun pair : WordHashPhysicalStack.State width×Frame width=>(pair.1,some pair.2)) result
end

attribute [local irreducible] WordHashCommonBackendOwnedInstall.run

theorem run_correct_cost (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width base made prepared creation state).1.1.current.control (reference base made prepared creation physical).1 ∧
    Cache width (run width base made prepared creation state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base made prepared creation state).1.1 input ∧
    (run width base made prepared creation state).1.2=(reference base made prepared creation physical).2 ∧
    (run width base made prepared creation state).2≤bound := by
  cases prepared with
  | none => exact ⟨h,cache,owned,rfl,by change 1≤bound;unfold bound;omega⟩
  | some next =>
    let installed : (State width×Frame width)×Nat :=
      WordHashCommonBackendOwnedInstall.run width base next made creation state
    have result:=WordHashCommonBackendOwnedInstall.run_correct_cost width base next made creation state input physical h cache owned
    have fields:=WordHashCommonBackendOwnedReservation.some_fields
      (WordHashCommonBackendOwnedInstall.run width base next made creation state)
    refine ⟨?_,?_,?_,?_,?_⟩
    · change Rep (WordHashCommonBackendOwnedReservation.someResult installed).1.1.current.control _
      rw [fields.1];exact result.1
    · change Cache width (WordHashCommonBackendOwnedReservation.someResult installed).1.1.current.control.bank.bank.backend
      rw [fields.1];exact result.2.1
    · change OwnedRep (WordHashCommonBackendOwnedReservation.someResult installed).1.1 input
      rw [fields.1];exact result.2.2.1
    · change (WordHashCommonBackendOwnedReservation.someResult installed).1.2=some _
      rw [fields.2.1,result.2.2.2.1]
    · change (WordHashCommonBackendOwnedReservation.someResult installed).2+1≤bound
      rw [fields.2.2]
      have bounded:=result.2.2.2.2
      unfold bound
      omega

theorem run_ready (width : Nat) (base : Word width) (made : Option (WordHashResidentProducer.Made width))
    (prepared : Option (Frame width)) (creation : Option Bool) (state : State width) (ready : Ready width state) :
    Ready width (run width base made prepared creation state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base made prepared creation state input physical h cache owned
  exact ⟨result.2.1,input,(reference base made prepared creation physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReadyTail
