module
public import WordHashCommonBackendOwnedMetadata

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInstall
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def reference {width : Nat} (base : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width×Frame width :=
  match creation,made with
  | some lane,some pair => WordHashCommonBackendOwnedMetadata.reference base frame pair.1 lane physical
  | _,_ => (physical,frame)

def run (width : Nat) (base : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (state : State width) : (State width×Frame width)×Nat :=
  match creation,made with
  | some lane,some pair =>
    let installed:=WordHashCommonBackendOwnedMetadata.run width base frame pair.1 lane state
    (installed.1,installed.2+2)
  | _,_ => ((state,frame),2)

def bound : Nat := WordHashCommonBackendOwnedMetadata.bound+2

section
attribute [local irreducible] WordHashCommonBackendOwnedMetadata.reference WordHashPhysicalLifecycle.metadata

theorem reference_actual (width : Nat) (base : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (physical : WordHashPhysicalControl.State width) :
    ((reference base frame made creation physical).1.core,(reference base frame made creation physical).2)=
      let actual:=WordHashPhysicalLifecycle.install base.val frame made creation physical.core
      (actual.core,actual.frame) := by
  cases creation with
  | none => cases made <;> rfl
  | some lane => cases made with
    | none => rfl
    | some pair => exact WordHashCommonBackendOwnedMetadata.reference_actual width base frame pair.1 lane physical
end

attribute [local irreducible] WordHashCommonBackendOwnedMetadata.run

theorem run_correct_cost (width : Nat) (base : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run width base frame made creation state).1.1.current.control (reference base frame made creation physical).1 ∧
    Cache width (run width base frame made creation state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base frame made creation state).1.1 input ∧
    (run width base frame made creation state).1.2=(reference base frame made creation physical).2 ∧
    (run width base frame made creation state).2≤bound := by
  cases creation with
  | none => cases made <;> exact ⟨h,cache,owned,rfl,by change 2≤bound;unfold bound;omega⟩
  | some lane => cases made with
    | none => exact ⟨h,cache,owned,rfl,by change 2≤bound;unfold bound;omega⟩
    | some pair =>
      have result:=WordHashCommonBackendOwnedMetadata.run_correct_cost width base frame pair.1 lane state input physical h cache owned
      exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,Nat.add_le_add_right result.2.2.2.2 2⟩

theorem run_ready (width : Nat) (base : Word width) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width))
    (creation : Option Bool) (state : State width) (ready : Ready width state) : Ready width (run width base frame made creation state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base frame made creation state input physical h cache owned
  exact ⟨result.2.1,input,(reference base frame made creation physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedInstall
