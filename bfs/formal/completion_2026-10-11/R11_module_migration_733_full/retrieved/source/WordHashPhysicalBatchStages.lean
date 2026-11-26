module
public import WordHashPhysicalControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalBatchStages
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalControl (State Outcome)

attribute [local irreducible] WordHashPhysicalControl.transfer

def stages {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) :
    Nat→State width→State width
  | 0,physical => physical
  | remaining+1,physical =>
    if physical.oldCount.val=0 then physical else
      stages base limit frame scratch remaining (WordHashPhysicalControl.transfer base limit frame scratch physical).state

theorem stages_eq_batch (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (remaining : Nat) : ∀ physical : State width,remaining<2^width →
    (⟨stages base limit frame scratch remaining physical,true⟩ : Outcome width)=
      WordHashPhysicalControl.batch base limit frame (word width remaining) scratch physical := by
  induction remaining with
  | zero =>
    intro physical fits
    rw [WordHashPhysicalControl.batch_equation,stages]
    simp only [WordHashLookupPacket.word_value width 0 fits,dite_true]
  | succ remaining ih =>
    intro physical fits
    rw [WordHashPhysicalControl.batch_equation,stages]
    simp only [WordHashLookupPacket.word_value width (remaining+1) fits,Nat.add_one_ne_zero,dite_false,Nat.add_sub_cancel]
    by_cases empty : physical.oldCount.val=0
    · simp only [empty,ite_true]
    · simp only [empty,ite_false]
      have hn : remaining<2^width := by omega
      have same:=congrArg (fun outcome : Outcome width=>outcome.state)
        (ih (WordHashPhysicalControl.transfer base limit frame scratch physical).state hn)
      exact congrArg (fun state : State width=>(⟨state,true⟩ : Outcome width)) same

theorem four_eq_batch (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width)
    (physical : State width) (fits : 4<2^width) :
    (⟨stages base limit frame scratch 4 physical,true⟩ : Outcome width)=
      WordHashPhysicalControl.batch base limit frame (word width 4) scratch physical :=
  stages_eq_batch width base limit frame scratch 4 physical fits

end DynamicLexBFS.WordHashPhysicalBatchStages
