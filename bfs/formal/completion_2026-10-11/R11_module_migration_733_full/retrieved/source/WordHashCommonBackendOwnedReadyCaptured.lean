module
public import WordHashCommonBackendOwnedCurrentInputCapture
public import WordHashCommonBackendOwnedReady

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReadyCaptured
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def captureInput {width : Nat} (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedFrameCapture.output input physical.core

def reference {width : Nat} (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedReady.reference base limit made (captureInput input physical) physical

def run (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (state : State width) :
    (State width×Option (Frame width))×Nat :=
  let captured:=WordHashCommonBackendOwnedFrameCapture.run width state
  let prepared:=WordHashCommonBackendOwnedReady.run width base limit made captured.1
  WordHashCommonBackendOwnedBranchReturn.prepend captured prepared

def bound : Nat := 105+WordHashCommonBackendOwnedReady.bound

attribute [local irreducible] WordHashCommonBackendOwnedFrameCapture.run WordHashCommonBackendOwnedReady.run

theorem run_fields (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (state : State width) :
    let captured:=WordHashCommonBackendOwnedFrameCapture.run width state
    let prepared:=WordHashCommonBackendOwnedReady.run width base limit made captured.1
    (run width base limit made state).1=prepared.1 ∧ (run width base limit made state).2=captured.2+prepared.2 :=
  WordHashCommonBackendOwnedBranchReturn.prefix_fields (WordHashCommonBackendOwnedFrameCapture.run width state)
    (WordHashCommonBackendOwnedReady.run width base limit made (WordHashCommonBackendOwnedFrameCapture.run width state).1)

section
attribute [local irreducible] WordHashCommonBackendOwnedReady.reference WordHashPhysicalLifecycle.ready

theorem reference_actual (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (input : Input width) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    ((reference base limit made input physical).1.core,(reference base limit made input physical).2)=
      let actual:=WordHashPhysicalLifecycle.ready base.val limit made physical.core
      (actual.core,actual.next) :=
  WordHashCommonBackendOwnedReady.reference_actual width base limit made (captureInput input physical) physical hword rfl
end

theorem run_correct_cost (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit made state).1.1.current.control (reference base limit made input physical).1 ∧
    Cache width (run width base limit made state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit made state).1.1 (captureInput input physical) ∧
    (run width base limit made state).1.2=(reference base limit made input physical).2 ∧
    (run width base limit made state).2≤bound := by
  have captured:=WordHashCommonBackendOwnedCurrentInputCapture.run_correct_cost width state input physical h cache owned
  have prepared:=WordHashCommonBackendOwnedReady.run_correct_cost width base limit made
    (WordHashCommonBackendOwnedFrameCapture.run width state).1 (captureInput input physical) physical
    captured.1 captured.2.1 captured.2.2.1 hword
  have fields:=run_fields width base limit made state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact prepared.1
  · rw [fields.1];exact prepared.2.1
  · rw [fields.1];exact prepared.2.2.1
  · rw [fields.1];exact prepared.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add captured.2.2.2 prepared.2.2.2.2

section
attribute [local irreducible] reference WordHashPhysicalLifecycle.ready

theorem run_correct_actual (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    let actual:=WordHashPhysicalLifecycle.ready base.val limit made physical.core
    WordHashCommonBackendCore.CoreRep width (run width base limit made state).1.1.current.control.bank.bank.backend actual.core ∧
    Cache width (run width base limit made state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit made state).1.1 (captureInput input physical) ∧
    (run width base limit made state).1.2=actual.next ∧ (run width base limit made state).2≤bound := by
  have result:=run_correct_cost width base limit made state input physical h cache owned hword
  have actual:=reference_actual width base limit made input physical hword
  have core : (reference base limit made input physical).1.core=
      (WordHashPhysicalLifecycle.ready base.val limit made physical.core).core := congrArg Prod.fst actual
  have output : (reference base limit made input physical).2=
      (WordHashPhysicalLifecycle.ready base.val limit made physical.core).next := congrArg Prod.snd actual
  have represented:=result.1.1
  rw [core] at represented
  exact ⟨represented,result.2.1,result.2.2.1,result.2.2.2.1.trans output,result.2.2.2.2⟩
end

theorem run_ready (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base limit made state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit made state input physical h cache owned hword
  exact ⟨result.2.1,captureInput input physical,(reference base limit made input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReadyCaptured
