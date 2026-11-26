module
public import WordHashCommonBackendOwnedReadyResume

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReady
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def reference {width : Nat} (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  let prepared:=WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input physical
  WordHashCommonBackendOwnedReadyResume.reference base made prepared.2 prepared.1

def run (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (state : State width) :
    (State width×Option (Frame width))×Nat :=
  let prepared:=WordHashCommonBackendOwnedPreparation.run width base limit (made.map Prod.snd) state
  let resumed:=WordHashCommonBackendOwnedReadyResume.run width base made prepared.1.2 prepared.1.1
  WordHashCommonBackendOwnedBranchReturn.prepend (prepared.1.1,prepared.2) resumed

def bound : Nat := WordHashCommonBackendOwnedPreparation.bound+WordHashCommonBackendOwnedReadyResume.bound

attribute [local irreducible] WordHashCommonBackendOwnedPreparation.run WordHashCommonBackendOwnedReadyResume.run

theorem run_fields (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width)) (state : State width) :
    let prepared:=WordHashCommonBackendOwnedPreparation.run width base limit (made.map Prod.snd) state
    let resumed:=WordHashCommonBackendOwnedReadyResume.run width base made prepared.1.2 prepared.1.1
    (run width base limit made state).1=resumed.1 ∧ (run width base limit made state).2=prepared.2+resumed.2 := by
  let prepared:=WordHashCommonBackendOwnedPreparation.run width base limit (made.map Prod.snd) state
  let resumed:=WordHashCommonBackendOwnedReadyResume.run width base made prepared.1.2 prepared.1.1
  exact WordHashCommonBackendOwnedBranchReturn.prefix_fields (prepared.1.1,prepared.2) resumed

section
attribute [local irreducible] WordHashCommonBackendOwnedPreparation.reference WordHashPhysicalPreparation.prepare
  WordHashCommonBackendOwnedReadyResume.reference WordHashCommonBackendOwnedReadyResume.physical

theorem reference_actual (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (input : Input width) (state : WordHashPhysicalControl.State width) (hword : 7<2^width)
    (frameAgrees : input.frame=(WordHashFlatABI.view state.core.store).frame) :
    ((reference base limit made input state).1.core,(reference base limit made input state).2)=
      let actual:=WordHashPhysicalLifecycle.ready base.val limit made state.core
      (actual.core,actual.next) := by
  let prepared:=WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input state
  have hp:=WordHashCommonBackendOwnedPreparation.reference_actual width base limit (made.map Prod.snd) input state hword
  have hr:=WordHashCommonBackendOwnedReadyResume.reference_actual width base made prepared.2 prepared.1
  have combined:=hr.trans (congrArg
    (fun pair : WordHashPhysicalStack.State width×Option (Frame width)=>
      WordHashCommonBackendOwnedReadyResume.physical base made pair.2 pair.1) hp)
  rw [frameAgrees] at combined
  cases branch : (WordHashPhysicalPreparation.prepare base.val limit
      (WordHashFlatABI.view state.core.store).frame (made.map Prod.snd) state.core).2 <;>
    simpa only [reference,WordHashPhysicalLifecycle.ready,WordHashCommonBackendOwnedReadyResume.physical,
      WordHashCommonBackendOwnedReadyTail.physical,branch] using combined
end

theorem run_correct_cost (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit made state).1.1.current.control (reference base limit made input physical).1 ∧
    Cache width (run width base limit made state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit made state).1.1 input ∧
    (run width base limit made state).1.2=(reference base limit made input physical).2 ∧
    (run width base limit made state).2≤bound := by
  let prepared:=WordHashCommonBackendOwnedPreparation.run width base limit (made.map Prod.snd) state
  let expected:=WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input physical
  have hp:=WordHashCommonBackendOwnedPreparation.run_correct_cost width base limit (made.map Prod.snd) state input physical h cache owned hword
  have hr:=WordHashCommonBackendOwnedReadyResume.run_correct_cost width base made prepared.1.2 prepared.1.1 input
    expected.1 hp.1 hp.2.1 hp.2.2.1 hword
  have same : WordHashCommonBackendOwnedReadyResume.reference base made prepared.1.2 expected.1=
      reference base limit made input physical := by
    rw [hp.2.2.2.1]
    rfl
  rw [same] at hr
  have fields:=run_fields width base limit made state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact hr.1
  · rw [fields.1];exact hr.2.1
  · rw [fields.1];exact hr.2.2.1
  · rw [fields.1];exact hr.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add hp.2.2.2.2 hr.2.2.2.2

theorem run_ready (width : Nat) (base limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base limit made state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit made state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference base limit made input physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedReady
