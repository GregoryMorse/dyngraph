module
public import WordHashCommonBackendOwnedProducerStart
public import WordHashCommonBackendOwnedReadyCaptured

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrontend
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def prefixReference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedProducerStart.reference base limit frame scratch raw physical

def prefixInput {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) := WordHashCommonBackendOwnedProducerStart.outputInput limit frame scratch raw physical

def reference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  let produced:=prefixReference base limit frame scratch raw physical
  WordHashCommonBackendOwnedReadyCaptured.reference base limit produced.2 (prefixInput limit frame scratch raw physical) produced.1

def outputInput {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedReadyCaptured.captureInput (prefixInput limit frame scratch raw physical)
    (prefixReference base limit frame scratch raw physical).1

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    (State width×Option (Frame width))×Nat :=
  let produced:=WordHashCommonBackendOwnedProducerStart.run width base limit frame scratch raw state
  let prepared:=WordHashCommonBackendOwnedReadyCaptured.run width base limit produced.1.2 produced.1.1
  WordHashCommonBackendOwnedBranchReturn.prepend (produced.1.1,produced.2) prepared

def bound : Nat := WordHashCommonBackendOwnedProducerStart.bound+WordHashCommonBackendOwnedReadyCaptured.bound

attribute [local irreducible] WordHashCommonBackendOwnedProducerStart.run WordHashCommonBackendOwnedReadyCaptured.run

theorem run_fields (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    let produced:=WordHashCommonBackendOwnedProducerStart.run width base limit frame scratch raw state
    let prepared:=WordHashCommonBackendOwnedReadyCaptured.run width base limit produced.1.2 produced.1.1
    (run width base limit frame scratch raw state).1=prepared.1 ∧
    (run width base limit frame scratch raw state).2=produced.2+prepared.2 := by
  let produced:=WordHashCommonBackendOwnedProducerStart.run width base limit frame scratch raw state
  let prepared:=WordHashCommonBackendOwnedReadyCaptured.run width base limit produced.1.2 produced.1.1
  exact WordHashCommonBackendOwnedBranchReturn.prefix_fields (produced.1.1,produced.2) prepared

section
attribute [local irreducible] WordHashCommonBackendOwnedProducerStart.reference WordHashPhysicalProducer.start
  WordHashCommonBackendOwnedReadyCaptured.reference WordHashPhysicalLifecycle.ready

theorem reference_actual (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    ((reference base limit frame scratch raw physical).1.core,(reference base limit frame scratch raw physical).2)=
      let actual:=WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core
      (actual.core,actual.next) := by
  let produced:=prefixReference base limit frame scratch raw physical
  have hp:=WordHashCommonBackendOwnedProducerStart.reference_actual width base limit frame scratch raw physical
  have hr:=WordHashCommonBackendOwnedReadyCaptured.reference_actual width base limit produced.2
    (prefixInput limit frame scratch raw physical) produced.1 hword
  have combined:=hr.trans (congrArg
    (fun pair : WordHashPhysicalStack.State width×Option (WordHashResidentProducer.Made width)=>
      let prepared:=WordHashPhysicalLifecycle.ready base.val limit pair.2 pair.1
      (prepared.core,prepared.next)) hp)
  simpa only [reference,WordHashPhysicalLifecycle.front] using combined
end

theorem run_correct_cost (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit frame scratch raw state).1.1.current.control (reference base limit frame scratch raw physical).1 ∧
    Cache width (run width base limit frame scratch raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit frame scratch raw state).1.1 (outputInput base limit frame scratch raw physical) ∧
    (run width base limit frame scratch raw state).1.2=(reference base limit frame scratch raw physical).2 ∧
    (run width base limit frame scratch raw state).2≤bound := by
  let produced:=WordHashCommonBackendOwnedProducerStart.run width base limit frame scratch raw state
  let expected:=prefixReference base limit frame scratch raw physical
  have hp:=WordHashCommonBackendOwnedProducerStart.run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  have hr:=WordHashCommonBackendOwnedReadyCaptured.run_correct_cost width base limit produced.1.2 produced.1.1
    (prefixInput limit frame scratch raw physical) expected.1 hp.1 hp.2.1 hp.2.2.1 hword
  have same : WordHashCommonBackendOwnedReadyCaptured.reference base limit produced.1.2
      (prefixInput limit frame scratch raw physical) expected.1=reference base limit frame scratch raw physical := by
    rw [hp.2.2.2.1]
    rfl
  rw [same] at hr
  have fields:=run_fields width base limit frame scratch raw state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact hr.1
  · rw [fields.1];exact hr.2.1
  · rw [fields.1];exact hr.2.2.1
  · rw [fields.1];exact hr.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add hp.2.2.2.2 hr.2.2.2.2

section
attribute [local irreducible] reference WordHashPhysicalLifecycle.front

theorem run_correct_actual (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    let actual:=WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core
    WordHashCommonBackendCore.CoreRep width (run width base limit frame scratch raw state).1.1.current.control.bank.bank.backend actual.core ∧
    Cache width (run width base limit frame scratch raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit frame scratch raw state).1.1 (outputInput base limit frame scratch raw physical) ∧
    (run width base limit frame scratch raw state).1.2=actual.next ∧ (run width base limit frame scratch raw state).2≤bound := by
  have result:=run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  have actual:=reference_actual width base limit frame scratch raw physical hword
  have core : (reference base limit frame scratch raw physical).1.core=
      (WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core := congrArg Prod.fst actual
  have output : (reference base limit frame scratch raw physical).2=
      (WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next := congrArg Prod.snd actual
  have represented:=result.1.1
  rw [core] at represented
  exact ⟨represented,result.2.1,result.2.2.1,result.2.2.2.1.trans output,result.2.2.2.2⟩
end

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base limit frame scratch raw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  exact ⟨result.2.1,outputInput base limit frame scratch raw physical,(reference base limit frame scratch raw physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFrontend
