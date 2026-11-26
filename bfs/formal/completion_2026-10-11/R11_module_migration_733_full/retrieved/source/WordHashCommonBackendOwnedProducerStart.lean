module
public import WordHashCommonBackendOwnedProducerPrefix
public import WordHashCommonBackendOwnedProducer
public import WordHashCommonBackendOwnedBranchReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProducerStart
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def prefixReference {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) := WordHashCommonBackendOwnedProducerPrefix.reference limit frame scratch raw physical

def outputInput {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) := WordHashCommonBackendOwnedProducerPrefix.outputInput limit frame scratch raw physical

def reference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedProducer.reference base raw (outputInput limit frame scratch raw physical)
    (prefixReference limit frame scratch raw physical)

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    (State width×Option (WordHashResidentProducer.Made width))×Nat :=
  let prefixResult:=WordHashCommonBackendOwnedProducerPrefix.run width limit frame scratch raw state
  let made:=WordHashCommonBackendOwnedProducer.run width base raw prefixResult.1
  WordHashCommonBackendOwnedBranchReturn.prepend prefixResult made

def bound : Nat := WordHashCommonBackendOwnedProducerPrefix.bound+WordHashCommonBackendOwnedProducer.bound

attribute [local irreducible] WordHashCommonBackendOwnedProducerPrefix.run WordHashCommonBackendOwnedProducer.run

theorem run_fields (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    let prefixResult:=WordHashCommonBackendOwnedProducerPrefix.run width limit frame scratch raw state
    let made:=WordHashCommonBackendOwnedProducer.run width base raw prefixResult.1
    (run width base limit frame scratch raw state).1=made.1 ∧
    (run width base limit frame scratch raw state).2=prefixResult.2+made.2 :=
  WordHashCommonBackendOwnedBranchReturn.prefix_fields (WordHashCommonBackendOwnedProducerPrefix.run width limit frame scratch raw state)
    (WordHashCommonBackendOwnedProducer.run width base raw (WordHashCommonBackendOwnedProducerPrefix.run width limit frame scratch raw state).1)

section
attribute [local irreducible] WordHashCommonBackendOwnedProducer.reference WordHashPhysicalProducer.produce

theorem reference_actual (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :
    ((reference base limit frame scratch raw physical).1.core,(reference base limit frame scratch raw physical).2)=
      WordHashPhysicalProducer.start base.val limit frame scratch raw physical.core := by
  have result:=WordHashCommonBackendOwnedProducer.reference_actual width base raw
    (outputInput limit frame scratch raw physical) (prefixReference limit frame scratch raw physical)
  simpa only [reference,outputInput,prefixReference,WordHashCommonBackendOwnedProducerPrefix.output_frame,
    WordHashCommonBackendOwnedProducerPrefix.reference_core,WordHashPhysicalProducer.start] using result
end

theorem run_correct_cost (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit frame scratch raw state).1.1.current.control (reference base limit frame scratch raw physical).1 ∧
    Cache width (run width base limit frame scratch raw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit frame scratch raw state).1.1 (outputInput limit frame scratch raw physical) ∧
    (run width base limit frame scratch raw state).1.2=(reference base limit frame scratch raw physical).2 ∧
    (run width base limit frame scratch raw state).2≤bound := by
  have prefixResult:=WordHashCommonBackendOwnedProducerPrefix.run_correct_cost width limit frame scratch raw state input physical h cache owned
  have made:=WordHashCommonBackendOwnedProducer.run_correct_cost width base raw
    (WordHashCommonBackendOwnedProducerPrefix.run width limit frame scratch raw state).1
    (outputInput limit frame scratch raw physical) (prefixReference limit frame scratch raw physical)
    prefixResult.1 prefixResult.2.1 prefixResult.2.2.1 hword
  have fields:=run_fields width base limit frame scratch raw state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact made.1
  · rw [fields.1];exact made.2.1
  · rw [fields.1];exact made.2.2.1
  · rw [fields.1];exact made.2.2.2.1
  · rw [fields.2];exact Nat.add_le_add prefixResult.2.2.2 made.2.2.2.2

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : Ready width (run width base limit frame scratch raw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit frame scratch raw state input physical h cache owned hword
  exact ⟨result.2.1,outputInput limit frame scratch raw physical,(reference base limit frame scratch raw physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedProducerStart
