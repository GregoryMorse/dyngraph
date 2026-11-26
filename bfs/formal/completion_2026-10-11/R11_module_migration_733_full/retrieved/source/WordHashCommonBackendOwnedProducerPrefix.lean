module
public import WordHashCommonBackendOwnedStepEnter
public import WordHashCommonBackendOwnedRawCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProducerPrefix
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def enteredReference {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) := WordHashCommonBackendOwnedStepEnter.reference limit frame scratch raw physical

def reference {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedRawCaller.reference .save (enteredReference limit frame scratch raw physical)

def outputInput {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedRawCaller.outputInput .save (enteredReference limit frame scratch raw physical)

def run (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    State width×Nat :=
  let entered:=WordHashCommonBackendOwnedStepEnter.run width limit frame scratch raw state
  let saved:=WordHashCommonBackendOwnedRawCaller.captured width .save entered.1
  WordHashCommonBackendOwnedStepEnter.join entered saved

def bound : Nat := 648+(WordHashCommonROMNativeCall.allowance+203)

attribute [local irreducible] WordHashCommonBackendOwnedStepEnter.run WordHashCommonBackendOwnedRawCaller.captured

theorem run_fields (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    let entered:=WordHashCommonBackendOwnedStepEnter.run width limit frame scratch raw state
    let saved:=WordHashCommonBackendOwnedRawCaller.captured width .save entered.1
    (run width limit frame scratch raw state).1=saved.1 ∧ (run width limit frame scratch raw state).2=entered.2+saved.2 :=
  WordHashCommonBackendOwnedStepEnter.join_fields (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch raw state)
    (WordHashCommonBackendOwnedRawCaller.captured width .save (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch raw state).1)

theorem reference_core (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :
    (reference limit frame scratch raw physical).core=
      WordHashPhysicalCaller.raw WordHashCallerIR.saveCode (WordHashPhysicalStepEntry.enter limit frame scratch raw physical.core) := rfl

theorem output_frame (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) :
    (outputInput limit frame scratch raw physical).frame=(WordHashFlatABI.view (reference limit frame scratch raw physical).core.store).frame := rfl

theorem run_correct_cost (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width limit frame scratch raw state).1.current.control (reference limit frame scratch raw physical) ∧
    Cache width (run width limit frame scratch raw state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width limit frame scratch raw state).1 (outputInput limit frame scratch raw physical) ∧
    (run width limit frame scratch raw state).2≤bound := by
  have entered:=WordHashCommonBackendOwnedStepEnter.run_correct_cost width limit frame scratch raw state input physical h cache owned
  have saved:=WordHashCommonBackendOwnedRawCaller.captured_correct_cost width .save
    (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch raw state).1 input
    (enteredReference limit frame scratch raw physical) entered.1 entered.2.1 entered.2.2.1
  have fields:=run_fields width limit frame scratch raw state
  refine ⟨?_,?_,?_,?_⟩
  · rw [fields.1];exact saved.1
  · rw [fields.1];exact saved.2.1
  · rw [fields.1];exact saved.2.2.1
  · rw [fields.2];exact Nat.add_le_add entered.2.2.2 saved.2.2.2

theorem run_ready (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (ready : Ready width state) : Ready width (run width limit frame scratch raw state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width limit frame scratch raw state input physical h cache owned
  exact ⟨result.2.1,outputInput limit frame scratch raw physical,reference limit frame scratch raw physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedProducerPrefix
