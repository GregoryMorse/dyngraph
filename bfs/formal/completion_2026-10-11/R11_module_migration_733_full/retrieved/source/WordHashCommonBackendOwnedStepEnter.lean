module
public import WordHashCommonBackendOwnedArguments
public import WordHashCommonBackendOwnedIngress
public import WordHashPhysicalStepEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedStepEnter
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def args {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) :
    WordHashCommonBackendOwnedArguments.Arguments width := ⟨limit,frame,scratch,word width 0,raw,word width 0⟩

def reference {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalControl.State width :=
  {physical with core:=WordHashPhysicalStepEntry.enter limit frame scratch raw physical.core}

def join {S : Type} (before after : S×Nat) : S×Nat := (after.1,before.2+after.2)

theorem join_fields {S : Type} (before after : S×Nat) :
    (join before after).1=after.1 ∧ (join before after).2=before.2+after.2 := ⟨rfl,rfl⟩

def run (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    State width×Nat :=
  let prepared:=WordHashCommonBackendOwnedArguments.prepare width (args limit frame scratch raw) state
  let entered:=WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.program prepared.1
  join prepared entered

attribute [local irreducible] WordHashCommonBackendOwnedArguments.prepare WordHashCommonBackendOwnedIngress.run

theorem run_fields (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width) (state : State width) :
    let prepared:=WordHashCommonBackendOwnedArguments.prepare width (args limit frame scratch raw) state
    let entered:=WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.program prepared.1
    (run width limit frame scratch raw state).1=entered.1 ∧ (run width limit frame scratch raw state).2=prepared.2+entered.2 :=
  join_fields (WordHashCommonBackendOwnedArguments.prepare width (args limit frame scratch raw) state)
    (WordHashCommonBackendOwnedIngress.run width WordHashCallerIngress.program
      (WordHashCommonBackendOwnedArguments.prepare width (args limit frame scratch raw) state).1)

theorem run_correct_cost (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width limit frame scratch raw state).1.current.control (reference limit frame scratch raw physical) ∧
    Cache width (run width limit frame scratch raw state).1.current.control.bank.bank.backend ∧
    OwnedRep (run width limit frame scratch raw state).1 input ∧ (run width limit frame scratch raw state).2≤648 := by
  have prepared:=WordHashCommonBackendOwnedArguments.prepare_correct_cost width (args limit frame scratch raw) state input physical h cache owned
  have entered:=WordHashCommonBackendOwnedIngress.run_correct_cost width WordHashCallerIngress.program
    (WordHashCommonBackendOwnedArguments.prepare width (args limit frame scratch raw) state).1 input
    (WordHashCommonBackendOwnedArguments.input (args limit frame scratch raw) physical.core.store.heap) physical
    prepared.1 prepared.2.1 prepared.2.2.1 prepared.2.2.2.1
  have same : WordHashCommonBackendOwnedIngress.reference WordHashCallerIngress.program
      (WordHashCommonBackendOwnedArguments.input (args limit frame scratch raw) physical.core.store.heap) physical=
      reference limit frame scratch raw physical := rfl
  rw [same] at entered
  have fields:=run_fields width limit frame scratch raw state
  refine ⟨?_,?_,?_,?_⟩
  · rw [fields.1];exact entered.1
  · rw [fields.1];exact entered.2.1
  · rw [fields.1];exact entered.2.2.1
  · rw [fields.2]
    have count:=entered.2.2.2.2
    rw [WordHashCallerIngress.program_length] at count
    exact Nat.add_le_add prepared.2.2.2.2 count

theorem run_ready (width : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (state : State width) (ready : Ready width state) : Ready width (run width limit frame scratch raw state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width limit frame scratch raw state input physical h cache owned
  exact ⟨result.2.1,input,reference limit frame scratch raw physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedStepEnter
