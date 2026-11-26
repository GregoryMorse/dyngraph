module
public import WordHashCommonBackendOwnedInitializeRaw
public import WordHashCommonBackendOwnedInitializeReturn
public import WordHashCommonBackendOwnedStepEnter

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedInitializeFull
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def enteredReference {width : Nat} (limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (physical : WordHashPhysicalControl.State width) := WordHashCommonBackendOwnedStepEnter.reference limit frame scratch draw physical

def initializedReference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedInitializeRaw.reference base frame draw (enteredReference limit frame scratch draw physical)

def reference {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  let initialized:=initializedReference base limit frame scratch draw physical
  (WordHashCommonBackendOwnedInitializeReturn.reference initialized.2 input initialized.1,initialized.2)

def outputInput {width : Nat} (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendIncomingBuild.input (reference base limit frame scratch draw input physical).1.core

def run (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (state : State width) : (State width×Frame width)×Nat :=
  let entered:=WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state
  let initialized:=WordHashCommonBackendOwnedInitializeRaw.run width base frame draw entered.1
  let returned:=WordHashCommonBackendOwnedInitializeReturn.run width initialized.1.2 initialized.1.1
  ((returned.1,initialized.1.2),entered.2+initialized.2+returned.2)

def bound : Nat := 648+WordHashCommonBackendOwnedInitializeRaw.bound+WordHashCommonBackendOwnedInitializeReturn.bound

attribute [local irreducible] WordHashCommonBackendOwnedStepEnter.run WordHashCommonBackendOwnedInitializeRaw.run
  WordHashCommonBackendOwnedInitializeReturn.run

theorem run_fields (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (state : State width) :
    let entered:=WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state
    let initialized:=WordHashCommonBackendOwnedInitializeRaw.run width base frame draw entered.1
    let returned:=WordHashCommonBackendOwnedInitializeReturn.run width initialized.1.2 initialized.1.1
    (run width base limit frame scratch draw state).1.1=returned.1 ∧
    (run width base limit frame scratch draw state).1.2=initialized.1.2 ∧
    (run width base limit frame scratch draw state).2=entered.2+initialized.2+returned.2 := by
  let entered:=WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state
  let initialized:=WordHashCommonBackendOwnedInitializeRaw.run width base frame draw entered.1
  let returned:=WordHashCommonBackendOwnedInitializeReturn.run width initialized.1.2 initialized.1.1
  exact WordHashCommonBackendOwnedPreparation.join_fields entered initialized returned

section
attribute [local irreducible] WordHashCommonBackendOwnedInitializeRaw.reference WordHashPhysicalInitialize.raw

theorem reference_actual (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) :
    ((reference base limit frame scratch draw input physical).1.core,(reference base limit frame scratch draw input physical).2)=
      (WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core,
        (WordHashPhysicalInitialize.raw base.val draw frame (WordHashPhysicalStepEntry.enter limit frame scratch draw physical.core)).frame) := by
  let initialized:=initializedReference base limit frame scratch draw physical
  have actual:=WordHashCommonBackendOwnedInitializeRaw.reference_actual width base frame draw
    (enteredReference limit frame scratch draw physical)
  have returned:=WordHashCommonBackendOwnedInitializeReturn.reference_output width initialized.2 input initialized.1
  have compatible:=WordHashPhysicalFinishFrame.output_congr width input.limit limit input.packet scratch input.value draw
    initialized.2 initialized.2 rfl initialized.1.core
  have core : (reference base limit frame scratch draw input physical).1.core=
      WordHashPhysicalCaller.raw WordHashCallerIR.returnCode (WordHashPhysicalStep.output limit scratch draw initialized.2 initialized.1.core) :=
    returned.trans (congrArg (WordHashPhysicalCaller.raw WordHashCallerIR.returnCode) compatible)
  have paired:=congrArg (fun pair : WordHashPhysicalStack.State width×Frame width=>
    (WordHashPhysicalCaller.raw WordHashCallerIR.returnCode (WordHashPhysicalStep.output limit scratch draw pair.2 pair.1),pair.2)) actual
  exact (congrArg (fun state : WordHashPhysicalStack.State width=>(state,initialized.2)) core).trans paired
end

theorem run_correct_cost (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width base limit frame scratch draw state).1.1.current.control (reference base limit frame scratch draw input physical).1 ∧
    Cache width (run width base limit frame scratch draw state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width base limit frame scratch draw state).1.1 (outputInput base limit frame scratch draw input physical) ∧
    (run width base limit frame scratch draw state).1.2=(reference base limit frame scratch draw input physical).2 ∧
    (run width base limit frame scratch draw state).2≤bound := by
  have entered:=WordHashCommonBackendOwnedStepEnter.run_correct_cost width limit frame scratch draw state input physical h cache owned
  have initialized:=WordHashCommonBackendOwnedInitializeRaw.run_correct_cost width base frame draw
    (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state).1 input
    (enteredReference limit frame scratch draw physical) entered.1 entered.2.1 entered.2.2.1 hword
  have returned:=WordHashCommonBackendOwnedInitializeReturn.run_correct_cost width
    (WordHashCommonBackendOwnedInitializeRaw.run width base frame draw (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state).1).1.2
    (WordHashCommonBackendOwnedInitializeRaw.run width base frame draw (WordHashCommonBackendOwnedStepEnter.run width limit frame scratch draw state).1).1.1
    input (initializedReference base limit frame scratch draw physical).1 initialized.1 initialized.2.1 initialized.2.2.1
  have frameEq:=initialized.2.2.2.1
  rw [frameEq] at returned
  have fields:=run_fields width base limit frame scratch draw state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1,frameEq];exact returned.1
  · rw [fields.1,frameEq];exact returned.2.1
  · rw [fields.1,frameEq];exact returned.2.2.1
  · rw [fields.2.1];exact frameEq
  · rw [fields.2.2,frameEq]
    exact Nat.add_le_add (Nat.add_le_add entered.2.2.2 initialized.2.2.2.2) returned.2.2.2

theorem run_ready (width : Nat) (base limit : Word width) (frame : Frame width) (scratch : Packet width) (draw : Word width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit frame scratch draw state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width base limit frame scratch draw state input physical h cache owned hword
  exact ⟨result.2.1,outputInput base limit frame scratch draw input physical,(reference base limit frame scratch draw input physical).1,result.1,result.2.2.1⟩
end DynamicLexBFS.WordHashCommonBackendOwnedInitializeFull
