module
public import WordHashCommonBackendOwnedFinishDual

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSingleFrame
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendOwnedFrame.run
  WordHashCommonBackendOwnedFrame.bound WordHashCommonBackendOwnedCaller.build

def reference {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedFrame.reference .single input physical

def outputInput {dataWidth : Nat} (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendIncomingBuild.input (reference input physical).core

theorem reference_core (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference input physical).core=(WordHashPhysicalFrame.single input.frame physical.oldHead physical.oldCount physical.core).core :=
  WordHashCommonBackendOwnedFrame.single_exact dataWidth input physical

theorem reference_frame (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (outputInput input physical).frame=(WordHashPhysicalFrame.single input.frame physical.oldHead physical.oldCount physical.core).frame := rfl

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let installed:=WordHashCommonBackendOwnedFrame.run dataWidth .single state
  let captured:=WordHashCommonBackendOwnedCaller.build dataWidth installed.1
  (captured.1,installed.2+captured.2)

def bound : Nat := WordHashCommonBackendOwnedFrame.bound+203

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth state).1.current.control (reference input physical) ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput input physical) ∧ (run dataWidth state).2≤bound := by
  have hi:=WordHashCommonBackendOwnedFrame.run_correct_cost dataWidth .single state input physical h cache owned
  have hc:=WordHashCommonBackendOwnedFinishDual.capture_correct_cost dataWidth
    (WordHashCommonBackendOwnedFrame.run dataWidth .single state).1 (reference input physical) hi.1 hi.2.1
  exact ⟨hc.1,hc.2.1,hc.2.2.1,Nat.add_le_add hi.2.2.2 hc.2.2.2⟩

theorem complete_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    WordHashCommonBackendCore.CoreRep dataWidth (run dataWidth state).1.current.control.bank.bank.backend
      (WordHashPhysicalFrame.single input.frame physical.oldHead physical.oldCount physical.core).core ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput input physical) ∧
    (outputInput input physical).frame=(WordHashPhysicalFrame.single input.frame physical.oldHead physical.oldCount physical.core).frame ∧
    (run dataWidth state).2≤bound := by
  have hp:=run_correct_cost dataWidth state input physical h cache owned
  have core:=hp.1.1
  rw [reference_core] at core
  exact ⟨core,hp.2.1,hp.2.2.1,reference_frame dataWidth input physical,hp.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth state input physical h cache owned
  exact ⟨hp.2.1,outputInput input physical,reference input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedSingleFrame
