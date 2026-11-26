module
public import WordHashCommonBackendCPUOwnedTransfer
public import WordHashCommonBackendOwnedOutputHeap

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreSpec
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

structure Spec (dataWidth : Nat) (actual : Live dataWidth × Bool) (expected : WordHashPhysicalCore.Outcome dataWidth) (saved : Input dataWidth) : Prop where
  represented : ∃ physical,Result dataWidth actual.1 saved physical ∧ physical.core=expected.core
  frame : saved.frame=expected.frame
  heap : saved.heap=expected.core.store.heap
  accepted : actual.2=expected.accepted

theorem of_result (dataWidth : Nat) (actual : Live dataWidth × Bool) (expected : WordHashPhysicalCore.Outcome dataWidth)
    (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (represented : Result dataWidth actual.1 saved physical) (core : physical.core=expected.core)
    (frame : saved.frame=expected.frame) (heap : saved.heap=expected.core.store.heap) (accepted : actual.2=expected.accepted) :
    Spec dataWidth actual expected saved := ⟨⟨physical,represented,core⟩,frame,heap,accepted⟩

theorem valid (dataWidth : Nat) (actual : Live dataWidth × Bool) (expected : WordHashPhysicalCore.Outcome dataWidth)
    (saved : Input dataWidth) (correct : Spec dataWidth actual expected saved) : Valid dataWidth actual.1 := by
  obtain ⟨physical,represented,_⟩:=correct.represented
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth actual.1 saved physical represented

theorem stored_core (dataWidth : Nat) (actual : Live dataWidth × Bool) (expected : WordHashPhysicalCore.Outcome dataWidth)
    (saved : Input dataWidth) (correct : Spec dataWidth actual expected saved) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth actual.1.val.core.memory expected.core := by
  obtain ⟨physical,⟨view,bank,control,_,_⟩,core⟩:=correct.represented
  have actualCore:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ view bank physical.core control.1
  rw [core] at actualCore
  exact actualCore

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCoreSpec
