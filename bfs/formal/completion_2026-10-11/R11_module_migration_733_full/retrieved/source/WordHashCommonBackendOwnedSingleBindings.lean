module
public import WordHashCommonBackendOwnedSingleFrame
public import WordHashCommonBackendOwnedControlPut
public import WordHashCommonBackendOwnedControlErase
public import WordHashCommonBackendOwnedCallerContext
public import WordHashCommonBackendOwnedDualGuard
public import WordHashCommonBackendOwnedDualSuccess

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSingleBindings
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)

def placed {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedControlPut.reference base false retainedKey retainedValue input physical

def putPhysical {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalControl.put base.val input.limit input.frame false physical.oldHead physical.oldCount
    input.packet input.value input.next physical.core

theorem put_core (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : (placed base input physical).core=putPhysical base input physical :=
  WordHashCommonBackendOwnedControlPut.reference_core dataWidth base false retainedKey retainedValue
    True.intro True.intro input physical

theorem put_counters (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (placed base input physical).oldHead=WordHashPhysicalErase.headCount (placed base input physical).core ∧
    (placed base input physical).oldCount=WordHashPhysicalErase.liveCount (placed base input physical).core := ⟨rfl,rfl⟩

theorem put_finish_core (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSingleFrame.reference input (placed base input physical)).core=
      (WordHashPhysicalCore.finishPut input.frame (putPhysical base input physical)).core := by
  have hi:=WordHashCommonBackendOwnedSingleFrame.reference_core dataWidth input (placed base input physical)
  have counters:=put_counters dataWidth base input physical
  rw [counters.1,counters.2,put_core] at hi
  exact hi

theorem put_finish_frame (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSingleFrame.outputInput input (placed base input physical)).frame=
      (WordHashPhysicalCore.finishPut input.frame (putPhysical base input physical)).frame := by
  have hi:=WordHashCommonBackendOwnedSingleFrame.reference_frame dataWidth input (placed base input physical)
  have counters:=put_counters dataWidth base input physical
  rw [counters.1,counters.2,put_core] at hi
  exact hi

theorem put_accepted (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    Bool.not (WordHashCommonBackendOwnedDualGuard.missing (placed base input physical))=
      (WordHashPhysicalCore.finishPut input.frame (putPhysical base input physical)).accepted := by
  unfold WordHashCommonBackendOwnedDualGuard.missing
  rw [put_core]
  change (!decide ((WordHashPhysicalControl.returnedPacket (putPhysical base input physical)).answerTag.val=0))=
    (if (WordHashPhysicalControl.returnedPacket (putPhysical base input physical)).answerTag.val=0 then false else true)
  by_cases missing : (WordHashPhysicalControl.returnedPacket (putPhysical base input physical)).answerTag.val=0 <;> simp [missing]

def removed {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedControlErase.reference base false retainedKey input physical

def removedInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedControlErase.outputInput base false retainedKey input physical

def erasePhysical {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalErase.Outcome dataWidth :=
  WordHashPhysicalControl.erase base.val input.limit input.frame false physical.oldHead physical.oldCount
    input.packet input.value physical.core

theorem erase_core (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (removed base input physical).core=(erasePhysical base input physical).state :=
  WordHashCommonBackendOwnedControlErase.reference_core dataWidth base false retainedKey True.intro input physical

theorem erase_counters (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (removed base input physical).oldHead=(erasePhysical base input physical).heads ∧
    (removed base input physical).oldCount=(erasePhysical base input physical).lives :=
  WordHashCommonBackendOwnedControlErase.reference_counters dataWidth base false retainedKey True.intro input physical

theorem erase_finish_core (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSingleFrame.reference (removedInput base input physical) (removed base input physical)).core=
      (WordHashPhysicalCore.finishErase input.frame (erasePhysical base input physical)).core := by
  have hi:=WordHashCommonBackendOwnedSingleFrame.reference_core dataWidth (removedInput base input physical) (removed base input physical)
  have context:=WordHashCommonBackendOwnedCallerContext.erase_output_context dataWidth base false retainedKey input physical
  have counters:=erase_counters dataWidth base input physical
  have frame : (removedInput base input physical).frame=input.frame := context.1
  rw [frame,counters.1,counters.2,erase_core] at hi
  exact hi

theorem erase_finish_frame (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSingleFrame.outputInput (removedInput base input physical) (removed base input physical)).frame=
      (WordHashPhysicalCore.finishErase input.frame (erasePhysical base input physical)).frame := by
  have hi:=WordHashCommonBackendOwnedSingleFrame.reference_frame dataWidth (removedInput base input physical) (removed base input physical)
  have context:=WordHashCommonBackendOwnedCallerContext.erase_output_context dataWidth base false retainedKey input physical
  have counters:=erase_counters dataWidth base input physical
  have frame : (removedInput base input physical).frame=input.frame := context.1
  rw [frame,counters.1,counters.2,erase_core] at hi
  exact hi

end DynamicLexBFS.WordHashCommonBackendOwnedSingleBindings
