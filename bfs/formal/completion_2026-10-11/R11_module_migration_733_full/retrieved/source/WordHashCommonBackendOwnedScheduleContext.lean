module
public import WordHashCommonBackendOwnedScheduledPut
public import WordHashCommonBackendOwnedScheduledErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedScheduleContext
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCallerContext (SameContext)

theorem put_output (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedScheduledPut.outputInput base input physical) := by
  have first:=WordHashCommonBackendOwnedCallerContext.dual_output_context dataWidth base input physical
  unfold WordHashCommonBackendOwnedScheduledPut.outputInput WordHashCommonBackendOwnedScheduledPut.finishInput
  split
  · exact first
  · have rest:=WordHashCommonBackendOwnedBatch.output_context dataWidth base 4
      (WordHashCommonBackendOwnedDual.outputInput base input physical)
      (WordHashCommonBackendOwnedScheduledPut.edited base input physical).state
    exact ⟨rest.1.trans first.1,rest.2.1.trans first.2.1,rest.2.2.trans first.2.2⟩

theorem erase_output (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    SameContext input (WordHashCommonBackendOwnedScheduledErase.outputInput base input physical) := by
  have first:=WordHashCommonBackendOwnedScheduledErase.erased_context dataWidth base input physical
  have rest:=WordHashCommonBackendOwnedBatch.output_context dataWidth base 4
    (WordHashCommonBackendOwnedScheduledErase.afterInput base input physical)
    (WordHashCommonBackendOwnedScheduledErase.erased base input physical)
  exact ⟨rest.1.trans first.1,rest.2.1.trans first.2.1,rest.2.2.trans first.2.2⟩

end DynamicLexBFS.WordHashCommonBackendOwnedScheduleContext
