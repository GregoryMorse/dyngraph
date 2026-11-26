module
public import WordHashCommonBackendOwnedSinglePut
public import WordHashCommonBackendOwnedSingleErase
public import WordHashCommonBackendOwnedMigrating

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedOutputHeap
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)

theorem put_heap (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSinglePut.outputInput base input physical).heap=
      (WordHashCommonBackendOwnedSinglePut.reference base input physical).core.store.heap :=
  congrArg (fun core : WordHashPhysicalStack.State dataWidth=>core.store.heap)
    (WordHashCommonBackendOwnedSingleBindings.put_finish_core dataWidth base input physical)

theorem erase_heap (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedSingleErase.outputInput base input physical).heap=
      (WordHashCommonBackendOwnedSingleErase.reference base input physical).core.store.heap :=
  congrArg (fun core : WordHashPhysicalStack.State dataWidth=>core.store.heap)
    (WordHashCommonBackendOwnedSingleBindings.erase_finish_core dataWidth base input physical)

theorem migrating_heap (dataWidth : Nat) (base : Word dataWidth) (edit : WordHashCommonBackendOwnedMigrating.Edit)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashCommonBackendOwnedMigrating.outputInput base edit input physical).heap=
      (WordHashCommonBackendOwnedMigrating.reference base edit input physical).core.store.heap := by
  have core:=WordHashCommonBackendOwnedFinishDual.reference_core dataWidth
    (WordHashCommonBackendOwnedMigrating.changedInput base edit input physical)
    (WordHashCommonBackendOwnedMigrating.changed base edit input physical)
  rw [(WordHashCommonBackendOwnedMigrating.changed_context dataWidth base edit input physical).1] at core
  exact congrArg (fun state : WordHashPhysicalStack.State dataWidth=>state.store.heap) core

end DynamicLexBFS.WordHashCommonBackendOwnedOutputHeap
