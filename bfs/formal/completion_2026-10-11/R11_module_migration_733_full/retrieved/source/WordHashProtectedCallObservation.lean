module
public import WordHashProtectedCallReference

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashProtectedCallObservation
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedProtectedCall (reference)

theorem agrees {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    let actual:=reference base kind args physical
    let expected:=WordHashPhysicalStepEntry.protectedCore base.val args.limit args.frame args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) physical.core
    actual.frame=expected.frame ∧ actual.accepted=expected.accepted ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→actual.core.store.heap a=expected.core.store.heap a := by
  have updated:=WordHashProtectedCallReference.called_refines base capacity kind args heap stack physical h memory geometry space
  have original:=WordHashPhysicalStepEntry.protected_core_refines base.val capacity args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) stack physical.core h memory geometry space
  have banks : 1+7*args.limit.val<2^width := by
    have past:=geometry.pastBanks;have fits:=geometry.fits;omega
  have newSemantic:=WordHashInteriorCoreCost.execute_result args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args)
    (WordHashProtectedCallReference.staged base args stack physical) geometry.literals banks
  have oldSemantic:=WordHashInteriorStepCost.protected_core_result args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) stack geometry.literals banks
  refine ⟨(updated.frame.trans (congrArg WordHashErasedResidentCore.Outcome.frame newSemantic)).trans
      (original.frame.trans (congrArg WordHashErasedResidentCore.Outcome.frame oldSemantic)).symm,
    (updated.accepted.trans (congrArg WordHashErasedResidentCore.Outcome.accepted newSemantic)).trans
      (original.accepted.trans (congrArg WordHashErasedResidentCore.Outcome.accepted oldSemantic)).symm,?_⟩
  intro a ha
  have newHeap:=(congrArg (fun ram=>ram a)
    (WordHashCommonBackendOwnedProtectedCall.reference_heap width base kind args physical)).trans
      ((updated.heap a ha).trans (congrArg (fun out=>out.heap a) newSemantic))
  have oldHeap:=(original.heap a ha).trans (congrArg (fun out=>out.heap a) oldSemantic)
  exact newHeap.trans oldHeap.symm

end DynamicLexBFS.WordHashProtectedCallObservation
