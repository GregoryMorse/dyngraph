module
public import WordHashCommonBackendCPUCorePipeline
public import WordHashCommonBackendCPUSequence

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUQueryPipeline
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUQuery.run WordHashCommonBackendCPUQuery.charge
  WordHashCommonBackendCPUCorePipeline.run WordHashCommonBackendCPUCorePipeline.charge WordHashCommonBackendCPUCorePipeline.after
  WordHashCommonBackendCPUCoreCallback.expected

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let searched:=WordHashCommonBackendCPUQuery.run dataWidth base state hword
    ∃ following, Rep dataWidth (WordHashCommonBackendCPUCorePipeline.run dataWidth base source supported entry searched).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
        (WordHashCommonBackendCPUCoreCallback.expected entry (WordHashPhysicalStack.run base.val source (WordHashPhysicalKernels.query base.val reference))) ∧
      Cache dataWidth (backend dataWidth following) ∧
      WordHashCommonBackendCPUQuery.charge dataWidth base state hword+
        WordHashCommonBackendCPUCorePipeline.charge dataWidth base source supported entry searched≤
        (WordHashCommonROMNativeCall.allowance+295+WordHashCommonBackendCPULookupLoop.factor*
          (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2)+
          (448*source.length+(WordHashCommonROMNativeCall.allowance+55)) := by
  dsimp only
  generalize searched_eq : WordHashCommonBackendCPUQuery.run dataWidth base state hword = searched
  obtain ⟨view,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUQuery.correct_cost
    dataWidth base state hword logical reference represented original cache
  rw [searched_eq] at bank
  have called:=WordHashCommonBackendCPUCorePipeline.correct_cost dataWidth base source supported entry
    searched view (WordHashPhysicalKernels.query base.val reference) bank core cached
  exact ⟨WordHashCommonBackendCPUCorePipeline.after dataWidth base source supported entry searched view,
    called.1,called.2.1,called.2.2.1,Nat.add_le_add bounded called.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUQueryPipeline
