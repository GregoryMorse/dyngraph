module
public import WordHashCommonBackendCPUPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUQuery
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPULookupRuntime.run dataWidth base (WordHashCommonBackendCPUPreparation.run dataWidth base true state hword)

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendPreparation.program dataWidth true)) state.val).2+
    (WordHashCommonBackendCPULookupLoop.profile dataWidth base (WordHashCommonBackendCPUPreparation.run dataWidth base true state hword)).2

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.query base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      charge dataWidth base state hword≤WordHashCommonROMNativeCall.allowance+295+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2 := by
  have prepared:=WordHashCommonBackendCPUPreparation.correct_cost dataWidth base true state hword logical reference represented original cache
  have searched:=WordHashCommonBackendCPULookupRuntime.correct_cost dataWidth base
    (WordHashCommonBackendCPUPreparation.run dataWidth base true state hword)
    (WordHashCommonBackendCPUPreparation.after dataWidth true state.val logical)
    (WordHashPhysicalKernels.prepareQuery base.val reference) prepared.1 prepared.2.1 prepared.2.2.1
  obtain ⟨following,bank,core,cached,bound⟩:=searched
  exact ⟨following,bank,core,cached,Nat.add_le_add prepared.2.2.2 bound⟩

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state hword).val.core.memory
      (WordHashPhysicalKernels.query base.val reference) ∧
    charge dataWidth base state hword≤WordHashCommonROMNativeCall.allowance+295+
      WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2 := by
  obtain ⟨following,bank,core,_,bound⟩:=correct_cost dataWidth base state hword logical reference represented original cache
  exact ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core,bound⟩

end DynamicLexBFS.WordHashCommonBackendCPUQuery
