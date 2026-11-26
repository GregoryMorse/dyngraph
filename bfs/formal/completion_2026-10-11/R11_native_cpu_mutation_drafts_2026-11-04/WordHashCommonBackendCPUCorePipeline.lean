module
public import WordHashCommonBackendCPUCoreCallback

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCorePipeline
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth entry (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state)

def charge (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback entry))
      (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state).val).2

def after (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth entry
    (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state).val
    (WordHashCommonBackendCPUCoreList.after dataWidth base source supported logical)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth base source supported entry state).val.core.memory (after dataWidth base source supported entry state logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base source supported entry state logical))
      (WordHashCommonBackendCPUCoreCallback.expected entry (WordHashPhysicalStack.run base.val source reference)) ∧
    Cache dataWidth (backend dataWidth (after dataWidth base source supported entry state logical)) ∧
    charge dataWidth base source supported entry state≤448*source.length+(WordHashCommonROMNativeCall.allowance+55) := by
  have loaded:=WordHashCommonBackendCPUCoreList.correct_cost dataWidth base source supported state logical reference represented original cache
  have called:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth entry
    (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state)
    (WordHashCommonBackendCPUCoreList.after dataWidth base source supported logical) _ loaded.1 loaded.2.1 loaded.2.2.1
  exact ⟨called.1,called.2.1,called.2.2.1,Nat.add_le_add loaded.2.2.2 called.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUCorePipeline
