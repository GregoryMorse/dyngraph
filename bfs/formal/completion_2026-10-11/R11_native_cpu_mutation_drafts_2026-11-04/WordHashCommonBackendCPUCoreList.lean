module
public import WordHashCommonBackendCPUQuery
public import WordHashCommonBackendCPUStackLists
public import WordHashCommonBackendBankMutation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCoreList
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

def after (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackLists.compile dataWidth base source supported) (backend dataWidth logical)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem profile_ready (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).1.core.memory
      (after dataWidth base source supported logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base source supported logical))
      (WordHashPhysicalStack.run base.val source reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth base source supported logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).2≤448*source.length := by
  obtain ⟨address,value,full⟩:=original
  have actual:=WordHashCommonBackendCPUStackLists.correct_cost dataWidth base source supported physical logical
    represented ⟨reference,address,value⟩ full cache
  have specification:=WordHashCommonBackendCore.list_refines dataWidth base source supported (backend dataWidth logical)
    reference ⟨address,value,full⟩ cache
  refine ⟨actual.1,?_,?_,actual.2⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift];exact specification.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift];exact specification.2

theorem ready_state (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth base source supported state.val logical reference bank core cache
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨after dataWidth base source supported logical,WordHashPhysicalStack.run base.val source reference,
    actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val,ready_state dataWidth base source supported state⟩

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val).1=(run dataWidth base source supported state).val :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth base source supported state).val.core.memory (after dataWidth base source supported logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base source supported logical))
      (WordHashPhysicalStack.run base.val source reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth base source supported logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val).2≤448*source.length := by
  have actual:=profile_ready dataWidth base source supported state.val logical reference represented original cache
  rw [erasure] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUCoreList
