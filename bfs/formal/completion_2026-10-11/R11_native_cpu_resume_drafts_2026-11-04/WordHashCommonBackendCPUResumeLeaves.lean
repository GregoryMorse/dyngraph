module
public import WordHashCommonBackendCPUUnlinkDescent

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUResumeLeaves
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

theorem list_stable (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUCoreList.after dataWidth base source supported logical) := rfl

theorem list_correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (WordHashCommonBackendCPUCoreList.run dataWidth base source supported state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalStack.run base.val source reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendStackLists.compile dataWidth base source supported)) state.val).2≤448*source.length := by
  have actual:=WordHashCommonBackendCPUCoreList.correct_cost dataWidth base source supported state logical reference bank core cache
  exact ⟨WordHashCommonBackendCPUCoreList.after dataWidth base source supported logical,actual.1,actual.2.1,actual.2.2.1,list_stable _ _ _ _ _,actual.2.2.2⟩

theorem guard_meaning (dataWidth : Nat) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .cursor)) reference)
      (WordHashCommonBackendPairGuard.meaning (.saved .next) reference)=
        decide ((reference.store.registers (.packet false .cursor)).val=reference.saved.next.val) := rfl

end DynamicLexBFS.WordHashCommonBackendCPUResumeLeaves
