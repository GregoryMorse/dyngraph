module
public import WordHashCommonBackendOwnedEntryStages

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendControlState (Rep)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.boot
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedFrame.bound
  WordHashCommonBackendOwnedFrameCapture.run WordHashCommonBackendControlInit.boot
  run

theorem output_preserves_operands (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (outputInput physical).packet=(WordHashCommonBackendIncomingBuild.input physical).packet ∧
    (outputInput physical).limit=(WordHashCommonBackendIncomingBuild.input physical).limit ∧
    (outputInput physical).fuel=(WordHashCommonBackendIncomingBuild.input physical).fuel ∧
    (outputInput physical).value=(WordHashCommonBackendIncomingBuild.input physical).value ∧
    (outputInput physical).next=(WordHashCommonBackendIncomingBuild.input physical).next :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem output_frame (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (outputInput physical).frame=(reference physical).frame := rfl

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (run dataWidth state).1.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core) ∧
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1 (outputInput physical) ∧ (run dataWidth state).2≤bound := by
  exact ⟨state_correct dataWidth state physical h cache,cache_correct dataWidth state physical h cache,
    owned_correct dataWidth state physical h cache,count_correct dataWidth state physical h cache⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth state).1 := by
  have hp:=run_correct_cost dataWidth state physical h cache
  exact ⟨hp.2.1,outputInput physical,
    WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry
