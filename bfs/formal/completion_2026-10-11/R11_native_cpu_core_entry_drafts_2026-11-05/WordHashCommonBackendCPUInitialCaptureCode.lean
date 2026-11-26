module
public import WordHashCommonBackendCPUInitialCounters
public import WordHashCommonBackendOwnedFrameCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialCaptureCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUProgram (Program logical Safe)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendOwnedFrameCapture (sources)

def code (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendCPUInitialInputCode.code dataWidth sources)
    (WordHashCommonBackendCPUProgram.ownedCopies dataWidth sources)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitialInputCode.code WordHashCommonBackendCPUProgram.ownedCopies
  WordHashCommonBackendOwnedCaller.copies WordHashCommonBackendIncomingBuild.profile

theorem effect_cost (dataWidth : Nat) (state : State dataWidth) :
    (logical (code dataWidth) state).1=(WordHashCommonBackendOwnedFrameCapture.run dataWidth state).1 ∧
      (logical (code dataWidth) state).2≤(WordHashCommonBackendOwnedFrameCapture.run dataWidth state).2 := by
  have first:=WordHashCommonBackendCPUInitialInputCode.effect_cost dataWidth sources state
  have later:=WordHashCommonBackendCPUProgram.owned_copies_logical dataWidth sources
    (WordHashCommonBackendCPUInitialInputCode.lift dataWidth state
      (WordHashCommonBackendIncomingBuild.profile dataWidth sources state.current.control.bank.bank).1)
  constructor
  · change (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth sources)
      (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth sources) state).1).1=_
    rw [first.1,later]
    rfl
  · change (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth sources) state).2+
      (logical (WordHashCommonBackendCPUProgram.ownedCopies dataWidth sources)
        (logical (WordHashCommonBackendCPUInitialInputCode.code dataWidth sources) state).1).2≤_
    rw [first.1,later]
    exact Nat.add_le_add_right first.2 _

theorem safe (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth state) physical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth state)) : Safe (code dataWidth) state :=
  ⟨WordHashCommonBackendCPUInitialInputCode.safe dataWidth sources state physical core cache,
    WordHashCommonBackendCPUProgram.owned_copies_safe dataWidth sources _⟩

theorem counters_same (dataWidth : Nat) (state : State dataWidth) :
    (WordHashCommonBackendOwnedFrameCapture.run dataWidth state).1.current.control.counters=state.current.control.counters := by
  unfold WordHashCommonBackendOwnedFrameCapture.run
  dsimp only
  rw [WordHashCommonBackendOwnedCaller.copies_current]
  rfl

end DynamicLexBFS.WordHashCommonBackendCPUInitialCaptureCode
