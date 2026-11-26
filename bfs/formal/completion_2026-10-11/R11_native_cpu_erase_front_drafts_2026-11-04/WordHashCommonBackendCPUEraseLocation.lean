module
public import WordHashCommonBackendCPUFieldBump

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUEraseLocation
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendEraseStages (locationProgram)

def code (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.packet false .cursor)))
    (.sequence (WordHashCommonBackendCPUFieldBump.code dataWidth false .value)
      (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .cursor))

def after (dataWidth : Nat) (logical : State dataWidth) : State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute (locationProgram dataWidth) (backend dataWidth logical)).1

def raw (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (locationProgram dataWidth)) physical

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem lowered (dataWidth : Nat) : WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (locationProgram dataWidth) (code dataWidth) :=
  .sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register (.packet false .cursor)))
    (.sequence (WordHashCommonBackendCPUFieldBump.lowered dataWidth false .value)
      (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .cursor))

theorem safe (dataWidth : Nat) (logical : State dataWidth) (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth) logical :=
  ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth (.register (.packet false .cursor)) logical cache,
    WordHashCommonBackendCPUFieldBump.safe dataWidth false .value _,
    WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .cursor _⟩

theorem profile_correct_cost (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (locationProgram dataWidth)) physical).1.core.memory (after dataWidth logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical)) (WordHashPhysicalErase.located reference) ∧
      Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧ WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth logical (after dataWidth logical) ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (locationProgram dataWidth)) physical).2≤112 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth) physical logical bank (safe dataWidth logical cache)
  have source:=WordHashCommonBackendEraseStages.location_core dataWidth (backend dataWidth logical) reference core cache
  refine ⟨actual.1,?_,?_,rfl,?_⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.2.1
  · exact Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 source.2.2)

theorem erasure (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (locationProgram dataWidth)) physical).1=raw dataWidth physical :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth logical,WordHashPhysicalErase.located reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth := ⟨raw dataWidth state.val,ready dataWidth state⟩

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (run dataWidth state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalErase.located reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (locationProgram dataWidth)) state.val).2≤112 := by
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth logical,actual⟩

end DynamicLexBFS.WordHashCommonBackendCPUEraseLocation
