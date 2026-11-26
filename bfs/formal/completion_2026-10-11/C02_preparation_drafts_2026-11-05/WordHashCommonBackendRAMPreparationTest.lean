module
public import WordHashCommonBackendRAMWordContinuation
public import WordHashCommonBackendCPUPreparationTest

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationTest
open WordHashCommonBackendRAMWordTransfer (Program profile lift)
open WordHashCommonBackendRAMOutputMachine (Registers)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashInteriorUnlinkCost (Source)
open WordHashCallerIR (Location)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUComputedGuard.run WordHashCommonBackendCPUOwnedGuard.run

-- C02-B/B2: the dense test executes the original multiply-and-compare prefix.
def native (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) :
    WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendCPUComputedGuard.body dataWidth subtract other left right))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .y) (WordHashCommonBackendCPUPrimitive.ordinary .x)))

def computed (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth) : Program dataWidth :=
  lift (.cpu (native dataWidth subtract other left right)
    (.branch comparison .y .z (.stop true) (.stop false))) yes no

def code (dataWidth : Nat) (condition : WordHashInteriorPreparation.Test)
    (yes no : Program dataWidth) : Program dataWidth :=
  match condition with
  | .dense => computed dataWidth false (.register (.frame .current .oldCapacity))
      (.literal 4) (.frame .current .count) .less yes no
  | condition => WordHashCommonBackendRAMProducerStages.guard dataWidth
      (WordHashCommonBackendCPUPreparationTest.operands condition).1
      (WordHashCommonBackendCPUPreparationTest.operands condition).2.1
      (WordHashCommonBackendCPUPreparationTest.operands condition).2.2 yes no

theorem computed_observe (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location)
    (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) :
    WordHashCommonBackendRAMWordBranch.observe dataWidth (native dataWidth subtract other left right) comparison state.val=
      (((WordHashCommonBackendCPUComputedGuard.run dataWidth subtract other left right comparison state).1.val,
        (WordHashCommonBackendCPUComputedGuard.run dataWidth subtract other left right comparison state).2),
        WordHashCommonBackendCPUComputedGuard.charge dataWidth subtract other left right comparison state) := by
  have measured : WordHashCommonBackendRAMWordBranch.observe dataWidth
      (native dataWidth subtract other left right) comparison state.val=
      WordHashCommonBackendCPUComputedGuard.profile dataWidth subtract other left right comparison state.val := by
    rfl
  rw [measured]
  unfold WordHashCommonBackendCPUComputedGuard.run WordHashCommonBackendCPUComputedGuard.charge
  apply Prod.ext
  · exact WordHashCommonBackendCPUComputedGuard.erasure dataWidth subtract other left right comparison state.val
  · rfl

theorem computed_profile (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth)
    (state : Live dataWidth) (registers : Registers dataWidth) :
    profile (computed dataWidth subtract other left right comparison yes no) ⟨state.val,registers⟩=
      let tested:=WordHashCommonBackendCPUComputedGuard.run dataWidth subtract other left right comparison state
      let tail:=if tested.2 then profile yes ⟨tested.1.val,registers⟩ else profile no ⟨tested.1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUComputedGuard.charge dataWidth subtract other left right comparison state+tail.2) := by
  rw [computed,WordHashCommonBackendRAMWordTransfer.lift_profile,
    WordHashCommonBackendRAMDecisionStages.guard_template,computed_observe]
  cases flag : (WordHashCommonBackendCPUComputedGuard.run dataWidth subtract other left right comparison state).2 <;>
    simp only [WordHashCommonBackendRAMDecisionStages.chooseProfile,flag,Bool.false_eq_true,ite_false,ite_true,
      WordHashCommonBackendRAMOutputProgram.profile]
  all_goals
    apply Prod.ext
    · rfl
    · omega

theorem test_profile (dataWidth : Nat) (condition : WordHashInteriorPreparation.Test)
    (yes no : Program dataWidth) (state : Live dataWidth) (registers : Registers dataWidth) :
    profile (code dataWidth condition yes no) ⟨state.val,registers⟩=
      let tested:=WordHashCommonBackendCPUPreparationTest.run dataWidth condition state
      let tail:=if tested.2 then profile yes ⟨tested.1.val,registers⟩ else profile no ⟨tested.1.val,registers⟩
      (tail.1,WordHashCommonBackendCPUPreparationTest.charge dataWidth condition state+tail.2) := by
  cases condition with
  | dense => exact computed_profile dataWidth false _ _ _ .less yes no state registers
  | full => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | smallDouble => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | low => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | same => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | positive => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | exceeds => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | firstFree => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers
  | secondFree => exact WordHashCommonBackendRAMProducerStages.guard_profile dataWidth _ _ _ yes no state registers

end DynamicLexBFS.WordHashCommonBackendRAMPreparationTest
