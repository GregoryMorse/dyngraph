module
public import WordHashCommonBackendCPUStoredCore
public import WordHashCommonBackendOperandPair

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOperandPair
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUActionSetup (copyCode sourceCode)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendPairGuard (meaning)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def prepareCode (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (sourceCode dataWidth left) (.sequence (copyCode dataWidth .value .address) (sourceCode dataWidth right))

def operandsCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra .address))))
    (.instruction (.move (ordinary .y) (register (.extra .value))))

def code (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (prepareCode dataWidth left right) (operandsCode dataWidth)

def sourceProgram (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) : WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (WordHashCommonBackendPairGuard.prepare dataWidth left right) (WordHashCommonBackendPairGuard.operands dataWidth)

def program (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  WordHashCommonBackendCPUTarget.compile (sourceProgram dataWidth left right)

theorem prepare_lowered (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) :
    Lowered dataWidth (WordHashCommonBackendPairGuard.prepare dataWidth left right) (prepareCode dataWidth left right) :=
  .sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left)
    (.sequence (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address)
      (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth right))

theorem operands_lowered (dataWidth : Nat) :
    Lowered dataWidth (WordHashCommonBackendPairGuard.operands dataWidth) (operandsCode dataWidth) :=
  .sequence (.read .address .x) (.read .value .y)

theorem lowered (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) :
    Lowered dataWidth (sourceProgram dataWidth left right) (code dataWidth left right) :=
  .sequence (prepare_lowered dataWidth left right) (operands_lowered dataWidth)

theorem operands_safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (operandsCode dataWidth) logical := ⟨True.intro,True.intro⟩

theorem prepare_safe (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (prepareCode dataWidth left right) logical := by
  have firstRef:=WordHashCommonBackendAtomic.source_refines dataWidth left (backend dataWidth logical) reference original cache
  have copyRef:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .address _ _ firstRef.1 firstRef.2
  let first:=(WordHashCommonBackendCPUProgram.logical (sourceCode dataWidth left) logical).1
  let second:=(WordHashCommonBackendCPUProgram.logical (copyCode dataWidth .value .address) first).1
  have firstEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left) logical
  have copyEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address) first
  have firstBackend : backend dataWidth first=
      (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth left) (backend dataWidth logical)).1 := by
    change backend dataWidth (WordHashCommonBackendCPUProgram.logical (sourceCode dataWidth left) logical).1=_
    rw [firstEffect.1,backend_lift]
  have secondCache : Cache dataWidth (backend dataWidth second) := by
    change Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical (copyCode dataWidth .value .address) first).1)
    rw [copyEffect.1,backend_lift,firstBackend]
    exact copyRef.2
  exact ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth left logical cache,
    WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .address first,
    WordHashCommonBackendCPUActionSetup.source_safe dataWidth right second secondCache⟩

theorem safe (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth left right) logical := by
  obtain ⟨address,value,rep⟩:=original
  exact ⟨prepare_safe dataWidth left right logical ⟨reference,address,value⟩ rep cache,operands_safe dataWidth _⟩

theorem source_run (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) (state : WordHashCommonBackendMachine.State dataWidth) :
    WordHashCommonBackendMachine.execute (sourceProgram dataWidth left right) state=
      WordHashCommonBackendOperandPair.run dataWidth left right state := rfl

theorem correct_cost (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendOperandPair.run dataWidth left right (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).2≤112 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth left right)
    physical logical represented (safe dataWidth left right logical reference original cache)
  rw [source_run] at actual
  have spec:=WordHashCommonBackendOperandPair.run_correct_cost dataWidth left right (backend dataWidth logical) reference original cache
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 spec.2.2.2.2)⟩

theorem ready (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=lift dataWidth logical (WordHashCommonBackendOperandPair.run dataWidth left right (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next) ⟨reference,meaning left reference,meaning right reference⟩ ∧
    Cache dataWidth (backend dataWidth next) ∧
    WordHashCommonBackendCPUShiftSuffix.Operands dataWidth next (meaning left reference) (meaning right reference) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).2≤112 := by
  have actual:=correct_cost dataWidth left right physical logical represented reference original cache
  have spec:=WordHashCommonBackendOperandPair.run_correct_cost dataWidth left right (backend dataWidth logical) reference original cache
  refine ⟨actual.1,spec.1,spec.2.1,?_,actual.2⟩
  unfold WordHashCommonBackendCPUShiftSuffix.Operands
  rw [backend_lift]
  with_unfolding_all exact ⟨spec.2.2.1,spec.2.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendCPUOperandPair
