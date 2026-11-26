module
public import WordHashCommonBackendCPUBankMutation
public import WordHashCommonBackendBankGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPairGuard
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashInteriorUnlinkCost (Source)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def program (dataWidth : Nat) (left right : Source) : WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (WordHashCommonBackendPairGuard.prepare dataWidth left right) (WordHashCommonBackendPairGuard.operands dataWidth)

def code (dataWidth : Nat) (left right : Source) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth left)
    (.sequence (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)
      (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth right)))
    (.sequence (.instruction (.move (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUFields.register (.extra .address))))
      (.instruction (.move (WordHashCommonBackendCPUPrimitive.ordinary .y) (WordHashCommonBackendCPUFields.register (.extra .value)))))

def after (dataWidth : Nat) (left right : Source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute (program dataWidth left right) (backend dataWidth logical)).1

def profile (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let prepared:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth left right)) physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y))) prepared.1
  ((staged.1,WordHashCommonPrimitive.compare comparison (staged.1.core.registers .y) (staged.1.core.registers .z)),prepared.2+staged.2+1)

def raw (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool :=
  let prepared:=WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (program dataWidth left right)) physical
  let staged:=WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y))) prepared
  (staged,WordHashCommonPrimitive.compare comparison (staged.core.registers .y) (staged.core.registers .z))

theorem lowered (dataWidth : Nat) (left right : Source) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (program dataWidth left right) (code dataWidth left right) :=
  .sequence (.sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left)
    (.sequence (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address)
      (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth right)))
    (.sequence (.read .address .x) (.read .value .y))

theorem safe (dataWidth : Nat) (left right : Source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth left right) logical := by
  obtain ⟨address,value,full⟩:=original
  have sourced:=WordHashCommonBackendAtomic.source_refines dataWidth left (backend dataWidth logical) ⟨reference,address,value⟩ full cache
  have copied:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .address _ _ sourced.1 sourced.2
  have sourceEffect:=(WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left) logical).1
  have copyEffect:=(WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address)
    (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth left) logical).1).1
  refine ⟨⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth left logical cache,
    WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .address _,?_⟩,True.intro,True.intro⟩
  apply WordHashCommonBackendCPUActionSetup.source_safe
  rw [copyEffect,WordHashCommonBackendCPUSetupLowering.backend_lift,sourceEffect,
    WordHashCommonBackendCPUSetupLowering.backend_lift]
  exact copied.2

theorem program_count (dataWidth : Nat) (left right : Source) (state : WordHashCommonBackendMachine.State dataWidth) :
    (WordHashCommonBackendMachine.execute (program dataWidth left right) state).2≤14 := by
  have first:=WordHashCommonBackendPairGuard.prepare_count dataWidth left right state
  have second:=WordHashCommonBackendPairGuard.operands_count dataWidth
    (WordHashCommonBackendMachine.execute (WordHashCommonBackendPairGuard.prepare dataWidth left right) state).1
  rw [program,WordHashCommonBackendMachine.sequence_count]
  omega

theorem profile_ready (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (profile dataWidth left right comparison physical).1.1.core.memory (after dataWidth left right logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth left right logical)) reference ∧
    Cache dataWidth (backend dataWidth (after dataWidth left right logical)) ∧
    (profile dataWidth left right comparison physical).1.2=WordHashCommonBackendGuard.reference comparison
      (WordHashCommonBackendPairGuard.meaning left reference) (WordHashCommonBackendPairGuard.meaning right reference) ∧
    (profile dataWidth left right comparison physical).2≤117 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth left right)
    physical logical represented (safe dataWidth left right logical reference original cache)
  have specification:=WordHashCommonBackendPairGuard.profile_refines dataWidth left right comparison (backend dataWidth logical) reference original cache
  have staged:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth comparison .x .y
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth left right)) physical).1
    (after dataWidth left right logical) actual.1
  have bank : Rep dataWidth (profile dataWidth left right comparison physical).1.1.core.memory (after dataWidth left right logical) := by
    dsimp only [profile]
    rw [staged.1]
    exact actual.1
  refine ⟨bank,?_,?_,?_,?_⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.2.1
  · change WordHashCommonPrimitive.compare comparison _ _=_
    rw [staged.2.2,after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.2.2.1
  · change (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth left right)) physical).2+_+1≤117
    rw [staged.2.1]
    have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (program_count dataWidth left right (backend dataWidth logical)))
    omega

theorem erasure (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (profile dataWidth left right comparison physical).1=raw dataWidth left right comparison physical := by
  simp only [profile,raw,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem ready_state (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth left right comparison state.val).1 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth left right comparison state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth left right logical,reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) : Live dataWidth × Bool :=
  (⟨(raw dataWidth left right comparison state.val).1,ready_state dataWidth left right comparison state⟩,
    (raw dataWidth left right comparison state.val).2)

def charge (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) : Nat :=
  (profile dataWidth left right comparison state.val).2

def missing (dataWidth : Nat) (state : Live dataWidth) := run dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state
def room (dataWidth : Nat) (state : Live dataWidth) := run dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state
def missingCharge (dataWidth : Nat) (state : Live dataWidth) := charge dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state
def roomCharge (dataWidth : Nat) (state : Live dataWidth) := charge dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state

theorem correct_cost (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth left right comparison state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      (run dataWidth left right comparison state).2=WordHashCommonBackendGuard.reference comparison
        (WordHashCommonBackendPairGuard.meaning left reference) (WordHashCommonBackendPairGuard.meaning right reference) ∧
      charge dataWidth left right comparison state≤117 := by
  have actual:=profile_ready dataWidth left right comparison state.val logical reference represented original cache
  rw [erasure] at actual
  exact ⟨after dataWidth left right logical,actual⟩

theorem missing_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (missing dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      (missing dataWidth state).2=WordHashInteriorStore.test WordHashWordPut.missing reference.store ∧ missingCharge dataWidth state≤117 := by
  have actual:=correct_cost dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state logical reference represented original cache
  rw [WordHashCommonBackendBankGuard.missing_meaning] at actual
  exact actual

theorem room_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (room dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      (room dataWidth state).2=WordHashInteriorStore.test WordHashWordPut.room reference.store ∧ roomCharge dataWidth state≤117 := by
  have actual:=correct_cost dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state logical reference represented original cache
  rw [WordHashCommonBackendBankGuard.room_meaning] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUPairGuard
