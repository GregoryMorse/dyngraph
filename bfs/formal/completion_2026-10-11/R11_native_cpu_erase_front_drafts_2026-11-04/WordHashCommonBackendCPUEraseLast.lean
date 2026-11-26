module
public import WordHashCommonBackendCPUEraseGuards

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUEraseLast
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

def program (dataWidth : Nat) : WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (WordHashCommonBackendPairGuard.prepare dataWidth .cursor (.register (.context .live)))
    (.sequence (WordHashCommonBackendActions.bump dataWidth false .value) (WordHashCommonBackendPairGuard.operands dataWidth))

def prepareCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth .cursor)
    (.sequence (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)
      (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.context .live))))

def code (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (prepareCode dataWidth)
    (.sequence (WordHashCommonBackendCPUFieldBump.code dataWidth false .value)
      (.sequence (.instruction (.move (ordinary .x) (register (.extra .address))))
        (.instruction (.move (ordinary .y) (register (.extra .value))))))

def after (dataWidth : Nat) (logical : State dataWidth) : State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute (program dataWidth) (backend dataWidth logical)).1

def profile (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let prepared:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth)) physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))) prepared.1
  ((staged.1,WordHashCommonPrimitive.compare .equal (staged.1.core.registers .y) (staged.1.core.registers .z)),prepared.2+staged.2+1)

def raw (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool :=
  let prepared:=WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (program dataWidth)) physical
  let staged:=WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .x) (ordinary .y))) prepared
  (staged,WordHashCommonPrimitive.compare .equal (staged.core.registers .y) (staged.core.registers .z))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem lowered (dataWidth : Nat) : WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (program dataWidth) (code dataWidth) :=
  .sequence (.sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth .cursor)
    (.sequence (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address)
      (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register (.context .live)))))
    (.sequence (WordHashCommonBackendCPUFieldBump.lowered dataWidth false .value) (.sequence (.read .address .x) (.read .value .y)))

theorem safe (dataWidth : Nat) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth) logical :=
  ⟨(WordHashCommonBackendCPUPairGuard.safe dataWidth .cursor (.register (.context .live)) logical reference core cache).1,
    WordHashCommonBackendCPUFieldBump.safe dataWidth false .value _,True.intro,True.intro⟩

theorem source_state (dataWidth : Nat) (logical : WordHashCommonBackendMachine.State dataWidth) :
    (WordHashCommonBackendMachine.execute (program dataWidth) logical).1=(WordHashCommonBackendEraseStages.lastProfile dataWidth logical).1.1 := by
  unfold program WordHashCommonBackendEraseStages.lastProfile
  generalize WordHashCommonBackendPairGuard.prepare dataWidth .cursor (.register (.context .live))=first
  generalize WordHashCommonBackendActions.bump dataWidth false .value=second
  generalize WordHashCommonBackendPairGuard.operands dataWidth=third
  rw [WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]

theorem source_count (dataWidth : Nat) (logical : WordHashCommonBackendMachine.State dataWidth) :
    (WordHashCommonBackendMachine.execute (program dataWidth) logical).2+1=(WordHashCommonBackendEraseStages.lastProfile dataWidth logical).2 := by
  simp only [program,WordHashCommonBackendEraseStages.lastProfile,WordHashCommonBackendMachine.sequence_count,
    Nat.add_assoc]

attribute [local irreducible] WordHashCommonBackendMachine.execute WordHashCommonBackendCPUTarget.execute

theorem profile_correct_cost (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth physical.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (profile dataWidth physical).1.1.core.memory (after dataWidth logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧ WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth logical (after dataWidth logical) ∧
      (profile dataWidth physical).1.2=WordHashPhysicalErase.isLast reference ∧ (profile dataWidth physical).2≤173 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth) physical logical bank (safe dataWidth logical reference core cache)
  have specification:=WordHashCommonBackendEraseStages.last_profile_refines dataWidth (backend dataWidth logical) reference core cache
  have staged:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth .equal .x .y
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth)) physical).1 (after dataWidth logical) actual.1
  have represented : Rep dataWidth (profile dataWidth physical).1.1.core.memory (after dataWidth logical) := by
    dsimp only [profile]
    rw [staged.1]
    exact actual.1
  refine ⟨represented,?_,?_,rfl,?_,?_⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift,source_state]
    exact specification.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift,source_state]
    exact specification.2.1
  · change WordHashCommonPrimitive.compare .equal _ _=_
    rw [staged.2.2,after,WordHashCommonBackendCPUSetupLowering.backend_lift,source_state]
    exact specification.2.2.1
  · change (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (program dataWidth)) physical).2+_+1≤173
    rw [staged.2.1]
    have oldBound:=specification.2.2.2
    rw [←source_count] at oldBound
    have summed (a b : Nat) (first : a≤8*b) (second : b+1≤22) : a+4+1≤173 := by
      as_aux_lemma => omega
    exact summed _ _ actual.2 oldBound

theorem erasure (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (profile dataWidth physical).1=raw dataWidth physical := by
  simp only [profile,raw,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem ready (dataWidth : Nat) (state : Live dataWidth) : WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth state.val).1 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth logical,reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  (⟨(raw dataWidth state.val).1,ready dataWidth state⟩,(raw dataWidth state.val).2)

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (run dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth logical following ∧
      (run dataWidth state).2=WordHashPhysicalErase.isLast reference ∧ (profile dataWidth state.val).2≤173 := by
  have actual:=profile_correct_cost dataWidth state.val logical reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth logical,actual⟩

end DynamicLexBFS.WordHashCommonBackendCPUEraseLast
