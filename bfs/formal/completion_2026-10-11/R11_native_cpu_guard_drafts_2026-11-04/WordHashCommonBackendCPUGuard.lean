module
public import WordHashCommonBackendCPUActionSetup
public import WordHashCommonBackendGuard
public import WordHashCommonBackendCPULookupStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUGuard
open WordHashLookupPacket (word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

def code (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register location))
    (.sequence (.instruction (.move (ordinary .x) (register (.extra .value))))
      (WordHashCommonBackendCPUMetadata.translate (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data literal))))

def after (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendOwnedCaller.State dataWidth :=
  lift dataWidth logical (WordHashCommonBackendGuard.profile dataWidth location literal comparison (backend dataWidth logical)).1.1

def profile (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let checked:=WordHashCommonBackendCPUTarget.execute
    (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendGuard.program dataWidth location literal)) physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (ordinary .x) (ordinary .y))) checked.1
  ((staged.1,WordHashCommonPrimitive.compare comparison (staged.1.core.registers .y) (staged.1.core.registers .z)),checked.2+staged.2+1)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem lowered (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth
      (WordHashCommonBackendGuard.program dataWidth location literal) (code dataWidth location literal) :=
  .sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register location))
    (.sequence (.read .value .x) (.core _))

theorem safe (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth location literal) logical :=
  ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth (.register location) logical cache,
    True.intro,WordHashCommonBackendCPUActionSetup.generate_safe dataWidth .y (.data literal) _⟩

theorem correct_cost (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendGuard.program dataWidth location literal)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendGuard.program dataWidth location literal)
        (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendGuard.program dataWidth location literal)) physical).2≤72 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth location literal)
    physical logical represented (safe dataWidth location literal logical cache)
  have source:=WordHashCommonBackendAtomic.source_count dataWidth (.register location) (backend dataWidth logical)
  have tail:=WordHashCommonBackendGuard.tail_count dataWidth literal
    (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth (.register location)) (backend dataWidth logical)).1
  have bound : (WordHashCommonBackendMachine.execute (WordHashCommonBackendGuard.program dataWidth location literal)
      (backend dataWidth logical)).2≤9 := by
    rw [WordHashCommonBackendGuard.program,WordHashCommonBackendMachine.sequence_count]
    omega
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)⟩

theorem ready (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (profile dataWidth location literal comparison physical).1.1.core.memory
      (after dataWidth location literal comparison logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth location literal comparison logical)) reference ∧
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (profile dataWidth location literal comparison physical).1.1.core.memory reference ∧
    Cache dataWidth (backend dataWidth (after dataWidth location literal comparison logical)) ∧
    (profile dataWidth location literal comparison physical).1.2=
      WordHashCommonBackendGuard.reference comparison (reference.store.registers location) (word dataWidth literal) ∧
    (profile dataWidth location literal comparison physical).2≤77 := by
  have checked:=correct_cost dataWidth location literal physical logical represented cache
  have source:=WordHashCommonBackendGuard.profile_correct dataWidth location literal comparison
    (backend dataWidth logical) reference original cache
  have stagedFacts:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth comparison .x .y
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendGuard.program dataWidth location literal)) physical).1
    (after dataWidth location literal comparison logical) checked.1
  have bank : Rep dataWidth (profile dataWidth location literal comparison physical).1.1.core.memory
      (after dataWidth location literal comparison logical) := by
    dsimp only [profile]
    rw [stagedFacts.1]
    exact checked.1
  have core : WordHashCommonBackendCore.CoreRep dataWidth
      (backend dataWidth (after dataWidth location literal comparison logical)) reference := by
    rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.1
  have cached : Cache dataWidth (backend dataWidth (after dataWidth location literal comparison logical)) := by
    rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.2.1
  refine ⟨bank,core,WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (after dataWidth location literal comparison logical) bank _ core,cached,?_,?_⟩
  · change WordHashCommonPrimitive.compare comparison _ _=_
    rw [stagedFacts.2.2,after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.2.2.1
  · change (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendGuard.program dataWidth location literal)) physical).2+_+1≤77
    rw [stagedFacts.2.1]
    have scalar (n : Nat) (bound : n≤72) : n+4+1≤77 := by omega
    exact scalar _ checked.2

theorem fuel_guard (dataWidth : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    (profile dataWidth (.argument .initialized) 0 .equal physical).1.2=
      decide ((WordHashInteriorLookup.fuel reference.store).val=0) := by
  have actual:=(ready dataWidth (.argument .initialized) 0 .equal physical logical represented reference original cache).2.2.2.2.1
  have zero : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  have equivalent (p q : Prop) [Decidable p] [Decidable q] (same : p↔q) : decide p=decide q := by
    by_cases holds : p <;> simp_all
  rw [actual]
  unfold WordHashCommonBackendGuard.reference
  apply equivalent
  rw [zero]
  rfl

theorem active_guard (dataWidth : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    (profile dataWidth (.packet false .control) 6 .less physical).1.2=
      WordHashInteriorStore.test WordHashWordLookupLoop.active reference.store :=
  (ready dataWidth (.packet false .control) 6 .less physical logical represented reference original cache).2.2.2.2.1

end DynamicLexBFS.WordHashCommonBackendCPUGuard
