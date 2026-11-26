module
public import WordHashCommonBackendCPUStackOps
public import WordHashCommonBackendCPULookupRuntime
public import WordHashCommonBackendPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFuel
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary metadataRegister)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

def startCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth (.register (.context .live)))
    (WordHashCommonBackendCPUStackOps.bumpCode dataWidth true .value)

def scaleCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.sequence (.instruction (.move (ordinary .x) (register (.extra .value))))
    (WordHashCommonBackendCPUMetadata.translate (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data 5))))
    (.sequence (.instruction (.binary .multiply (ordinary .x) (ordinary .y) (ordinary .x)))
      (.sequence (.instruction (.move (ordinary .z) (metadataRegister .mask)))
        (.sequence (.instruction (.binary .bitAnd (ordinary .x) (ordinary .x) (ordinary .z)))
          (.instruction (.move (register (.extra .value)) (ordinary .x))))))

def tailCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (scaleCode dataWidth) (WordHashCommonBackendCPUStackOps.bumpCode dataWidth true .value)

def code (dataWidth : Nat) (query : Bool) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (startCode dataWidth)
    (if query then .sequence (tailCode dataWidth) (WordHashCommonBackendCPUActionSetup.writeCode dataWidth (.argument .initialized))
     else WordHashCommonBackendCPUActionSetup.writeCode dataWidth (.argument .initialized))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem start_lowered (dataWidth : Nat) : Lowered dataWidth (WordHashCommonBackendFuel.start dataWidth) (startCode dataWidth) :=
  .sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth (.register (.context .live)))
    (WordHashCommonBackendCPUStackOps.bump_lowered dataWidth true .value)

theorem tail_lowered (dataWidth : Nat) : Lowered dataWidth (WordHashCommonBackendFuel.queryTail dataWidth) (tailCode dataWidth) :=
  .sequence (.sequence (.sequence (.read .value .x) (.core _))
    (.sequence (.core _) (.sequence (.core _) (.sequence (.core _) (.capture .value .x)))))
    (WordHashCommonBackendCPUStackOps.bump_lowered dataWidth true .value)

theorem lowered (dataWidth : Nat) (query : Bool) :
    Lowered dataWidth (WordHashCommonBackendFuel.program dataWidth query) (code dataWidth query) := by
  cases query with
  | false => exact .sequence (start_lowered dataWidth) (WordHashCommonBackendCPUActionSetup.write_lowered dataWidth (.argument .initialized))
  | true => exact .sequence (start_lowered dataWidth) (.sequence (tail_lowered dataWidth)
      (WordHashCommonBackendCPUActionSetup.write_lowered dataWidth (.argument .initialized)))

theorem start_safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (cache : Cache dataWidth (backend dataWidth logical)) : WordHashCommonBackendCPUProgram.Safe (startCode dataWidth) logical :=
  ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth (.register (.context .live)) logical cache,
    WordHashCommonBackendCPUStackOps.bump_safe dataWidth true .value _⟩

theorem tail_safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (tailCode dataWidth) logical :=
  ⟨⟨⟨True.intro,WordHashCommonBackendCPUActionSetup.generate_safe dataWidth .y (.data 5) _⟩,
      True.intro,True.intro,True.intro,True.intro⟩,
    WordHashCommonBackendCPUStackOps.bump_safe dataWidth true .value _⟩

theorem safe (dataWidth : Nat) (query : Bool) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) : WordHashCommonBackendCPUProgram.Safe (code dataWidth query) logical := by
  obtain ⟨address,value,full⟩:=original
  have started:=WordHashCommonBackendFuel.start_refines dataWidth (backend dataWidth logical) ⟨reference,address,value⟩ full cache
  let first:=(WordHashCommonBackendCPUProgram.logical (startCode dataWidth) logical).1
  have firstEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (start_lowered dataWidth) logical
  have firstBackend : backend dataWidth first=(WordHashCommonBackendMachine.execute
      (WordHashCommonBackendFuel.start dataWidth) (backend dataWidth logical)).1 := by
    change backend dataWidth (WordHashCommonBackendCPUProgram.logical (startCode dataWidth) logical).1=_
    rw [firstEffect.1,backend_lift]
  have firstCache : Cache dataWidth (backend dataWidth first) := by rw [firstBackend];exact started.2
  cases query with
  | false => exact ⟨start_safe dataWidth logical cache,
      WordHashCommonBackendCPUActionSetup.write_safe dataWidth (.argument .initialized) first firstCache⟩
  | true =>
    have scaled:=WordHashCommonBackendFuel.query_tail_refines dataWidth _ _ started.1 started.2
    have secondEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (tail_lowered dataWidth) first
    have secondCache : Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical (tailCode dataWidth) first).1) := by
      rw [secondEffect.1,backend_lift,firstBackend]
      exact scaled.2
    exact ⟨start_safe dataWidth logical cache,tail_safe dataWidth first,
      WordHashCommonBackendCPUActionSetup.write_safe dataWidth (.argument .initialized) _ secondCache⟩

theorem ready (dataWidth : Nat) (query : Bool)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (hword : 7<2^dataWidth) :
    let following:=lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendFuel.program dataWidth query) (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendFuel.program dataWidth query)) physical).1.core.memory following ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
      (WordHashPhysicalCaller.compute (.argument .initialized) (WordHashCommonBackendFuel.expression query) reference) ∧
    Cache dataWidth (backend dataWidth following) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendFuel.program dataWidth query)) physical).2≤if query then 240 else 128 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth query)
    physical logical represented (safe dataWidth query logical reference original cache)
  have source:=WordHashCommonBackendFuel.core_refines dataWidth query (backend dataWidth logical) reference original cache hword
  refine ⟨actual.1,?_,?_,?_⟩
  · rw [backend_lift];exact source.1
  · rw [backend_lift];exact source.2
  · have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (WordHashCommonBackendFuel.program_count dataWidth query (backend dataWidth logical)))
    have scalar : 8*(if query then 30 else 16)=(if query then 240 else 128) := by cases query <;> rfl
    rw [scalar] at bounded
    exact bounded

end DynamicLexBFS.WordHashCommonBackendCPUFuel
