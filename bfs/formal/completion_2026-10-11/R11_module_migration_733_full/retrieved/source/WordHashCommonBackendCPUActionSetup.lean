module
public import WordHashCommonBackendCPUSetupLowering

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUActionSetup
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary metadataRegister project)
open WordHashCommonBackendCPUSetupLowering (Lowered)
open WordHashCommonBackendCPUInstructions (Rep)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity

def copyCode (dataWidth : Nat) (source destination : WordHashCommonBackendMachine.Field) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra source))))
    (.instruction (.move (register (.extra destination)) (ordinary .x)))

def sourceCode (dataWidth : Nat) : WordHashInteriorUnlinkCost.Source → WordHashCommonBackendCPUProgram.Program dataWidth
  | .register location => .sequence (WordHashCommonBackendCPUMetadata.translate (WordHashCommonBackendActions.registerLoad dataWidth location))
      (.instruction (.move (register (.extra .value)) (ordinary .y)))
  | .saved field => copyCode dataWidth (.saved field) .value
  | .cursor => copyCode dataWidth .cursor .value
  | .literal value => .sequence (WordHashCommonBackendCPUMetadata.translate (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data value)))
      (.instruction (.move (register (.extra .value)) (ordinary .y)))

def writeCode (dataWidth : Nat) (location : WordHashCallerIR.Location) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUMetadata.translate (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location)))
    (.sequence (.instruction (.move (ordinary .y) (register (.extra .value)))) (.instruction (.store (ordinary .x) (ordinary .y))))

theorem generate_safe (dataWidth : Nat) (destination : WordHashCommonPrimitive.Register) (value : WordHashCommonFieldGenerator.Value)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (WordHashCommonBackendCPUMetadata.translate
      (WordHashCommonFieldGenerator.generate (layout dataWidth budget) destination value)) logical := by
  cases value <;> simp only [WordHashCommonFieldGenerator.generate,WordHashCommonFieldGenerator.offset,
    WordHashCommonBackendCPUMetadata.translate,WordHashCommonBackendCPUPrimitive.translate,WordHashCommonBackendCPUPrimitive.atom,
    WordHashCommonPrimitive.block,WordHashCommonBackendCPUProgram.Safe,WordHashCommonBackendCPUInstructions.Safe,and_self]

theorem generated_register_address (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPULenses.get
      (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUMetadata.translate
        (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location))) logical).1 (ordinary .x)=
      WordHashCommonLayout.registerAddress (layout dataWidth budget) location := by
  have effect:=WordHashCommonBackendCPUMetadata.effects_charge dataWidth
    (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location)) logical
  rw [effect.1,WordHashCommonBackendCPUPrimitive.get_ordinary,WordHashCommonBackendCPUPrimitive.project_lift,
    WordHashCommonMetadataMachine.execute_erasure]
  exact (WordHashCommonFieldGenerator.generated (layout dataWidth budget) .x (.register location) (project logical)
    (by decide) cache.1 cache.2.1).2.1

theorem register_load_safe (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (WordHashCommonBackendCPUMetadata.translate (WordHashCommonBackendActions.registerLoad dataWidth location)) logical := by
  constructor
  · exact generate_safe dataWidth .x (.register location) logical
  · change WordHashCommonBackendCPUInstructions.Outside dataWidth
      (WordHashCommonBackendCPULenses.get (WordHashCommonBackendCPUProgram.logical
        (WordHashCommonBackendCPUMetadata.translate (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location))) logical).1 (ordinary .x))
    rw [generated_register_address dataWidth location logical cache]
    exact WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .registers _ (WordHashCommonLayout.register_within _ location)

theorem register_load_correct_cost (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (.core (WordHashCommonBackendActions.registerLoad dataWidth location))) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (.core (WordHashCommonBackendActions.registerLoad dataWidth location)) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (.core (WordHashCommonBackendActions.registerLoad dataWidth location))) physical).2=19 := by
  exact ⟨(WordHashCommonBackendCPUTarget.core_correct_cost dataWidth _ physical logical represented
    (register_load_safe dataWidth location logical cache)).1,rfl⟩

theorem copy_lowered (dataWidth : Nat) (source destination : WordHashCommonBackendMachine.Field) :
    Lowered dataWidth (WordHashCommonBackendActions.copy dataWidth source destination) (copyCode dataWidth source destination) :=
  .sequence (.read source .x) (.capture destination .x)

theorem copy_safe (dataWidth : Nat) (source destination : WordHashCommonBackendMachine.Field)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (copyCode dataWidth source destination) logical := ⟨True.intro,True.intro⟩

theorem copy_correct_cost (dataWidth : Nat) (source destination : WordHashCommonBackendMachine.Field)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendActions.copy dataWidth source destination)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.copy dataWidth source destination) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.copy dataWidth source destination)) physical).2=8 := by
  exact ⟨(WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (copy_lowered dataWidth source destination)
    physical logical represented (copy_safe dataWidth source destination logical)).1,rfl⟩

theorem source_lowered (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source) :
    Lowered dataWidth (WordHashCommonBackendActions.source dataWidth source) (sourceCode dataWidth source) := by
  cases source with
  | register location => exact .sequence (.core _) (.capture .value .y)
  | saved field => exact copy_lowered dataWidth (.saved field) .value
  | cursor => exact copy_lowered dataWidth .cursor .value
  | literal value => exact .sequence (.core _) (.capture .value .y)

theorem source_safe (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (sourceCode dataWidth source) logical := by
  cases source with
  | register location => exact ⟨register_load_safe dataWidth location logical cache,True.intro⟩
  | saved field => exact copy_safe dataWidth (.saved field) .value logical
  | cursor => exact copy_safe dataWidth .cursor .value logical
  | literal value => exact ⟨generate_safe dataWidth .y (.data value) logical,True.intro⟩

theorem source_correct_cost (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendActions.source dataWidth source)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth source) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)) physical).2≤40 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (source_lowered dataWidth source)
    physical logical represented (source_safe dataWidth source logical cache)
  have bound:=WordHashCommonBackendAtomic.source_count dataWidth source (backend dataWidth logical)
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)⟩

theorem source_reference (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)) physical).1.core.memory
      (WordHashStackPrimitive.atom (.source source) reference) ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.source dataWidth source) (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)) physical).2≤40 := by
  have actual:=source_correct_cost dataWidth source physical logical represented cache
  have spec:=WordHashCommonBackendAtomic.source_refines dataWidth source (backend dataWidth logical) reference original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth source) (backend dataWidth logical)).1)
    actual.1 _ spec.1,spec.2,actual.2⟩

theorem write_lowered (dataWidth : Nat) (location : WordHashCallerIR.Location) :
    Lowered dataWidth (WordHashCommonBackendActions.writeRegister dataWidth location) (writeCode dataWidth location) :=
  .sequence (.core _) (.sequence (.read .value .y) (.core _))

theorem write_safe (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (writeCode dataWidth location) logical := by
  constructor
  · exact generate_safe dataWidth .x (.register location) logical
  · constructor
    · exact True.intro
    · change WordHashCommonBackendCPUInstructions.Outside dataWidth
        (WordHashCommonBackendCPULenses.get (WordHashCommonBackendCPULenses.put
          (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUMetadata.translate
            (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location))) logical).1
          (ordinary .y) _) (ordinary .x))
      have different : ordinary .x≠ordinary .y := by decide
      rw [WordHashCommonBackendCPULenses.put_read,ite_eq_right different,generated_register_address dataWidth location logical cache]
      exact WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .registers _ (WordHashCommonLayout.register_within _ location)

theorem write_correct_cost (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendActions.writeRegister dataWidth location)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth location) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth location)) physical).2=23 := by
  exact ⟨(WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (write_lowered dataWidth location)
    physical logical represented (write_safe dataWidth location logical cache)).1,rfl⟩

theorem write_reference (dataWidth : Nat) (location : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth location)) physical).1.core.memory
      (WordHashStackPrimitive.atom (.register location) reference) ∧
    WordHashCommonBackendRepresentation.Cache dataWidth (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendActions.writeRegister dataWidth location) (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth location)) physical).2=23 := by
  have actual:=write_correct_cost dataWidth location physical logical represented cache
  have spec:=WordHashCommonBackendAtomic.write_register_refines dataWidth location (backend dataWidth logical) reference original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.writeRegister dataWidth location) (backend dataWidth logical)).1)
    actual.1 _ spec.1,spec.2,actual.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUActionSetup
