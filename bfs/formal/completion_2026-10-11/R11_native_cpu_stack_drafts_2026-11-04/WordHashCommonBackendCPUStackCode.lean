module
public import WordHashCommonBackendCPUStackOps

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStackCode
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendStackCode (Supported)
attribute [local irreducible] WordHashCommonLayout.width
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def prefixCode (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra .address))))
    (.instruction (.literal (ordinary .y) (WordHashCommonRAM.data (layout dataWidth budget) base)))

def code (dataWidth : Nat) (base : Word dataWidth) : (source : WordHashStackPrimitive.Code) →
    Supported source → WordHashCommonBackendCPUProgram.Program dataWidth
  | .stop,_ => .skip
  | .step instruction next,h =>
      .sequence (WordHashCommonBackendCPUStackOps.atomCode dataWidth instruction h.1) (code dataWidth base next h.2)
  | .atBase yes no,h =>
      .sequence (prefixCode dataWidth base)
        (.branch .equal (ordinary .x) (ordinary .y) (code dataWidth base yes h.1) (code dataWidth base no h.2))

attribute [local irreducible] WordHashCommonROMLayout.layout

theorem prefix_lowered (dataWidth : Nat) (base : Word dataWidth) :
    Lowered dataWidth (WordHashCommonBackendStackCode.guardPrefix dataWidth base) (prefixCode dataWidth base) :=
  .sequence (.read .address .x) (.core _)

theorem prefix_safe (dataWidth : Nat) (base : Word dataWidth) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (prefixCode dataWidth base) logical := ⟨True.intro,True.intro⟩

theorem lowered (dataWidth : Nat) (base : Word dataWidth) (source : WordHashStackPrimitive.Code) (supported : Supported source) :
    Lowered dataWidth (WordHashCommonBackendStackCode.compile dataWidth base source supported) (code dataWidth base source supported) := by
  induction source with
  | stop => exact .core _
  | step instruction next ih =>
    exact .sequence (WordHashCommonBackendCPUStackOps.atom_lowered dataWidth instruction supported.1) (ih supported.2)
  | atBase yes no ihy ihn =>
    exact .sequence (prefix_lowered dataWidth base) (.branch .equal .x .y (ihy supported.1) (ihn supported.2))

theorem safe (dataWidth : Nat) (base : Word dataWidth) (source : WordHashStackPrimitive.Code) (supported : Supported source)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth base source supported) logical := by
  induction source generalizing logical reference with
  | stop => exact True.intro
  | step instruction next ih =>
    have firstRef:=WordHashCommonBackendStackCode.atom_refines dataWidth instruction supported.1
      (backend dataWidth logical) reference original cache
    have effect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
      (WordHashCommonBackendCPUStackOps.atom_lowered dataWidth instruction supported.1) logical
    let nextLogical:=(WordHashCommonBackendCPUProgram.logical
      (WordHashCommonBackendCPUStackOps.atomCode dataWidth instruction supported.1) logical).1
    have nextOriginal : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth nextLogical)
        (WordHashStackPrimitive.atom instruction reference) := by
      change WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical
        (WordHashCommonBackendCPUStackOps.atomCode dataWidth instruction supported.1) logical).1) _
      rw [effect.1,backend_lift]
      exact firstRef.1
    have nextCache : Cache dataWidth (backend dataWidth nextLogical) := by
      change Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical
        (WordHashCommonBackendCPUStackOps.atomCode dataWidth instruction supported.1) logical).1)
      rw [effect.1,backend_lift]
      exact firstRef.2
    exact ⟨WordHashCommonBackendCPUStackOps.atom_safe dataWidth instruction supported.1 logical reference original cache,
      ih supported.2 nextLogical _ nextOriginal nextCache⟩
  | atBase yes no ihy ihn =>
    have prefixOriginal:=WordHashCommonBackendSnapshot.transport_rep original
      (WordHashCommonBackendStackCode.prefix_snapshot dataWidth base (backend dataWidth logical))
    have prefixCache:=WordHashCommonBackendSnapshot.transport_cache cache
      (WordHashCommonBackendStackCode.prefix_snapshot dataWidth base (backend dataWidth logical))
    have effect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (prefix_lowered dataWidth base) logical
    let nextLogical:=(WordHashCommonBackendCPUProgram.logical (prefixCode dataWidth base) logical).1
    have nextOriginal : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth nextLogical) reference := by
      change WordHashCommonBackendRepresentation.Rep dataWidth
        (backend dataWidth (WordHashCommonBackendCPUProgram.logical (prefixCode dataWidth base) logical).1) reference
      rw [effect.1,backend_lift]
      exact prefixOriginal
    have nextCache : Cache dataWidth (backend dataWidth nextLogical) := by
      change Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical (prefixCode dataWidth base) logical).1)
      rw [effect.1,backend_lift]
      exact prefixCache
    refine ⟨prefix_safe dataWidth base logical,?_⟩
    change (if WordHashCommonPrimitive.compare .equal (WordHashCommonBackendCPULenses.get nextLogical (ordinary .x))
      (WordHashCommonBackendCPULenses.get nextLogical (ordinary .y)) then _ else _)
    split
    · exact ihy supported.1 nextLogical reference nextOriginal nextCache
    · exact ihn supported.2 nextLogical reference nextOriginal nextCache

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : WordHashStackPrimitive.Code) (supported : Supported source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compile dataWidth base source supported)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendStackCode.compile dataWidth base source supported) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compile dataWidth base source supported)) physical).2≤56*WordHashStackPrimitive.nodes source := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth base source supported)
    physical logical represented (safe dataWidth base source supported logical reference original cache)
  have bound:=WordHashCommonBackendStackCode.compile_count dataWidth base source supported (backend dataWidth logical)
  refine ⟨actual.1,?_⟩
  calc
    _≤8*(7*WordHashStackPrimitive.nodes source) := Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)
    _=56*WordHashStackPrimitive.nodes source := (Nat.mul_assoc 8 7 _).symm

theorem reference (dataWidth : Nat) (base : Word dataWidth) (source : WordHashStackPrimitive.Code) (supported : Supported source)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (referenceState : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compile dataWidth base source supported)) physical).1.core.memory
      (WordHashStackPrimitive.run base.val source referenceState) ∧
    Cache dataWidth (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.compile dataWidth base source supported) (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compile dataWidth base source supported)) physical).2≤56*WordHashStackPrimitive.nodes source := by
  have actual:=correct_cost dataWidth base source supported physical logical represented referenceState original cache
  have spec:=WordHashCommonBackendStackCode.compile_refines dataWidth base source supported (backend dataWidth logical) referenceState original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.compile dataWidth base source supported) (backend dataWidth logical)).1) actual.1 _ spec.1,spec.2,actual.2⟩

theorem instruction_reference (dataWidth : Nat) (base : Word dataWidth) (instruction : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported)) physical).1.core.memory
      (WordHashPhysicalStack.execute base.val instruction referenceState) ∧
    Cache dataWidth (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported) (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported)) physical).2≤448 := by
  obtain ⟨address,value,hr⟩:=original
  have actual:=correct_cost dataWidth base (WordHashStackPrimitive.compile instruction)
    (WordHashCommonBackendStackCode.instruction_supported instruction supported) physical logical represented ⟨referenceState,address,value⟩ hr cache
  have spec:=WordHashCommonBackendCore.instruction_refines dataWidth base instruction supported
    (backend dataWidth logical) referenceState ⟨address,value,hr⟩ cache
  refine ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported) (backend dataWidth logical)).1) actual.1 _ spec.1,spec.2,?_⟩
  exact Nat.le_trans actual.2 (Nat.mul_le_mul_left 56 (WordHashStackPrimitive.compiled_nodes instruction))

end DynamicLexBFS.WordHashCommonBackendCPUStackCode
