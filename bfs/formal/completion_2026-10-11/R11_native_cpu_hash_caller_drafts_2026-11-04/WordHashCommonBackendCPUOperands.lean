module
public import WordHashCommonBackendCPUShiftCaller
public import WordHashCommonBackendOperands

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOperands
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def tailCode (dataWidth : Nat) (right : WordHashCallerIR.Location) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUMetadata.translate (WordHashCommonBackendActions.registerLoad dataWidth right))
    (.instruction (.move (ordinary .x) (register (.extra .value))))

def code (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location) :
    WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth left) (tailCode dataWidth right)

def program (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location) :
    WordHashCommonBackendCPUTarget.Program dataWidth :=
  WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendOperands.program dataWidth left right)

theorem tail_lowered (dataWidth : Nat) (right : WordHashCallerIR.Location) :
    Lowered dataWidth (WordHashCommonBackendOperands.tail dataWidth right) (tailCode dataWidth right) :=
  .sequence (.core _) (.read .value .x)

theorem lowered (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location) :
    Lowered dataWidth (WordHashCommonBackendOperands.program dataWidth left right) (code dataWidth left right) :=
  .sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left) (tail_lowered dataWidth right)

theorem safe (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth left right) logical := by
  have sourceRef:=WordHashCommonBackendAtomic.source_refines dataWidth left (backend dataWidth logical) reference original cache
  have effect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth left) logical
  have nextCache : Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical
      (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth left) logical).1) := by
    rw [effect.1,backend_lift]
    exact sourceRef.2
  exact ⟨WordHashCommonBackendCPUActionSetup.source_safe dataWidth left logical cache,
    WordHashCommonBackendCPUActionSetup.register_load_safe dataWidth right _ nextCache,True.intro⟩

theorem correct_cost (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendOperands.program dataWidth left right) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).2≤80 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth left right)
    physical logical represented (safe dataWidth left right logical reference original cache)
  have bound:=WordHashCommonBackendOperands.program_count dataWidth left right (backend dataWidth logical)
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)⟩

theorem ready (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendOperands.program dataWidth left right) (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next) (WordHashStackPrimitive.atom (.source left) reference) ∧
    Cache dataWidth (backend dataWidth next) ∧
    WordHashCommonBackendCPUShiftSuffix.Operands dataWidth next
      (WordHashInteriorUnlinkCost.read left (WordHashPhysicalStack.snapshot reference.core)) (reference.core.store.registers right) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth left right) physical).2≤80 := by
  have actual:=correct_cost dataWidth left right physical logical represented reference original cache
  have spec:=WordHashCommonBackendOperands.program_refines dataWidth left right (backend dataWidth logical) reference original cache
  refine ⟨actual.1,spec.1,spec.2.1,?_,actual.2⟩
  unfold WordHashCommonBackendCPUShiftSuffix.Operands
  rw [backend_lift]
  with_unfolding_all exact ⟨spec.2.2.1,spec.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUOperands
