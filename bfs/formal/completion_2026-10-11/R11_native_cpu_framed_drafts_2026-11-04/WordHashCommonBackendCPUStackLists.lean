module
public import WordHashCommonBackendCPUStackCode
public import WordHashCommonBackendStackLists

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStackLists
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashPhysicalStack (codeOnly)

def code (dataWidth : Nat) (base : Word dataWidth) : (source : List WordHashInteriorUnlinkCost.Instruction) →
    codeOnly source → WordHashCommonBackendCPUProgram.Program dataWidth
  | [],_ => .skip
  | head::rest,h =>
      .sequence (WordHashCommonBackendCPUStackCode.code dataWidth base (WordHashStackPrimitive.compile head)
        (WordHashCommonBackendStackCode.instruction_supported head h.1)) (code dataWidth base rest h.2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

theorem lowered (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : codeOnly source) :
    Lowered dataWidth (WordHashCommonBackendStackLists.compile dataWidth base source supported) (code dataWidth base source supported) := by
  induction source with
  | nil => exact .core _
  | cons head rest ih =>
    exact .sequence (WordHashCommonBackendCPUStackCode.lowered dataWidth base _
      (WordHashCommonBackendStackCode.instruction_supported head supported.1)) (ih supported.2)

theorem safe (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : codeOnly source) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth base source supported) logical := by
  induction source generalizing logical reference with
  | nil => exact True.intro
  | cons head rest ih =>
    let firstCode:=WordHashCommonBackendCPUStackCode.code dataWidth base (WordHashStackPrimitive.compile head)
      (WordHashCommonBackendStackCode.instruction_supported head supported.1)
    let nextLogical:=(WordHashCommonBackendCPUProgram.logical firstCode logical).1
    let nextReference:=WordHashStackPrimitive.run base.val (WordHashStackPrimitive.compile head) reference
    have refines:=WordHashCommonBackendStackCode.instruction_refines dataWidth base head supported.1
      (backend dataWidth logical) reference original cache
    have effect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
      (WordHashCommonBackendCPUStackCode.lowered dataWidth base _
        (WordHashCommonBackendStackCode.instruction_supported head supported.1)) logical
    have nextOriginal : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth nextLogical) nextReference := by
      change WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical firstCode logical).1) nextReference
      rw [effect.1,backend_lift]
      exact refines.1
    have nextCache : Cache dataWidth (backend dataWidth nextLogical) := by
      change Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical firstCode logical).1)
      rw [effect.1,backend_lift]
      exact refines.2
    exact ⟨WordHashCommonBackendCPUStackCode.safe dataWidth base _
      (WordHashCommonBackendStackCode.instruction_supported head supported.1) logical reference original cache,
      ih supported.2 nextLogical nextReference nextOriginal nextCache⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : codeOnly source) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendStackLists.compile dataWidth base source supported) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).2≤448*source.length := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth base source supported)
    physical logical represented (safe dataWidth base source supported logical reference original cache)
  have bound:=WordHashCommonBackendStackLists.compile_count dataWidth base source supported (backend dataWidth logical)
  refine ⟨actual.1,?_⟩
  calc
    _≤8*(56*source.length) := Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)
    _=448*source.length := (Nat.mul_assoc 8 56 _).symm

theorem ready (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : codeOnly source) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackLists.compile dataWidth base source supported) (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next) (WordHashCommonBackendStackLists.reference base source reference) ∧
    Cache dataWidth (backend dataWidth next) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).2≤448*source.length := by
  have actual:=correct_cost dataWidth base source supported physical logical represented reference original cache
  have spec:=WordHashCommonBackendStackLists.compile_refines dataWidth base source supported (backend dataWidth logical) reference original cache
  exact ⟨actual.1,spec.1,spec.2,actual.2⟩

theorem physical_ready (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : codeOnly source) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).1.core.memory
      (WordHashPhysicalStack.run base.val source reference) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base source supported)) physical).2≤448*source.length := by
  obtain ⟨address,value,hr⟩:=original
  have actual:=correct_cost dataWidth base source supported physical logical represented ⟨reference,address,value⟩ hr cache
  have spec:=WordHashCommonBackendCore.list_refines dataWidth base source supported (backend dataWidth logical)
    reference ⟨address,value,hr⟩ cache
  exact ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackLists.compile dataWidth base source supported) (backend dataWidth logical)).1) actual.1 _ spec.1,actual.2⟩

theorem save_ready (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendStackLists.save dataWidth base) (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.save dataWidth base)) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next)
      (WordHashCommonBackendStackLists.reference base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) reference) ∧
    Cache dataWidth (backend dataWidth next) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.save dataWidth base)) physical).2≤35392 := by
  have actual:=ready dataWidth base _ (WordHashPhysicalStack.save_only WordHashCallerLayout.locations)
    physical logical represented reference original cache
  refine ⟨actual.1,actual.2.1,actual.2.2.1,?_⟩
  have bound:=actual.2.2.2
  rw [WordHashCommonBackendStackLists.save_length,WordHashCallerLayout.location_count] at bound
  exact bound

theorem restore_ready (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let next:=lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendStackLists.restore dataWidth base) (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.restore dataWidth base)) physical).1.core.memory next ∧
    WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth next)
      (WordHashCommonBackendStackLists.reference base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) reference) ∧
    Cache dataWidth (backend dataWidth next) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.restore dataWidth base)) physical).2≤70784 := by
  have actual:=ready dataWidth base _ (WordHashPhysicalStack.restore_only WordHashCallerLayout.locations)
    physical logical represented reference original cache
  refine ⟨actual.1,actual.2.1,actual.2.2.1,?_⟩
  have bound:=actual.2.2.2
  rw [WordHashCommonBackendStackLists.restore_length,WordHashCallerLayout.location_count] at bound
  exact bound

end DynamicLexBFS.WordHashCommonBackendCPUStackLists
