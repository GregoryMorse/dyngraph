module
public import WordHashCommonBackendCPUOperands
public import WordHashCommonBackendHash

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUHashCaller
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary metadataRegister)
open WordHashCommonBackendCPUSetupLowering (Lowered backend_lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def binarySuffixCode (dataWidth : Nat) (subtract : Bool) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.binary (if subtract then .subtract else .multiply) (ordinary .x) (ordinary .x) (ordinary .y)))
    (.sequence (.instruction (.move (ordinary .z) (metadataRegister .mask)))
      (.sequence (.instruction (.binary .bitAnd (ordinary .x) (ordinary .x) (ordinary .z)))
        (.instruction (.move (register (.extra .value)) (ordinary .x)))))

def binaryCode (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUOperands.code dataWidth left right)
    (.sequence (binarySuffixCode dataWidth subtract) (WordHashCommonBackendCPUActionSetup.writeCode dataWidth destination))

def shiftedProgram (dataWidth : Nat) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUOperands.program dataWidth (.register (.argument .start)) (.argument .capacity))
    (.sequence (WordHashCommonBackendCPUShiftSuffix.rightProgram dataWidth)
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth (.packet false .query))))

def program (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendHash.productProgram dataWidth reg))
    (.sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendHash.amountProgram dataWidth)) (shiftedProgram dataWidth))

theorem suffix_lowered (dataWidth : Nat) (subtract : Bool) :
    Lowered dataWidth (WordHashCommonBackendBinary.suffix dataWidth subtract) (binarySuffixCode dataWidth subtract) :=
  .sequence (.core _) (.sequence (.core _) (.sequence (.core _) (.capture .value .x)))

theorem suffix_safe (dataWidth : Nat) (subtract : Bool) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (binarySuffixCode dataWidth subtract) logical :=
  ⟨True.intro,True.intro,True.intro,True.intro⟩

theorem binary_lowered (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) :
    Lowered dataWidth (WordHashCommonBackendBinary.program dataWidth subtract left right destination)
      (binaryCode dataWidth subtract left right destination) :=
  .sequence (WordHashCommonBackendCPUOperands.lowered dataWidth left right)
    (.sequence (suffix_lowered dataWidth subtract) (WordHashCommonBackendCPUActionSetup.write_lowered dataWidth destination))

theorem binary_safe (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (binaryCode dataWidth subtract left right destination) logical := by
  have operands:=WordHashCommonBackendOperands.program_refines dataWidth left right (backend dataWidth logical) reference original cache
  have suffix:=WordHashCommonBackendBinary.suffix_refines dataWidth subtract _ _
    (WordHashInteriorUnlinkCost.read left (WordHashPhysicalStack.snapshot reference.core)) (reference.core.store.registers right)
    operands.1 operands.2.1 (by with_unfolding_all exact operands.2.2.1)
    (by with_unfolding_all exact operands.2.2.2)
  let first:=(WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUOperands.code dataWidth left right) logical).1
  have firstEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUOperands.lowered dataWidth left right) logical
  have secondEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (suffix_lowered dataWidth subtract) first
  have firstBackend : backend dataWidth first=(WordHashCommonBackendMachine.execute
      (WordHashCommonBackendOperands.program dataWidth left right) (backend dataWidth logical)).1 := by
    change backend dataWidth (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUOperands.code dataWidth left right) logical).1=_
    rw [firstEffect.1,backend_lift]
  have nextCache : Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical (binarySuffixCode dataWidth subtract) first).1) := by
    rw [secondEffect.1,backend_lift,firstBackend]
    exact suffix.2
  exact ⟨WordHashCommonBackendCPUOperands.safe dataWidth left right logical reference original cache,
    suffix_safe dataWidth subtract first,WordHashCommonBackendCPUActionSetup.write_safe dataWidth destination _ nextCache⟩

theorem binary_correct_cost (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendBinary.program dataWidth subtract left right destination)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendBinary.program dataWidth subtract left right destination) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendBinary.program dataWidth subtract left right destination)) physical).2≤160 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (binary_lowered dataWidth subtract left right destination)
    physical logical represented (binary_safe dataWidth subtract left right destination logical reference original cache)
  have bound:=WordHashCommonBackendBinary.program_count dataWidth subtract left right destination (backend dataWidth logical)
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)⟩

theorem product_correct_cost (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendHash.productProgram dataWidth reg)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendHash.productProgram dataWidth reg) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendHash.productProgram dataWidth reg)) physical).2≤160 := by
  obtain ⟨address,value,hr⟩:=original
  exact binary_correct_cost dataWidth false (.register (.parameter .salt)) (.packet false reg) (.argument .start)
    physical logical represented ⟨reference,address,value⟩ hr cache

theorem amount_correct_cost (dataWidth : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendHash.amountProgram dataWidth)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendHash.amountProgram dataWidth) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendHash.amountProgram dataWidth)) physical).2≤160 := by
  obtain ⟨address,value,hr⟩:=original
  exact binary_correct_cost dataWidth true (.literal dataWidth) (.parameter .bits) (.argument .capacity)
    physical logical represented ⟨reference,address,value⟩ hr cache

theorem shifted_correct_cost (dataWidth : Nat)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (shiftedProgram dataWidth) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendHash.shifted dataWidth (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (shiftedProgram dataWidth) physical).2≤114 := by
  obtain ⟨address,value,hr⟩:=original
  let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUOperands.program dataWidth
    (.register (.argument .start)) (.argument .capacity)) physical
  let firstLogical:=lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendOperands.program dataWidth
    (.register (.argument .start)) (.argument .capacity)) (backend dataWidth logical)).1
  have loaded:=WordHashCommonBackendCPUOperands.ready dataWidth (.register (.argument .start)) (.argument .capacity)
    physical logical represented ⟨reference,address,value⟩ hr cache
  have movedSource:=WordHashCommonBackendShift.suffix_refines dataWidth (backend dataWidth firstLogical) _ _ _
    loaded.2.1 loaded.2.2.1 loaded.2.2.2.1.1 loaded.2.2.2.1.2
  have moved:=WordHashCommonBackendCPUShiftSuffix.right_correct dataWidth first.1 firstLogical loaded.1
  let second:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUShiftSuffix.rightProgram dataWidth) first.1
  let secondLogical:=lift dataWidth firstLogical (WordHashCommonBackendShift.suffix dataWidth (backend dataWidth firstLogical)).1
  have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth (.packet false .query)
    second.1 secondLogical moved.1 movedSource.2
  constructor
  · exact written.1
  · change first.2+(second.2+(WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth (.packet false .query))) second.1).2)≤114
    have firstBound : first.2≤80 := loaded.2.2.2.2
    have secondCount : second.2=11 := moved.2
    have lastCount:=written.2
    omega

theorem correct_cost (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendHash.profile dataWidth reg (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) physical).2≤434 := by
  have triple (a b c : WordHashCommonBackendCPUTarget.Program dataWidth)
      (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      WordHashCommonBackendCPUTarget.execute (.sequence a (.sequence b c)) state=
        let first:=WordHashCommonBackendCPUTarget.execute a state
        let second:=WordHashCommonBackendCPUTarget.execute b first.1
        let third:=WordHashCommonBackendCPUTarget.execute c second.1
        (third.1,first.2+(second.2+third.2)) := by rfl
  let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendHash.productProgram dataWidth reg)) physical
  let firstLogical:=lift dataWidth logical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendHash.productProgram dataWidth reg) (backend dataWidth logical)).1
  have product:=product_correct_cost dataWidth reg physical logical represented reference original cache
  have productRef:=WordHashCommonBackendHash.product_refines dataWidth reg (backend dataWidth logical) reference original cache
  let firstReference : WordHashPhysicalStack.State dataWidth:=
    {reference with store:=WordHashInteriorHash.execute (.product reg) reference.store}
  have firstCore : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth firstLogical) firstReference := by
    rw [backend_lift]
    exact productRef.1
  have firstCache : Cache dataWidth (backend dataWidth firstLogical) := by
    rw [backend_lift]
    exact productRef.2.1
  have amount:=amount_correct_cost dataWidth first.1 firstLogical product.1 firstReference firstCore firstCache
  have amountRef:=WordHashCommonBackendHash.amount_refines dataWidth (backend dataWidth firstLogical) firstReference firstCore firstCache
  let second:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendHash.amountProgram dataWidth)) first.1
  let secondLogical:=lift dataWidth firstLogical (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendHash.amountProgram dataWidth) (backend dataWidth firstLogical)).1
  let secondReference : WordHashPhysicalStack.State dataWidth:=
    {firstReference with store:=WordHashInteriorHash.execute .shiftAmount firstReference.store}
  have secondCore : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth secondLogical) secondReference := by
    rw [backend_lift]
    exact amountRef.1
  have secondCache : Cache dataWidth (backend dataWidth secondLogical) := by
    rw [backend_lift]
    exact amountRef.2.1
  have shifted:=shifted_correct_cost dataWidth second.1 secondLogical amount.1 secondReference secondCore secondCache
  have executed : WordHashCommonBackendCPUTarget.execute (program dataWidth reg) physical=
      ((WordHashCommonBackendCPUTarget.execute (shiftedProgram dataWidth) second.1).1,
        first.2+(second.2+(WordHashCommonBackendCPUTarget.execute (shiftedProgram dataWidth) second.1).2)) :=
    triple (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendHash.productProgram dataWidth reg))
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendHash.amountProgram dataWidth)) (shiftedProgram dataWidth) physical
  rw [executed]
  constructor
  · have normalized : lift dataWidth secondLogical (WordHashCommonBackendHash.shifted dataWidth (backend dataWidth secondLogical)).1=
        lift dataWidth logical (WordHashCommonBackendHash.profile dataWidth reg (backend dataWidth logical)).1 := by
      simp only [secondLogical,firstLogical,backend_lift,WordHashCommonBackendCPUSetupLowering.lift_lift,WordHashCommonBackendHash.profile]
    rw [←normalized]
    exact shifted.1
  · exact Nat.add_le_add product.2 (Nat.add_le_add amount.2 shifted.2)

theorem reference (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth
      (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) physical).1.core.memory (WordHashPhysicalABI.hash reg referenceState) ∧
    Cache dataWidth (WordHashCommonBackendHash.run dataWidth reg (backend dataWidth logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) physical).2≤434 := by
  have actual:=correct_cost dataWidth reg physical logical represented referenceState original cache
  have spec:=WordHashCommonBackendHash.run_correct_cost dataWidth reg (backend dataWidth logical) referenceState original cache
  exact ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendHash.run dataWidth reg (backend dataWidth logical))) actual.1 _ spec.1,spec.2.1,actual.2⟩

theorem installed_reference (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg)
    (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth
      (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) initial).1.core.memory (WordHashPhysicalABI.hash reg referenceState) ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) initial).2≤519 := by
  let initial:={hardware with core:={hardware.core with memory:=
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
  have actual:=WordHashCommonBackendCPUHashCaller.reference dataWidth reg initial logical
    (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical) referenceState original cache
  constructor
  · exact actual.1
  · change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (program dataWidth reg) initial).2≤519
    rw [WordHashCommonBackendCPUStorage.install_count]
    have bound:=actual.2.2
    omega

end DynamicLexBFS.WordHashCommonBackendCPUHashCaller
