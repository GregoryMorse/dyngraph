module
public import WordHashCommonBackendCPUOperandPair
public import WordHashCommonBackendShiftRegister

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUShiftCaller
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendPairGuard (meaning)
open WordHashCommonBackendShiftRegister (Direction)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def shiftProgram (dataWidth : Nat) : Direction → WordHashCommonBackendCPUTarget.Program dataWidth
  | .left => WordHashCommonBackendCPUShiftSuffix.leftProgram dataWidth
  | .right => WordHashCommonBackendCPUShiftSuffix.rightProgram dataWidth

def program (dataWidth : Nat) (direction : Direction) (left amount : WordHashInteriorUnlinkCost.Source)
    (destination : WordHashCallerIR.Location) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUOperandPair.program dataWidth left amount)
    (.sequence (shiftProgram dataWidth direction)
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth destination)))

theorem shift_correct (dataWidth : Nat) (direction : Direction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (shiftProgram dataWidth direction) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendShiftRegister.shifted dataWidth direction (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (shiftProgram dataWidth direction) physical).2≤22 := by
  cases direction with
  | left =>
    have actual:=WordHashCommonBackendCPUShiftSuffix.left_correct dataWidth physical logical represented
    exact ⟨actual.1,Nat.le_of_eq actual.2⟩
  | right =>
    have actual:=WordHashCommonBackendCPUShiftSuffix.right_correct dataWidth physical logical represented
    exact ⟨actual.1,Nat.le_trans (Nat.le_of_eq actual.2) (by decide)⟩

theorem correct_cost (dataWidth : Nat) (direction : Direction) (left amount : WordHashInteriorUnlinkCost.Source)
    (destination : WordHashCallerIR.Location) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendShiftRegister.run dataWidth direction left amount destination (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) physical).2≤157 := by
  let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUOperandPair.program dataWidth left amount) physical
  let firstLogical:=lift dataWidth logical (WordHashCommonBackendOperandPair.run dataWidth left amount (backend dataWidth logical)).1
  have loaded:=WordHashCommonBackendCPUOperandPair.ready dataWidth left amount physical logical represented referenceState original cache
  have movedSource:=WordHashCommonBackendShiftRegister.shifted_correct_cost dataWidth direction (backend dataWidth firstLogical)
    ⟨referenceState,meaning left referenceState,meaning amount referenceState⟩ (meaning left referenceState) (meaning amount referenceState)
    loaded.2.1 loaded.2.2.1 loaded.2.2.2.1.1 loaded.2.2.2.1.2
  have moved:=shift_correct dataWidth direction first.1 firstLogical loaded.1
  let second:=WordHashCommonBackendCPUTarget.execute (shiftProgram dataWidth direction) first.1
  let secondLogical:=lift dataWidth firstLogical (WordHashCommonBackendShiftRegister.shifted dataWidth direction (backend dataWidth firstLogical)).1
  have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth destination second.1 secondLogical moved.1 movedSource.2.1
  constructor
  · exact written.1
  · change first.2+(second.2+(WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth destination)) second.1).2)≤157
    have firstBound : first.2≤112 := loaded.2.2.2.2
    have secondBound : second.2≤22 := moved.2
    have lastCount:=written.2
    omega

theorem reference (dataWidth : Nat) (direction : Direction) (left amount : WordHashInteriorUnlinkCost.Source)
    (destination : WordHashCallerIR.Location) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth
      (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) physical).1.core.memory
      (WordHashCommonBackendShiftRegister.reference direction left amount destination referenceState) ∧
    Cache dataWidth (WordHashCommonBackendShiftRegister.run dataWidth direction left amount destination (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) physical).2≤157 := by
  have actual:=correct_cost dataWidth direction left amount destination physical logical represented referenceState original cache
  have spec:=WordHashCommonBackendShiftRegister.run_correct_cost dataWidth direction left amount destination (backend dataWidth logical) referenceState original cache
  exact ⟨WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendShiftRegister.run dataWidth direction left amount destination (backend dataWidth logical)).1)
    actual.1 _ spec.1,spec.2.1,actual.2⟩

theorem installed_reference (dataWidth : Nat) (direction : Direction) (left amount : WordHashInteriorUnlinkCost.Source)
    (destination : WordHashCallerIR.Location) (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (referenceState : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) referenceState)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth
      (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) initial).1.core.memory
      (WordHashCommonBackendShiftRegister.reference direction left amount destination referenceState) ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) initial).2≤242 := by
  let initial:={hardware with core:={hardware.core with memory:=
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
  have actual:=WordHashCommonBackendCPUShiftCaller.reference dataWidth direction left amount destination initial logical
    (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical) referenceState original cache
  constructor
  · exact actual.1
  · change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (program dataWidth direction left amount destination) initial).2≤242
    rw [WordHashCommonBackendCPUStorage.install_count]
    have bound:=actual.2.2
    omega

end DynamicLexBFS.WordHashCommonBackendCPUShiftCaller
