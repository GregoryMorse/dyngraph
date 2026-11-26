module
public import WordHashCommonBackendCPUFields
public import WordHashCommonBackendLeftShift

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUWordShift
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State CPURegister)
open WordHashCommonBackendCPULenses (get put)
open WordHashCommonBackendCPUStorage (address)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUPrimitive (ordinary)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

inductive Direction where
  | left | right

def value {cfg : WordHashCommonLayout.Layout} (direction : Direction) (left amount : Word (width cfg)) : Word (width cfg) :=
  match direction with
  | .left => word (width cfg) (left.val*2^amount.val)
  | .right => word (width cfg) (left.val/(2^amount.val))

def «prefix» (dataWidth : Nat) (left amount : CPURegister) :=
  WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth left amount

def suffix (dataWidth : Nat) (destination : CPURegister) : WordHashCommonPrimitive.Program (layout dataWidth budget) :=
  WordHashCommonPrimitive.block [.literal .x (address dataWidth destination),.store .x .y]

def execute (dataWidth : Nat) (direction : Direction) (destination left amount : CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) : WordHashCommonPrimitive.Machine (layout dataWidth budget) × Nat :=
  let loaded:=WordHashCommonPrimitive.execute («prefix» dataWidth left amount) physical
  let shifted:=WordHashCommonPrimitive.put loaded.1 .y (value direction (loaded.1.registers .y) (loaded.1.registers .z))
  let stored:=WordHashCommonPrimitive.execute (suffix dataWidth destination) shifted
  (stored.1,loaded.2.length+1+stored.2.length)

theorem execute_memory (dataWidth : Nat) (direction : Direction) (destination left amount : CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (execute dataWidth direction destination left amount physical).1.memory=
      WordHashCommonRAM.write physical.memory (address dataWidth destination)
        (value direction (physical.memory (address dataWidth left)) (physical.memory (address dataWidth amount))) := rfl

theorem execute_count (dataWidth : Nat) (direction : Direction) (destination left amount : CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (execute dataWidth direction destination left amount physical).2=7 := rfl

theorem execute_rep (dataWidth : Nat) (direction : Direction) (destination left amount : CPURegister)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical.memory state) :
    Rep dataWidth (execute dataWidth direction destination left amount physical).1.memory
      (put state destination (value direction (get state left) (get state amount))) := by
  rw [execute_memory,represented.bank left,represented.bank amount]
  exact WordHashCommonBackendCPUInstructions.bank_write_rep dataWidth _ state represented destination _

theorem right_actual_step (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register) (state : State dataWidth) :
    put state (ordinary destination) (value .right (get state (ordinary left)) (get state (ordinary amount)))=
      WordHashCommonBackendCPUFields.lift dataWidth state
        (WordHashCommonBackendShift.step dataWidth destination left amount (WordHashCommonBackendCPUFields.backend dataWidth state)).1 := rfl

theorem left_actual_step (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register) (state : State dataWidth) :
    put state (ordinary destination) (value .left (get state (ordinary left)) (get state (ordinary amount)))=
      WordHashCommonBackendCPUFields.lift dataWidth state
        (WordHashCommonBackendLeftShift.step dataWidth destination left amount (WordHashCommonBackendCPUFields.backend dataWidth state)).1 := rfl

theorem actual_steps_correct_cost (dataWidth : Nat) (direction : Direction)
    (destination left amount : WordHashCommonPrimitive.Register)
    (physical : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical.memory state) :
    Rep dataWidth (execute dataWidth direction (ordinary destination) (ordinary left) (ordinary amount) physical).1.memory
      (WordHashCommonBackendCPUFields.lift dataWidth state
        (match direction with
         | .left => (WordHashCommonBackendLeftShift.step dataWidth destination left amount (WordHashCommonBackendCPUFields.backend dataWidth state)).1
         | .right => (WordHashCommonBackendShift.step dataWidth destination left amount (WordHashCommonBackendCPUFields.backend dataWidth state)).1)) ∧
    (execute dataWidth direction (ordinary destination) (ordinary left) (ordinary amount) physical).2=7 := by
  have result:=execute_rep dataWidth direction (ordinary destination) (ordinary left) (ordinary amount) physical state represented
  cases direction with
  | left => exact ⟨by rw [left_actual_step] at result;exact result,execute_count dataWidth _ _ _ _ physical⟩
  | right => exact ⟨by rw [right_actual_step] at result;exact result,execute_count dataWidth _ _ _ _ physical⟩

end DynamicLexBFS.WordHashCommonBackendCPUWordShift
