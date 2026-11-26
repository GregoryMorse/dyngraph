module
public import WordHashCommonBackendCPULenses

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInstructions
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonRAM (Memory write)
open WordHashCommonBackendOwnedCaller (CPURegister State)
open WordHashCommonBackendCPULenses (get put memory withMemory)
open WordHashCommonBackendCPUStorage (address)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def Outside (dataWidth : Nat) (target : Word (width (layout dataWidth budget))) : Prop :=
  ∀ register,target≠address dataWidth register

structure Rep (dataWidth : Nat) (physical : Memory (layout dataWidth budget)) (state : State dataWidth) : Prop where
  bank : ∀ register,physical (address dataWidth register)=get state register
  outside : ∀ target,Outside dataWidth target → physical target=memory state target

theorem installed_rep (dataWidth : Nat) (state : State dataWidth) :
    Rep dataWidth (WordHashCommonBackendCPUStorage.install dataWidth state (memory state)).1 state := by
  constructor
  · intro register
    rw [WordHashCommonBackendCPUStorage.install_read,WordHashCommonBackendCPULenses.actual_read]
  · intro target outside
    exact WordHashCommonBackendCPUStorage.install_outside dataWidth state (memory state) target outside

theorem actual_bank (dataWidth : Nat) (physical : Memory (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical state) : WordHashCommonBackendCPUOwnedCopies.BankRep dataWidth physical state := by
  intro register
  exact (represented.bank register).trans (WordHashCommonBackendCPULenses.actual_read dataWidth state register)

theorem bank_write_rep (dataWidth : Nat) (physical : Memory (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical state) (destination : CPURegister) (value : Word (width (layout dataWidth budget))) :
    Rep dataWidth (write physical (address dataWidth destination) value) (put state destination value) := by
  constructor
  · intro register
    rw [WordHashCommonBackendCPULenses.put_read]
    by_cases same : register=destination
    · subst register
      simp only [WordHashCommonRAM.write_same,ite_true]
    · rw [WordHashCommonRAM.write_other]
      · simpa only [same,ite_false] using represented.bank register
      · exact fun eqv=>same (WordHashCommonBackendCPUStorage.address_injective dataWidth eqv)
  · intro target outside
    rw [WordHashCommonRAM.write_other _ _ _ _ (outside destination),WordHashCommonBackendCPULenses.put_memory]
    exact represented.outside target outside

theorem heap_write_rep (dataWidth : Nat) (physical : Memory (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical state) (location value : Word (width (layout dataWidth budget)))
    (safe : Outside dataWidth location) :
    Rep dataWidth (write physical location value) (withMemory state (write (memory state) location value)) := by
  constructor
  · intro register
    rw [WordHashCommonRAM.write_other _ _ _ _ (Ne.symm (safe register)),WordHashCommonBackendCPULenses.get_with_memory]
    exact represented.bank register
  · intro target outside
    rw [WordHashCommonBackendCPULenses.memory_with_memory]
    by_cases same : target=location
    · subst target
      rw [WordHashCommonRAM.write_same,WordHashCommonRAM.write_same]
    · rw [WordHashCommonRAM.write_other _ _ _ _ same,WordHashCommonRAM.write_other _ _ _ _ same]
      exact represented.outside target outside

inductive Instruction (dataWidth : Nat) where
  | literal (destination : CPURegister) (value : Word (width (layout dataWidth budget)))
  | move (destination source : CPURegister)
  | binary (operation : WordHashCommonPrimitive.Operation) (destination left right : CPURegister)
  | load (destination location : CPURegister)
  | store (location source : CPURegister)

def logical {dataWidth : Nat} (instruction : Instruction dataWidth) (state : State dataWidth) : State dataWidth :=
  match instruction with
  | .literal destination value => put state destination value
  | .move destination source => put state destination (get state source)
  | .binary operation destination left right => put state destination (WordHashCommonPrimitive.calculate operation (get state left) (get state right))
  | .load destination location => put state destination (memory state (get state location))
  | .store location source => withMemory state (write (memory state) (get state location) (get state source))

def Safe {dataWidth : Nat} (instruction : Instruction dataWidth) (state : State dataWidth) : Prop :=
  match instruction with
  | .load _ location | .store location _ => Outside dataWidth (get state location)
  | _ => True

def program {dataWidth : Nat} : Instruction dataWidth → WordHashCommonPrimitive.Program (layout dataWidth budget)
  | .literal destination value => WordHashCommonPrimitive.block [
    .literal .y value,.literal .x (address dataWidth destination),.store .x .y]
  | .move destination source => WordHashCommonPrimitive.block [
    .literal .x (address dataWidth source),.load .y .x,.literal .x (address dataWidth destination),.store .x .y]
  | .binary operation destination left right => WordHashCommonPrimitive.block [
    .literal .x (address dataWidth left),.load .y .x,.literal .x (address dataWidth right),.load .z .x,
    .binary operation .y .y .z,.literal .x (address dataWidth destination),.store .x .y]
  | .load destination location => WordHashCommonPrimitive.block [
    .literal .x (address dataWidth location),.load .y .x,.load .y .y,.literal .x (address dataWidth destination),.store .x .y]
  | .store location source => WordHashCommonPrimitive.block [
    .literal .x (address dataWidth location),.load .y .x,.literal .x (address dataWidth source),.load .z .x,.store .y .z]

def memoryStep {dataWidth : Nat} (instruction : Instruction dataWidth) (physical : Memory (layout dataWidth budget)) : Memory (layout dataWidth budget) :=
  match instruction with
  | .literal destination value => write physical (address dataWidth destination) value
  | .move destination source => write physical (address dataWidth destination) (physical (address dataWidth source))
  | .binary operation destination left right => write physical (address dataWidth destination)
      (WordHashCommonPrimitive.calculate operation (physical (address dataWidth left)) (physical (address dataWidth right)))
  | .load destination location => write physical (address dataWidth destination) (physical (physical (address dataWidth location)))
  | .store location source => write physical (physical (address dataWidth location)) (physical (address dataWidth source))

def charge {dataWidth : Nat} : Instruction dataWidth → Nat
  | .literal _ _ => 3
  | .move _ _ => 4
  | .binary .subtract _ _ _ => 8
  | .binary _ _ _ _ => 7
  | .load _ _ | .store _ _ => 5

theorem execute_memory (dataWidth : Nat) (instruction : Instruction dataWidth)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (program instruction) machine).1.memory=memoryStep instruction machine.memory := by
  cases instruction <;> rfl

theorem execute_charge (dataWidth : Nat) (instruction : Instruction dataWidth)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) :
    (WordHashCommonPrimitive.execute (program instruction) machine).2.length=charge instruction := by
  cases instruction with
  | binary operation destination left right =>
    cases operation <;> simp only [program,WordHashCommonPrimitive.block,WordHashCommonPrimitive.execute,
      List.length_append,List.length_nil,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound,charge]
  | literal | move | load | store => rfl

theorem charge_bound (dataWidth : Nat) (instruction : Instruction dataWidth) : charge instruction≤8 := by
  cases instruction with
  | binary operation destination left right => cases operation <;> simp only [charge] <;> decide
  | literal | move | load | store => simp only [charge] <;> decide

theorem memory_step_rep (dataWidth : Nat) (instruction : Instruction dataWidth)
    (physical : Memory (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth physical state) (safe : Safe instruction state) :
    Rep dataWidth (memoryStep instruction physical) (logical instruction state) := by
  cases instruction with
  | literal destination value => exact bank_write_rep dataWidth physical state represented destination value
  | move destination source =>
    change Rep dataWidth (write physical (address dataWidth destination) (physical (address dataWidth source))) _
    rw [represented.bank source]
    exact bank_write_rep dataWidth physical state represented destination (get state source)
  | binary operation destination left right =>
    change Rep dataWidth (write physical (address dataWidth destination)
      (WordHashCommonPrimitive.calculate operation (physical (address dataWidth left)) (physical (address dataWidth right)))) _
    rw [represented.bank left,represented.bank right]
    exact bank_write_rep dataWidth physical state represented destination _
  | load destination location =>
    change Rep dataWidth (write physical (address dataWidth destination) (physical (physical (address dataWidth location)))) _
    rw [represented.bank location,represented.outside (get state location) safe]
    exact bank_write_rep dataWidth physical state represented destination _
  | store location source =>
    change Rep dataWidth (write physical (physical (address dataWidth location)) (physical (address dataWidth source))) _
    rw [represented.bank location,represented.bank source]
    exact heap_write_rep dataWidth physical state represented _ _ safe

theorem execute_rep (dataWidth : Nat) (instruction : Instruction dataWidth)
    (machine : WordHashCommonPrimitive.Machine (layout dataWidth budget)) (state : State dataWidth)
    (represented : Rep dataWidth machine.memory state) (safe : Safe instruction state) :
    Rep dataWidth (WordHashCommonPrimitive.execute (program instruction) machine).1.memory (logical instruction state) := by
  rw [execute_memory]
  exact memory_step_rep dataWidth instruction machine.memory state represented safe

theorem old_region_outside (dataWidth : Nat) (region : WordHashCommonLayout.Region)
    (target : Word (width (layout dataWidth budget))) (inside : WordHashCommonLayout.Within (layout dataWidth budget) region target) :
    Outside dataWidth target := by
  intro register same
  exact Nat.ne_of_lt (WordHashCommonBackendCPUStorage.old_before_cpu dataWidth register region target inside) (congrArg Fin.val same)

theorem reserved_outside (dataWidth offset : Nat) (inside : offset<budget) :
    Outside dataWidth (WordHashCommonROMLayout.address dataWidth budget offset) := by
  intro register same
  exact Nat.ne_of_lt (WordHashCommonBackendCPUStorage.reserved_before_cpu dataWidth offset inside register) (congrArg Fin.val same)

end DynamicLexBFS.WordHashCommonBackendCPUInstructions
