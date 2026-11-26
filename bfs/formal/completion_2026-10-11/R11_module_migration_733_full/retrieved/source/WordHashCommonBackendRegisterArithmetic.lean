module
public import WordHashCommonBackendBinary
public import WordHashCommonBackendShiftRegister

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRegisterArithmetic
open WordHashLookupPacket (Word word)
open WordHashInteriorUnlinkCost (Source)
open WordHashCallerIR (Location)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendPairGuard (meaning)
open WordHashCommonBackendShiftRegister (Direction)

inductive Op where
  | copy (source : Source) (destination : Location)
  | bump (up : Bool) (source : Source) (destination : Location)
  | shift (direction : Direction) (source amount : Source) (destination : Location)
  | binary (subtract : Bool) (left : Source) (right destination : Location)

def copyCode (width : Nat) (source : Source) (destination : Location) : Program width :=
  .sequence (WordHashCommonBackendActions.source width source)
    (WordHashCommonBackendActions.writeRegister width destination)

def bumpCode (width : Nat) (up : Bool) (source : Source) (destination : Location) : Program width :=
  .sequence (WordHashCommonBackendActions.source width source)
    (.sequence (WordHashCommonBackendActions.bump width up .value)
      (WordHashCommonBackendActions.writeRegister width destination))

def value {width : Nat} (op : Op) (physical : WordHashPhysicalStack.State width) : Word width :=
  match op with
  | .copy source _ => meaning source physical
  | .bump up source _ => word width (if up then (meaning source physical).val+1 else (meaning source physical).val-1)
  | .shift direction source amount _ => WordHashCommonBackendShiftRegister.value direction (meaning source physical) (meaning amount physical)
  | .binary subtract left right _ => WordHashCommonBackendBinary.calculate subtract (meaning left physical) (physical.store.registers right)

def destination : Op→Location
  | .copy _ target | .bump _ _ target | .shift _ _ _ target | .binary _ _ _ target => target

def reference {width : Nat} (op : Op) (physical : WordHashPhysicalStack.State width) : WordHashPhysicalStack.State width :=
  {physical with store:=WordHashFlatCaller.write physical.store (destination op) (value op physical)}

def run (width : Nat) (op : Op) (state : State width) : State width×Nat :=
  match op with
  | .copy source target => execute (copyCode width source target) state
  | .bump up source target => execute (bumpCode width up source target) state
  | .shift direction source amount target => WordHashCommonBackendShiftRegister.run width direction source amount target state
  | .binary subtract left right target => execute (WordHashCommonBackendBinary.program width subtract left right target) state

theorem copy_correct_cost (width : Nat) (source : Source) (target : Location) (state : State width)
    (physical : WordHashPhysicalStack.State width) (h : CoreRep width state physical) (cache : Cache width state) :
    CoreRep width (run width (.copy source target) state).1 (reference (.copy source target) physical) ∧
    Cache width (run width (.copy source target) state).1 ∧ (run width (.copy source target) state).2≤10 := by
  obtain ⟨address,oldValue,represented⟩:=h
  have loaded:=WordHashCommonBackendAtomic.source_refines width source state ⟨physical,address,oldValue⟩ represented cache
  have written:=WordHashCommonBackendAtomic.write_register_refines width target
    (execute (WordHashCommonBackendActions.source width source) state).1 _ loaded.1 loaded.2
  refine ⟨?_,?_,?_⟩
  · change CoreRep width (execute (copyCode width source target) state).1 _
    rw [copyCode,WordHashCommonBackendMachine.sequence_state]
    exact WordHashCommonBackendCore.full_core width _ _ written.1
  · change Cache width (execute (copyCode width source target) state).1
    rw [copyCode,WordHashCommonBackendMachine.sequence_state]
    exact written.2
  · have first:=WordHashCommonBackendAtomic.source_count width source state
    have last:=WordHashCommonBackendActions.write_register_count width target
      (execute (WordHashCommonBackendActions.source width source) state).1
    change (execute (copyCode width source target) state).2≤10
    rw [copyCode,WordHashCommonBackendMachine.sequence_count]
    exact Nat.add_le_add first last

theorem bump_correct_cost (width : Nat) (up : Bool) (source : Source) (target : Location) (state : State width)
    (physical : WordHashPhysicalStack.State width) (h : CoreRep width state physical) (cache : Cache width state) :
    CoreRep width (run width (.bump up source target) state).1 (reference (.bump up source target) physical) ∧
    Cache width (run width (.bump up source target) state).1 ∧ (run width (.bump up source target) state).2≤17 := by
  obtain ⟨address,oldValue,represented⟩:=h
  have loaded:=WordHashCommonBackendAtomic.source_refines width source state ⟨physical,address,oldValue⟩ represented cache
  have changed:=WordHashCommonBackendAtomic.bump_refines width up .value
    (execute (WordHashCommonBackendActions.source width source) state).1 _ loaded.1 loaded.2
  have written:=WordHashCommonBackendAtomic.write_register_refines width target
    (execute (WordHashCommonBackendActions.bump width up .value)
      (execute (WordHashCommonBackendActions.source width source) state).1).1 _ changed.1 changed.2
  refine ⟨?_,?_,?_⟩
  · change CoreRep width (execute (bumpCode width up source target) state).1 _
    rw [bumpCode,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    exact WordHashCommonBackendCore.full_core width _ _ written.1
  · change Cache width (execute (bumpCode width up source target) state).1
    rw [bumpCode,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    exact written.2
  · have first:=WordHashCommonBackendAtomic.source_count width source state
    have middle:=WordHashCommonBackendActions.bump_count width up .value
      (execute (WordHashCommonBackendActions.source width source) state).1
    have last:=WordHashCommonBackendActions.write_register_count width target
      (execute (WordHashCommonBackendActions.bump width up .value)
        (execute (WordHashCommonBackendActions.source width source) state).1).1
    change (execute (bumpCode width up source target) state).2≤17
    rw [bumpCode,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count]
    cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at middle <;> omega

theorem run_correct_cost (width : Nat) (op : Op) (state : State width)
    (physical : WordHashPhysicalStack.State width) (h : CoreRep width state physical) (cache : Cache width state) :
    CoreRep width (run width op state).1 (reference op physical) ∧
    Cache width (run width op state).1 ∧ (run width op state).2≤24 := by
  cases op with
  | copy source target =>
    have result:=copy_correct_cost width source target state physical h cache
    exact ⟨result.1,result.2.1,Nat.le_trans result.2.2 (by decide)⟩
  | bump up source target =>
    have result:=bump_correct_cost width up source target state physical h cache
    exact ⟨result.1,result.2.1,Nat.le_trans result.2.2 (by decide)⟩
  | shift direction source amount target =>
    exact WordHashCommonBackendShiftRegister.run_correct_cost width direction source amount target state physical h cache
  | binary subtract left right target =>
    obtain ⟨address,oldValue,represented⟩:=h
    have result:=WordHashCommonBackendBinary.program_refines width subtract left right target state
      ⟨physical,address,oldValue⟩ represented cache
    have counted:=WordHashCommonBackendBinary.program_count width subtract left right target state
    exact ⟨WordHashCommonBackendCore.full_core width _ _ result.1,result.2,Nat.le_trans counted (by decide)⟩

theorem reference_heap (width : Nat) (op : Op) (physical : WordHashPhysicalStack.State width) :
    (reference op physical).store.heap=physical.store.heap := rfl

end DynamicLexBFS.WordHashCommonBackendRegisterArithmetic
