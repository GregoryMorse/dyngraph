import WordHashPhysicalPreparation
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparationRegisterReturn
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)

theorem registers {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (supply : Option (Word width)) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalPreparation.prepare base limit frame supply physical).1.store.registers=physical.store.registers := by
  have result:=WordHashPhysicalPreparation.prepare_refines base capacity limit heap frame supply stack physical h fits space
  have same:=WordHashInteriorPreparation.store limit heap frame supply stack
  exact result.1.registers.trans ((congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) same).trans h.registers.symm)

theorem stack_pointer {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (supply : Option (Word width)) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalPreparation.prepare base limit frame supply physical).1.sp=physical.sp :=
  WordHashPhysicalPreparation.prepare_returns_sp base capacity limit heap frame supply stack physical h fits space

theorem saved_prefix {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (supply : Option (Word width)) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    WordHashPhysicalStack.StackRep base stack.words
      (WordHashPhysicalPreparation.prepare base limit frame supply physical).1.store.heap := by
  have result:=WordHashPhysicalPreparation.prepare_refines base capacity limit heap frame supply stack physical h fits space
  have words:=WordHashInteriorPreparation.words limit heap frame supply stack
  generalize expectedEq : WordHashInteriorPreparation.raw limit heap frame supply stack=expected at result words
  generalize actualEq : WordHashPhysicalPreparation.prepare base limit frame supply physical=actual at result ⊢
  have preserved:=result.1.stack
  rw [words] at preserved
  exact preserved

theorem heap_outside {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (supply : Option (Word width)) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity)
    (address : Word width) (outside : WordHashPhysicalStack.outside base capacity address) :
    (WordHashPhysicalPreparation.prepare base limit frame supply physical).1.store.heap address=physical.store.heap address := by
  have result:=WordHashPhysicalPreparation.prepare_refines base capacity limit heap frame supply stack physical h fits space
  have same:=result.1.heap address outside
  rw [WordHashInteriorPreparation.store] at same
  exact same.trans (h.heap address outside).symm

end DynamicLexBFS.WordHashPreparationRegisterReturn
