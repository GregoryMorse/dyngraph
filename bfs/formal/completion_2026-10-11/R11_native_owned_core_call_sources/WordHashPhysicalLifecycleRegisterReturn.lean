import WordHashPhysicalLifecycle
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalLifecycleRegisterReturn
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

theorem birth_registers {width : Nat} (base capacity : Nat) (current : Frame width)
    (prepared : Option (Frame width)) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (fits : base+capacity<2^width)
    (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalLifecycle.birth base current prepared physical).1.store.registers=physical.store.registers := by
  have result:=WordHashPhysicalLifecycle.birth_refines base capacity current prepared stack physical h fits space
  have restored:=WordHashInteriorLifecycle.birth_store current prepared stack
  exact result.1.registers.trans
    ((congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) restored).trans h.registers.symm)

theorem metadata_registers {width : Nat} (base capacity : Nat) (frame : Frame width)
    (params : WordHashSeedMetadata.Params width) (lane : Bool) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (fits : base+capacity<2^width)
    (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalLifecycle.metadata base frame params lane physical).core.store.registers=physical.store.registers := by
  have result:=WordHashPhysicalLifecycle.metadata_refines base capacity frame params lane stack physical h fits space
  have restored:=(WordHashInteriorLifecycle.metadata_restored frame params lane stack).1
  exact result.1.registers.trans
    ((congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) restored).trans h.registers.symm)

theorem install_registers {width : Nat} (base capacity : Nat) (frame : Frame width)
    (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+79≤capacity) :
    (WordHashPhysicalLifecycle.install base frame made creation physical).core.store.registers=physical.store.registers := by
  have result:=WordHashPhysicalLifecycle.install_refines base capacity frame made creation stack physical h fits space
  have restored:=WordHashInteriorLifecycle.install_store frame made creation stack
  exact result.1.registers.trans
    ((congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) restored).trans h.registers.symm)

end DynamicLexBFS.WordHashPhysicalLifecycleRegisterReturn
