import WordHashPhysicalProducer
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCandidateRegisterReturn
open WordHashLookupPacket (Word)
open WordHashInteriorUnlinkCost (StackState)

theorem registers {width : Nat} (base capacity : Nat) (bits raw : Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+6≤capacity) :
    (WordHashPhysicalProducer.candidate base bits raw physical).1.store.registers=physical.store.registers := by
  have result:=WordHashPhysicalProducer.candidate_refines base capacity bits raw stack physical h fits space
  have same:=WordHashInteriorCandidate.store bits raw stack
  exact result.1.registers.trans ((congrArg (fun store : WordHashFlatCaller.Store width=>store.registers) same).trans h.registers.symm)

theorem stack_pointer {width : Nat} (base capacity : Nat) (bits raw : Word width)
    (stack : StackState width) (physical : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack physical)
    (fits : base+capacity<2^width) (space : stack.words.length+6≤capacity) :
    (WordHashPhysicalProducer.candidate base bits raw physical).1.sp=physical.sp := by
  have result:=WordHashPhysicalProducer.candidate_refines base capacity bits raw stack physical h fits space
  have words:=WordHashInteriorCandidate.words bits raw stack
  apply Fin.ext
  exact (result.1.height.trans (congrArg (fun values : List (Word width)=>base+values.length) words)).trans h.height.symm

end DynamicLexBFS.WordHashCandidateRegisterReturn
