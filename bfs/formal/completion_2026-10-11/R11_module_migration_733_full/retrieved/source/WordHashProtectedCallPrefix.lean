module
public import WordHashProtectedCallReference

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashProtectedCallPrefix
open WordHashLookupPacket (Word)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)

attribute [local irreducible] WordHashProtectedCallReference.restored
  WordHashCommonBackendOwnedProtectedCall.reference

theorem restored_words {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width) :
    (WordHashProtectedCallReference.restored base kind args heap stack physical).words=stack.words := by
  have words : (WordHashProtectedCallReference.raw base kind args heap stack physical).1.words=
      WordHashCallerLayout.locations.map stack.store.registers++stack.words :=
    (WordHashInteriorCoreCost.execute_words args.limit args.frame heap args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) (WordHashProtectedCallReference.staged base args stack physical)).trans
      (congrArg StackState.words (WordHashInteriorStepCost.save_output WordHashCallerLayout.locations stack))
  unfold WordHashProtectedCallReference.restored
  generalize computed : WordHashProtectedCallReference.raw base kind args heap stack physical=called at words ⊢
  have output:=WordHashInteriorStepCost.restore_complete called.1 stack.store.registers stack.words words
  exact output.2.1

theorem reference_prefix {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    WordHashPhysicalStack.StackRep base.val stack.words
      (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical).core.store.heap := by
  have returned:=WordHashProtectedCallReference.restore_refines base capacity kind args heap stack physical h memory geometry space
  have remaining:=restored_words base kind args heap stack physical
  generalize computed : WordHashProtectedCallReference.restored base kind args heap stack physical=logical at returned remaining
  generalize completed : WordHashCommonBackendOwnedProtectedCall.reference base kind args physical=actual at returned ⊢
  have result:=returned.stack
  rw [remaining] at result
  exact result

end DynamicLexBFS.WordHashProtectedCallPrefix
