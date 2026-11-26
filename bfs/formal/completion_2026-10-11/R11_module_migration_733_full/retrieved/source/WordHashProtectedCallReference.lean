module
public import WordHashCommonBackendOwnedProtectedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashProtectedCallReference
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedProtectedCall (saveCode restoreCode savedPhysical calledPhysical reference)
open WordHashInteriorUnlinkCost (StackState)

def pushed {width : Nat} (stack : StackState width) : StackState width :=
  WordHashInteriorUnlinkCost.run saveCode stack

def supplied {width : Nat} (base : Word width) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : WordHashCallerIngress.Input width :=
  WordHashCommonBackendOwnedArguments.input args (savedPhysical base physical).core.store.heap

def staged {width : Nat} (base : Word width) (args : Arguments width) (stack : StackState width)
    (physical : WordHashPhysicalControl.State width) : StackState width :=
  let saved:=pushed stack
  {saved with store:=WordHashCallerIngress.run (supplied base args physical) WordHashCallerIngress.program saved.store}

def raw {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalControl.State width) :=
  WordHashInteriorCoreCost.executeRaw args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) (staged base args stack physical)

def restored {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width) (heap : Word width→Word width)
    (stack : StackState width) (physical : WordHashPhysicalControl.State width) : StackState width :=
  WordHashInteriorUnlinkCost.run restoreCode (raw base kind args heap stack physical).1

theorem saved_refines {width : Nat} (base : Word width) (capacity : Nat)
    (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (fits : base.val+capacity<2^width) (space : stack.words.length+79≤capacity) :
    WordHashPhysicalStack.Rep base.val capacity (pushed stack) (savedPhysical base physical).core := by
  have saved:=WordHashPhysicalStack.caller_save_refines base.val capacity stack physical.core h fits space
  rw [←WordHashPhysicalStack.step_save_code_equal] at saved
  exact saved

theorem saved_budget {width : Nat} (capacity : Nat) (frame : WordHashFlatControl.Frame width) (stack : StackState width)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words frame) :
    WordHashPhysicalCore.Budget capacity (pushed stack).words frame := by
  have output:=WordHashInteriorStepCost.save_output WordHashCallerLayout.locations stack
  have words:=congrArg StackState.words output
  change WordHashPhysicalCore.Budget capacity
    (WordHashInteriorUnlinkCost.run (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) stack).words frame
  rw [words]
  change (WordHashCallerLayout.locations.map stack.store.registers++stack.words).length+8+4*(frame.count.val+1)≤capacity ∧
    (frame.tag.val=1→(WordHashCallerLayout.locations.map stack.store.registers++stack.words).length+8+4*(frame.otherCount.val+1)≤capacity)
  simp only [List.length_append,List.length_map,WordHashCallerLayout.location_count]
  constructor
  · have bound:=space.1;omega
  · intro active;have bound:=space.2 active;omega

theorem called_eq {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) :
    calledPhysical base kind args physical=
      WordHashPhysicalCore.execute base.val args.limit args.frame args.packet
        (WordHashCommonBackendOwnedMarshalInput.edit kind args)
        (WordHashCommonBackendOwnedMarshal.reference args (savedPhysical base physical)).core :=
  WordHashCommonBackendOwnedMarshalInput.core_reference width base kind args (savedPhysical base physical)

theorem called_refines {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    WordHashPhysicalCore.ResultRep base.val capacity (raw base kind args heap stack physical)
      (calledPhysical base kind args physical) := by
  have saved:=saved_refines base capacity stack physical h geometry.fits (by have bound:=space.1;omega)
  have entered:=WordHashPhysicalCaller.ingress_refines base.val capacity (supplied base args physical)
    WordHashCallerIngress.program (pushed stack) (savedPhysical base physical).core saved
  have stagedMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→(staged base args stack physical).store.heap a=heap a := by
    intro a ha
    change (WordHashCallerIngress.run (supplied base args physical) WordHashCallerIngress.program (pushed stack).store).heap a=heap a
    rw [WordHashCallerIngress.heap_output]
    change (WordHashInteriorUnlinkCost.run (WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations) stack).store.heap a=heap a
    rw [WordHashInteriorStepCost.save_output]
    exact memory a ha
  have result:=WordHashPhysicalCore.execute_refines base.val capacity args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) (staged base args stack physical)
    (WordHashCommonBackendOwnedMarshal.reference args (savedPhysical base physical)).core entered stagedMemory geometry
    (saved_budget capacity args.frame stack space)
  rw [←called_eq base kind args physical] at result
  exact result

theorem restore_refines {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    WordHashPhysicalStack.Rep base.val capacity (restored base kind args heap stack physical)
      (reference base kind args physical).core := by
  have called:=called_refines base capacity kind args heap stack physical h memory geometry space
  have result:=WordHashPhysicalStack.caller_restore_refines base.val capacity
    (raw base kind args heap stack physical).1 (calledPhysical base kind args physical).core called.stack geometry.fits
  rw [←WordHashPhysicalStack.step_restore_code_equal] at result
  exact result

theorem registers_and_sp {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit) (args : Arguments width)
    (heap : Word width→Word width) (stack : StackState width) (physical : WordHashPhysicalControl.State width)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalStepEntry.Budget capacity stack.words args.frame) :
    (reference base kind args physical).core.store.registers=physical.core.store.registers ∧
      (reference base kind args physical).core.sp=physical.core.sp := by
  have returned:=restore_refines base capacity kind args heap stack physical h memory geometry space
  have words : (raw base kind args heap stack physical).1.words=
      WordHashCallerLayout.locations.map stack.store.registers++stack.words :=
    (WordHashInteriorCoreCost.execute_words args.limit args.frame heap args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) (staged base args stack physical)).trans
      (congrArg StackState.words (WordHashInteriorStepCost.save_output WordHashCallerLayout.locations stack))
  have output:=WordHashInteriorStepCost.restore_complete (raw base kind args heap stack physical).1
    stack.store.registers stack.words words
  refine ⟨returned.registers.trans (output.1.trans h.registers.symm),?_⟩
  apply Fin.ext
  have remaining : (restored base kind args heap stack physical).words=stack.words := output.2.1
  have lengths : (restored base kind args heap stack physical).words.length=stack.words.length :=
    congrArg List.length remaining
  have height : (reference base kind args physical).core.sp.val=base.val+stack.words.length :=
    returned.height.trans (congrArg (fun count : Nat=>base.val+count) lengths)
  exact height.trans h.height.symm

end DynamicLexBFS.WordHashProtectedCallReference
