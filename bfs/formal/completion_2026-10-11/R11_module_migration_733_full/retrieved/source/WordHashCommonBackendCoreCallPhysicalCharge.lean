module
public import WordHashCommonBackendCorePhysicalCharge
public import WordHashCommonBackendOwnedCoreCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCoreCallPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendControlState (Rep)
open WordHashInteriorUnlinkCost (StackState)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashPhysicalCoreCost.executeProfile

def profile {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendCorePhysicalCharge.profile base kind
    (WordHashCommonBackendOwnedMarshal.reference args physical).core

def factor : Nat := WordHashCommonBackendCorePhysicalCharge.factor+648
def wordFactor : Nat := factor*(WordHashPhysicalCoreCost.factor*8192)

theorem profile_alignment {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) :
    profile base kind args physical=WordHashPhysicalCoreCost.executeProfile base.val args.limit args.frame args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args)
      (WordHashCommonBackendOwnedMarshal.reference args physical).core := by
  unfold profile WordHashCommonBackendCorePhysicalCharge.profile
  rw [WordHashCommonBackendOwnedMarshalInput.input_eq]
  cases kind <;> rfl

theorem profile_positive {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : 1≤(profile base kind args physical).2 :=
  WordHashCommonBackendCorePhysicalCharge.profile_positive base kind _

theorem charge {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (hword : 7<2^width) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedCoreCall.charge base kind args physical≤factor*(profile base kind args physical).2 := by
  have child:=WordHashCommonBackendCorePhysicalCharge.charge base kind hword
    (WordHashCommonBackendOwnedMarshal.reference args physical).core
  have fixedPart : 648≤648*(profile base kind args physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 648 (profile_positive base kind args physical)
  change _≤WordHashCommonBackendCorePhysicalCharge.factor*(profile base kind args physical).2 at child
  unfold factor WordHashCommonBackendOwnedCoreCall.charge
  rw [Nat.add_mul]
  omega

theorem profile_word_charge {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit)
    (args : Arguments width) (heap : Word width→Word width) (stack : StackState width)
    (physical : WordHashPhysicalControl.State width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words args.frame) :
    (profile base kind args physical).2≤(WordHashPhysicalCoreCost.factor*8192)*
      (WordHashABIResidentCore.execute args.limit args.frame heap args.packet
        (WordHashCommonBackendOwnedMarshalInput.edit kind args)).work := by
  let supplied:=WordHashCommonBackendOwnedArguments.input args physical.core.store.heap
  let staged : StackState width:={stack with store:=WordHashCallerIngress.run supplied WordHashCallerIngress.program stack.store}
  have entered:=WordHashPhysicalCaller.ingress_refines base.val capacity supplied WordHashCallerIngress.program
    stack physical.core represented
  have stagedMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→staged.store.heap a=heap a := by
    intro a ha
    change (WordHashCallerIngress.run supplied WordHashCallerIngress.program stack.store).heap a=heap a
    rw [WordHashCallerIngress.heap_output]
    exact memory a ha
  rw [profile_alignment]
  exact WordHashPhysicalCoreCost.execute_word_charge base.val capacity args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) staged
    (WordHashCommonBackendOwnedMarshal.reference args physical).core entered stagedMemory geometry space

theorem word_charge {width : Nat} (base : Word width) (capacity : Nat) (kind : Edit)
    (args : Arguments width) (hword : 7<2^width) (heap : Word width→Word width) (stack : StackState width)
    (physical : WordHashPhysicalControl.State width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words args.frame) :
    WordHashCommonBackendOwnedCoreCall.charge base kind args physical≤wordFactor*
      (WordHashABIResidentCore.execute args.limit args.frame heap args.packet
        (WordHashCommonBackendOwnedMarshalInput.edit kind args)).work := by
  have scaled:=Nat.mul_le_mul_left factor
    (profile_word_charge base capacity kind args heap stack physical represented memory geometry space)
  rw [←Nat.mul_assoc] at scaled
  exact Nat.le_trans (charge base kind args hword physical) scaled

theorem native_run_word_charge (width : Nat) (base : Word width) (capacity : Nat) (kind : Edit)
    (args : Arguments width) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (heap : Word width→Word width) (stack : StackState width)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words args.frame) :
    (WordHashCommonBackendOwnedCoreCall.run width base kind args state ready hword).2≤wordFactor*
      (WordHashABIResidentCore.execute args.limit args.frame heap args.packet
        (WordHashCommonBackendOwnedMarshalInput.edit kind args)).work := by
  have actual:=WordHashCommonBackendOwnedCoreCall.run_correct_cost width base kind args state ready hword input physical h cache owned
  exact Nat.le_trans actual.charged (word_charge base capacity kind args hword heap stack physical represented memory geometry space)
end DynamicLexBFS.WordHashCommonBackendCoreCallPhysicalCharge
