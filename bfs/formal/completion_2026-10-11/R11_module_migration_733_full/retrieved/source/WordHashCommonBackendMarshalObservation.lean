module
public import WordHashCommonBackendOwnedMarshalInput
public import WordHashPhysicalCoreObservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendMarshalObservation
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashInteriorUnlinkCost (StackState)

theorem core_agrees (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (kind : Edit)
    (args : Arguments dataWidth) (heap : Word dataWidth→Word dataWidth) (stack : StackState dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth)
    (h : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity args.limit args.frame)
    (space : WordHashPhysicalCore.Budget capacity stack.words args.frame) :
    let actual:=WordHashCommonBackendOwnedCore.reference base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core
    let expected:=WordHashPhysicalCore.execute base.val args.limit args.frame args.packet
      (WordHashCommonBackendOwnedMarshalInput.edit kind args) physical.core
    actual.frame=expected.frame ∧ actual.accepted=expected.accepted ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→actual.core.store.heap a=expected.core.store.heap a := by
  let supplied:=WordHashCommonBackendOwnedArguments.input args physical.core.store.heap
  let staged : StackState dataWidth:={stack with store:=WordHashCallerIngress.run supplied WordHashCallerIngress.program stack.store}
  have entered:=WordHashPhysicalCaller.ingress_refines base.val capacity supplied WordHashCallerIngress.program stack physical.core h
  have stagedMemory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→staged.store.heap a=heap a := by
    intro a ha
    change (WordHashCallerIngress.run supplied WordHashCallerIngress.program stack.store).heap a=heap a
    rw [WordHashCallerIngress.heap_output]
    exact memory a ha
  have result:=WordHashPhysicalCoreObservation.execute_congr base.val capacity args.limit args.frame heap args.packet
    (WordHashCommonBackendOwnedMarshalInput.edit kind args) staged stack
    (WordHashCommonBackendOwnedMarshal.reference args physical).core physical.core entered h stagedMemory memory geometry space space
  rw [WordHashCommonBackendOwnedMarshalInput.core_reference dataWidth base kind args physical]
  exact result

end DynamicLexBFS.WordHashCommonBackendMarshalObservation
