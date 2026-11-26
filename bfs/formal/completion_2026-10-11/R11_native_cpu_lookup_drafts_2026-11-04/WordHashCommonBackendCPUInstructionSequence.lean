module
public import WordHashCommonBackendCPUStackCode
public import WordHashCommonBackendCPUCallbackCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInstructionSequence
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUCallbackContinuation (logicalAfter)

def after (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (instruction : WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.stackOnly instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendOwnedCaller.State dataWidth :=
  let called:=logicalAfter dataWidth entry physical logical
  lift dataWidth called (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported) (backend dataWidth called)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem instruction_ready (dataWidth : Nat) (base : Word dataWidth)
    (instruction : WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.stackOnly instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let source:=WordHashCommonBackendStackCode.instruction dataWidth base instruction supported
    let following:=lift dataWidth logical (WordHashCommonBackendMachine.execute source (backend dataWidth logical)).1
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).1.core.memory following ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalStack.execute base.val instruction reference) ∧
    Cache dataWidth (backend dataWidth following) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).2≤448 := by
  obtain ⟨address,value,full⟩:=original
  have actual:=WordHashCommonBackendCPUStackCode.correct_cost dataWidth base
    (WordHashStackPrimitive.compile instruction) (WordHashCommonBackendStackCode.instruction_supported instruction supported)
    physical logical represented ⟨reference,address,value⟩ full cache
  have source:=WordHashCommonBackendCore.instruction_refines dataWidth base instruction supported
    (backend dataWidth logical) reference ⟨address,value,full⟩ cache
  refine ⟨actual.1,?_,?_,Nat.le_trans actual.2
    (Nat.mul_le_mul_left 56 (WordHashStackPrimitive.compiled_nodes instruction))⟩
  · rw [WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.1
  · rw [WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact source.2

theorem ready (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (instruction : WordHashInteriorUnlinkCost.Instruction) (supported : WordHashPhysicalStack.stackOnly instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let source:=WordHashCommonBackendMachine.Program.sequence (.callback entry)
      (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported)
    let updated:=WordHashPhysicalStack.execute base.val instruction
      {reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1}
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).1.core.memory
      (after dataWidth base entry instruction supported physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base entry instruction supported physical logical)) updated ∧
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile source) physical).1.core.memory updated ∧
    Cache dataWidth (backend dataWidth (after dataWidth base entry instruction supported physical logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile source) physical).2≤WordHashCommonROMNativeCall.allowance+503 := by
  have called:=WordHashCommonBackendCPUCallbackCore.reference_correct dataWidth entry
    physical logical represented reference original cache
  have next:=instruction_ready dataWidth base instruction supported
    (WordHashCommonBackendCPUCallback.run dataWidth entry physical).1 (logicalAfter dataWidth entry physical logical)
    {reference with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.store).1}
    called.1 called.2.1 called.2.2.2.1
  have sequence (first second : WordHashCommonBackendMachine.Program dataWidth)
      (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.sequence first second)) state=
        let one:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile first) state
        let two:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile second) one.1
        (two.1,one.2+two.2) := rfl
  have bank : Rep dataWidth (WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile (.sequence (.callback entry)
        (WordHashCommonBackendStackCode.instruction dataWidth base instruction supported))) physical).1.core.memory
      (after dataWidth base entry instruction supported physical logical) := by
    rw [sequence]
    exact next.1
  refine ⟨bank,next.2.1,WordHashCommonBackendCPUStoredCore.transport dataWidth _
    (after dataWidth base entry instruction supported physical logical) bank _ next.2.1,next.2.2.1,?_⟩
  rw [sequence]
  have scalar (a b limit : Nat) (ha : a≤limit+55) (hb : b≤448) : a+b≤limit+503 := by omega
  exact scalar _ _ _ called.2.2.2.2 next.2.2.2

end DynamicLexBFS.WordHashCommonBackendCPUInstructionSequence
