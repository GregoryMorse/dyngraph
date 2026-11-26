module
public import WordHashCommonBackendCPUStackCode
public import WordHashCommonBackendCPUCallbackCore
public import WordHashCommonBackendLookupStep
public import WordHashCommonBackendCPUInstructionSequence

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULookupStep
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUCallbackContinuation (logicalAfter)

def after (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendOwnedCaller.State dataWidth :=
  let called:=logicalAfter dataWidth (.kernel .packetStep) physical logical
  lift dataWidth called (WordHashCommonBackendMachine.execute
    (WordHashCommonBackendStackCode.instruction dataWidth base .decrementFuel True.intro) (backend dataWidth called)).1

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem kernel_ready (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUCallback.run dataWidth (.kernel kernel) physical).1.core.memory
      (logicalAfter dataWidth (.kernel kernel) physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (logicalAfter dataWidth (.kernel kernel) physical logical))
      (WordHashPhysicalLoops.kernelRaw base.val kernel reference) ∧
    Cache dataWidth (backend dataWidth (logicalAfter dataWidth (.kernel kernel) physical logical)) ∧
    (WordHashCommonBackendCPUCallback.run dataWidth (.kernel kernel) physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=WordHashCommonBackendCPUCallbackCore.reference_correct dataWidth (.kernel kernel)
    physical logical represented reference original cache
  have same : {reference with store:=(WordHashCommonSource.reference
      (WordHashCommonFamily.source (.kernel kernel)) reference.store).1}=
      WordHashPhysicalLoops.kernelRaw base.val kernel reference := by
    rw [WordHashCommonBackendLookupStep.kernel_store,WordHashPhysicalLoops.kernelRaw,
      WordHashPhysicalStack.execute_eq_direct]
    rfl
  rw [same] at actual
  exact ⟨actual.1,actual.2.1,actual.2.2.2.1,actual.2.2.2.2⟩

theorem ready (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendLookupStep.program dataWidth base)) physical).1.core.memory (after dataWidth base physical logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth base physical logical))
      (WordHashPhysicalLoops.stepRaw base.val reference) ∧
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendLookupStep.program dataWidth base)) physical).1.core.memory
      (WordHashPhysicalLoops.stepRaw base.val reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth base physical logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendLookupStep.program dataWidth base)) physical).2≤WordHashCommonROMNativeCall.allowance+503 := by
  have actual:=WordHashCommonBackendCPUInstructionSequence.ready dataWidth base (.kernel .packetStep)
    .decrementFuel True.intro physical logical represented reference original cache
  have same : {reference with store:=(WordHashCommonSource.reference
      (WordHashCommonFamily.source (.kernel .packetStep)) reference.store).1}=
      WordHashPhysicalLoops.kernelRaw base.val .packetStep reference := by
    rw [WordHashCommonBackendLookupStep.kernel_store,WordHashPhysicalLoops.kernelRaw,
      WordHashPhysicalStack.execute_eq_direct]
    rfl
  rw [same] at actual
  exact actual

theorem fuel (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCore.fuel dataWidth (backend dataWidth (after dataWidth base physical logical))=
      WordHashCommonBackendCore.fuel dataWidth (backend dataWidth logical)-1 := by
  have actual:=ready dataWidth base physical logical represented reference original cache
  have before:=WordHashCommonBackendCore.fuel_matches dataWidth (backend dataWidth logical) reference original
  have following:=WordHashCommonBackendCore.fuel_matches dataWidth (backend dataWidth (after dataWidth base physical logical)) _ actual.2.1
  have value : (word dataWidth ((WordHashInteriorLookup.fuel reference.store).val-1)).val=
      (WordHashInteriorLookup.fuel reference.store).val-1 :=
    WordHashLookupPacket.word_value _ _ (by have bound:=(WordHashInteriorLookup.fuel reference.store).isLt;omega)
  rw [WordHashPhysicalLoops.step_fuel,value] at following
  exact following.trans (congrArg (fun n=>n-1) before.symm)

theorem fuel_decreases (dataWidth : Nat) (base : Word dataWidth)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical))
    (positive : 0<WordHashCommonBackendCore.fuel dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCore.fuel dataWidth (backend dataWidth (after dataWidth base physical logical))<
      WordHashCommonBackendCore.fuel dataWidth (backend dataWidth logical) := by
  rw [fuel dataWidth base physical logical represented reference original cache]
  exact Nat.sub_lt positive (by decide)

theorem installed_reference (dataWidth : Nat) (base : Word dataWidth)
    (hardware : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    let initial:={hardware with core:={hardware.core with memory:=
      (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendLookupStep.program dataWidth base)) initial).1.core.memory
      (WordHashPhysicalLoops.stepRaw base.val reference) ∧
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendLookupStep.program dataWidth base)) initial).2≤WordHashCommonROMNativeCall.allowance+588 := by
  let initial:={hardware with core:={hardware.core with memory:=
    (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1}}
  have actual:=ready dataWidth base initial logical (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical)
    reference original cache
  refine ⟨actual.2.2.1,?_⟩
  change (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendLookupStep.program dataWidth base)) initial).2≤WordHashCommonROMNativeCall.allowance+588
  rw [WordHashCommonBackendCPUStorage.install_count]
  have scalar (a limit : Nat) (ha : a≤limit+503) : 85+a≤limit+588 := by omega
  exact scalar _ _ actual.2.2.2.2

end DynamicLexBFS.WordHashCommonBackendCPULookupStep
