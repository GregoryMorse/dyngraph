import WordHashCommonBackendCPUCallback
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCallbackContinuation
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULenses (memory)
open WordHashCommonBackendCPUPrimitive (lift metadataRegister)
open WordHashCommonBackendCPUCallback (restored called run)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

attribute [local reducible] WordHashCommonROMLayout.layout

def typedAfter (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget)) : WordHashCommonRAM.Typed (layout dataWidth budget) :=
  ⟨WordHashCompiledBody.run (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)) typed.core,
    word (layout dataWidth budget).addressWidth (WordHashCodeCompile.size (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source key)))⟩

attribute [local irreducible] WordHashCommonROMLayout.layout

def logicalAfter (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) : WordHashCommonBackendOwnedCaller.State dataWidth :=
  lift logical (called dataWidth key physical).1

def Ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget)) : Prop :=
  WordHashCommonBackendCPUInstructions.Rep dataWidth physical.core.memory logical ∧
  WordHashCommonRAM.Rep (layout dataWidth budget) (memory logical) typed ∧
  WordHashCommonBackendRepresentation.Cache dataWidth logical.current.control.bank.bank.backend

theorem native_typed (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (called dataWidth key physical).1.core.memory (typedAfter dataWidth key typed) := by
  have initial:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical ready.1 typed ready.2.1 ready.2.2
  exact (WordHashCommonROMNativeCall.invoke_correct_cost dataWidth key (restored dataWidth physical) typed
    initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1 initial.2.2.2.2).1

theorem logical_typed (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (memory (logicalAfter dataWidth key physical logical)) (typedAfter dataWidth key typed) := by
  exact native_typed dataWidth key physical logical typed ready

theorem logical_cache (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    WordHashCommonBackendRepresentation.Cache dataWidth (logicalAfter dataWidth key physical logical).current.control.bank.bank.backend := by
  have initial:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical ready.1 typed ready.2.1 ready.2.2
  have native:=WordHashCommonROMNativeCall.invoke_correct_cost dataWidth key (restored dataWidth physical) typed
    initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1 initial.2.2.2.2
  have directory:=WordHashCommonROMNativeCall.invoke_directory dataWidth key (restored dataWidth physical) typed
    initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1 initial.2.2.2.2
  have rom:=WordHashCommonROMNativeCall.invoke_ROM dataWidth key (restored dataWidth physical) typed
    initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1 initial.2.2.2.2
  exact ⟨native.2.1.trans initial.2.1,native.2.2.1.trans initial.2.2.1,directory,rom⟩

theorem physical_typed (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (run dataWidth key physical).1.core.memory (typedAfter dataWidth key typed) := by
  exact WordHashCommonBackendCPUCache.typed_transport dataWidth _ (logicalAfter dataWidth key physical logical)
    (WordHashCommonBackendCPUCallback.representation dataWidth key physical logical ready.1 typed ready.2.1 ready.2.2)
    _ (logical_typed dataWidth key physical logical typed ready)

theorem physical_mask_bank (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (run dataWidth key physical).1.mask=(run dataWidth key physical).1.core.memory (WordHashCommonBackendCPURestore.maskCell dataWidth) := by
  rw [WordHashCommonBackendCPUCallback.run_state]
  exact (WordHashCommonBackendCPUCommit.program_mask dataWidth _).trans
    (WordHashCommonBackendCPUCommit.program_frame dataWidth _ _ (WordHashCommonBackendCPURestore.mask_ne_cell dataWidth)).symm

attribute [local irreducible] WordHashCommonBackendCPUCallback.run

theorem physical_cache (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    WordHashCommonBackendRepresentation.Cache dataWidth
      {logical.current.control.bank.bank.backend with machine:=(run dataWidth key physical).1} := by
  have represented:=WordHashCommonBackendCPUCallback.representation dataWidth key physical logical ready.1 typed ready.2.1 ready.2.2
  have cache:=logical_cache dataWidth key physical logical typed ready
  have initial:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical ready.1 typed ready.2.1 ready.2.2
  have native:=WordHashCommonROMNativeCall.invoke_correct_cost dataWidth key (restored dataWidth physical) typed
    initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1 initial.2.2.2.2
  have actual:=WordHashCommonBackendCPUCallback.run_state dataWidth key physical
  have baseSame:=congrArg (fun state : WordHashCommonMetadataMachine.State (layout dataWidth budget)=>state.base) actual
  constructor
  · exact baseSame.trans ((WordHashCommonBackendCPUCommit.program_base dataWidth (called dataWidth key physical).1).trans
      (native.2.1.trans initial.2.1))
  constructor
  · have bank:=represented.bank (metadataRegister .mask)
    have matched: (run dataWidth key physical).1.mask=(called dataWidth key physical).1.mask :=
      (physical_mask_bank dataWidth key physical).trans bank
    exact matched.trans cache.2.1
  constructor
  · exact WordHashCommonBackendCPUCache.directory_transport dataWidth _ _ represented cache.2.2.1
  · exact WordHashCommonBackendCPUCache.rom_transport dataWidth _ _ represented cache.2.2.2

theorem advance_ready (dataWidth : Nat) (key : WordHashCommonFamily.Entry)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (ready : Ready dataWidth physical logical typed) :
    Ready dataWidth (run dataWidth key physical).1 (logicalAfter dataWidth key physical logical) (typedAfter dataWidth key typed) := by
  exact ⟨WordHashCommonBackendCPUCallback.representation dataWidth key physical logical ready.1 typed ready.2.1 ready.2.2,
    logical_typed dataWidth key physical logical typed ready,logical_cache dataWidth key physical logical typed ready⟩

end DynamicLexBFS.WordHashCommonBackendCPUCallbackContinuation
