module
public import WordHashCommonBackendMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRepresentation
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Field)
open WordHashCommonRAM (Memory Typed data)

theorem data_value_eq (cfg : Layout) (left : Word (width cfg)) (right : Word cfg.dataWidth)
    (same : left=data cfg right) : left.val=right.val := congrArg (fun value : Word (width cfg)=>value.val) same

def StoreRep (cfg : Layout) (memory : Memory cfg) (store : WordHashFlatCaller.Store cfg.dataWidth) : Prop :=
  ∃ logical : Typed cfg,WordHashCommonRAM.Rep cfg memory logical ∧ logical.core.store=store

theorem store_project {cfg : Layout} {memory : Memory cfg} {store : WordHashFlatCaller.Store cfg.dataWidth}
    (h : StoreRep cfg memory store) : WordHashCommonFrontends.project cfg memory=store := by
  obtain ⟨logical,rep,same⟩:=h
  exact (WordHashCommonFrontends.project_rep rep).trans same

theorem store_register {cfg : Layout} {memory : Memory cfg} {store : WordHashFlatCaller.Store cfg.dataWidth}
    (h : StoreRep cfg memory store) (location : WordHashCallerIR.Location) :
    memory (WordHashCommonLayout.registerAddress cfg location)=data cfg (store.registers location) := by
  obtain ⟨logical,rep,same⟩:=h
  rw [rep.registers,same]

theorem store_heap {cfg : Layout} {memory : Memory cfg} {store : WordHashFlatCaller.Store cfg.dataWidth}
    (h : StoreRep cfg memory store) (address : Word cfg.dataWidth) :
    memory (data cfg address)=data cfg (store.heap address) := by
  obtain ⟨logical,rep,same⟩:=h
  rw [rep.heap,same]

theorem store_write_register {cfg : Layout} {memory : Memory cfg} {store : WordHashFlatCaller.Store cfg.dataWidth}
    (h : StoreRep cfg memory store) (location : WordHashCallerIR.Location) (value : Word cfg.dataWidth) :
    StoreRep cfg (WordHashCommonRAM.write memory (WordHashCommonLayout.registerAddress cfg location) (data cfg value))
      (WordHashFlatCaller.write store location value) := by
  obtain ⟨logical,rep,same⟩:=h
  exact ⟨_,WordHashCommonRAM.write_register rep location value,by simp only [same]⟩

theorem store_write_heap {cfg : Layout} {memory : Memory cfg} {store : WordHashFlatCaller.Store cfg.dataWidth}
    (h : StoreRep cfg memory store) (address value : Word cfg.dataWidth) :
    StoreRep cfg (WordHashCommonRAM.write memory (data cfg address) (data cfg value))
      {store with heap:=WordHashPhysicalStack.write store.heap address value} := by
  obtain ⟨logical,rep,same⟩:=h
  refine ⟨_,WordHashCommonRAM.write_heap rep address value,?_⟩
  change {logical.core.store with heap:=WordHashHeapSlices.write logical.core.store.heap address value}=
    {store with heap:=WordHashPhysicalStack.write store.heap address value}
  rw [same] <;> rfl

def field {dataWidth : Nat} (reference : WordHashStackPrimitive.Machine dataWidth) : Field → Word dataWidth :=
  fun destination=>match destination with
  | .sp => reference.core.sp
  | .saved destination => WordHashInteriorUnlinkCost.savedGet reference.core.saved destination
  | .cursor => reference.core.cursor
  | .address => reference.address
  | .value => reference.value

structure Rep (dataWidth : Nat) (native : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth) : Prop where
  memory : StoreRep (layout dataWidth budget) native.machine.core.memory reference.core.store
  fields : ∀ destination,native.extra destination=data (layout dataWidth budget) (field reference destination)

def Cache (dataWidth : Nat) (state : State dataWidth) : Prop :=
  state.machine.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth) ∧
  state.machine.mask=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth-1) ∧
  WordHashCommonROMDirectoryIndex.Loaded dataWidth state.machine.core.memory ∧
  WordHashCommonROMInstall.ImageLoaded dataWidth budget state.machine.core.memory 0 WordHashCommonROMInstall.nativeCode

theorem callback_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (WordHashCommonBackendMachine.execute (.callback entry) state).1
      {reference with core:={reference.core with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.core.store).1}} ∧
    Cache dataWidth (WordHashCommonBackendMachine.execute (.callback entry) state).1 ∧
    (WordHashCommonBackendMachine.execute (.callback entry) state).2≤WordHashCommonROMNativeCall.allowance := by
  obtain ⟨logical,hr,store⟩:=h.memory
  have hc:=WordHashCommonROMNativeCall.invoke_correct_cost dataWidth entry state.machine logical hr cache.1 cache.2.1 cache.2.2.1 cache.2.2.2
  have hs:=WordHashCommonROMNativeCall.invoke_reference dataWidth entry state.machine logical hr cache.1 cache.2.1 cache.2.2.1 cache.2.2.2
  have same : (WordHashCompiledBody.run (WordHashCommonSource.compile dataWidth (WordHashCommonFamily.source entry)) logical.core).store=
      (WordHashCommonSource.reference (WordHashCommonFamily.source entry) reference.core.store).1 := by
    have hp:=WordHashCommonFrontends.project_rep hc.1
    rw [store] at hs
    exact hp.symm.trans hs
  refine ⟨⟨⟨_,hc.1,same⟩,h.fields⟩,?_,?_⟩
  · refine ⟨hc.2.1.trans cache.1,hc.2.2.1.trans cache.2.1,?_,?_⟩
    · exact WordHashCommonROMNativeCall.invoke_directory dataWidth entry state.machine logical hr cache.1 cache.2.1 cache.2.2.1 cache.2.2.2
    · exact WordHashCommonROMNativeCall.invoke_ROM dataWidth entry state.machine logical hr cache.1 cache.2.1 cache.2.2.1 cache.2.2.2
  · exact WordHashCommonROMNativeCall.uniform_cost dataWidth entry state.machine logical hr cache.1 cache.2.1 cache.2.2.1 cache.2.2.2

end DynamicLexBFS.WordHashCommonBackendRepresentation
