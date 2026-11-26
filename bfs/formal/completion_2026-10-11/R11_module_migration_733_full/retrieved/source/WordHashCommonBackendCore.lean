module
public import WordHashCommonBackendFramedCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCore
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)

def CoreRep (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Prop :=
  ∃ address value,Rep dataWidth state ⟨physical,address,value⟩

def Ready (dataWidth : Nat) (state : State dataWidth) : Prop :=
  Cache dataWidth state ∧ ∃ physical,CoreRep dataWidth state physical

theorem full_core (dataWidth : Nat) (state : State dataWidth) (physical : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state physical) : CoreRep dataWidth state physical.core := ⟨physical.address,physical.value,h⟩

theorem ready_of_core (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) : Ready dataWidth state := ⟨cache,physical,h⟩

theorem snapshot_core {dataWidth : Nat} {before after : State dataWidth} (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth before physical) (same : WordHashCommonBackendSnapshot.snapshot after=WordHashCommonBackendSnapshot.snapshot before) :
    CoreRep dataWidth after physical := by
  obtain ⟨address,value,hr⟩:=h
  exact ⟨address,value,WordHashCommonBackendSnapshot.transport_rep hr same⟩

theorem snapshot_ready {dataWidth : Nat} {before after : State dataWidth} (h : Ready dataWidth before)
    (same : WordHashCommonBackendSnapshot.snapshot after=WordHashCommonBackendSnapshot.snapshot before) : Ready dataWidth after := by
  obtain ⟨cache,physical,hr⟩:=h
  exact ⟨WordHashCommonBackendSnapshot.transport_cache cache same,physical,snapshot_core physical hr same⟩

theorem callback_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (.callback entry) state).1
      {physical with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) physical.store).1} ∧
    Cache dataWidth (execute (.callback entry) state).1 ∧
    (execute (.callback entry) state).2≤WordHashCommonROMNativeCall.allowance := by
  obtain ⟨address,value,hr⟩:=h
  have hs:=WordHashCommonBackendRepresentation.callback_refines dataWidth entry state ⟨physical,address,value⟩ hr cache
  exact ⟨⟨address,value,hs.1⟩,hs.2⟩

theorem list_refines (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state).1
      (WordHashPhysicalStack.run base.val code physical) ∧
    Cache dataWidth (execute (WordHashCommonBackendStackLists.compile dataWidth base code supported) state).1 := by
  obtain ⟨address,value,hr⟩:=h
  obtain ⟨nextAddress,nextValue,hrep,hcache⟩:=WordHashCommonBackendStackLists.physical_refines dataWidth base code supported
    state ⟨physical,address,value⟩ hr cache
  exact ⟨⟨nextAddress,nextValue,hrep⟩,hcache⟩

theorem instruction_refines (dataWidth : Nat) (base : Word dataWidth) (code : WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.stackOnly code) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (WordHashCommonBackendStackCode.instruction dataWidth base code supported) state).1
      (WordHashPhysicalStack.execute base.val code physical) ∧
    Cache dataWidth (execute (WordHashCommonBackendStackCode.instruction dataWidth base code supported) state).1 := by
  obtain ⟨address,value,hr⟩:=h
  let before : WordHashStackPrimitive.Machine dataWidth:=⟨physical,address,value⟩
  let after:=WordHashStackPrimitive.run base.val (WordHashStackPrimitive.compile code) before
  have hs:=WordHashCommonBackendStackCode.instruction_refines dataWidth base code supported state before hr cache
  have hc:=WordHashCommonBackendStackLists.step_core dataWidth base code supported before
  refine ⟨⟨after.address,after.value,?_⟩,hs.2⟩
  have hp : Rep dataWidth (execute (WordHashCommonBackendStackCode.instruction dataWidth base code supported) state).1
      ⟨after.core,after.address,after.value⟩ := hs.1
  change after.core=WordHashPhysicalStack.execute base.val code physical at hc
  rw [hc] at hp
  exact hp

def fuel (dataWidth : Nat) (state : State dataWidth) : Nat :=
  (state.machine.core.memory (WordHashCommonLayout.registerAddress (layout dataWidth budget) (.argument .initialized))).val

theorem fuel_matches (dataWidth : Nat) (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) : fuel dataWidth state=(WordHashInteriorLookup.fuel physical.store).val := by
  obtain ⟨address,value,hr⟩:=h
  exact WordHashCommonBackendRepresentation.data_value_eq (layout dataWidth budget) _
    (WordHashInteriorLookup.fuel physical.store)
    (WordHashCommonBackendRepresentation.store_register hr.memory (.argument .initialized))

end DynamicLexBFS.WordHashCommonBackendCore
