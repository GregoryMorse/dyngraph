module
public import WordHashCommonBackendActions

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendAtomic
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonBackendMachine (State Field Program execute put)
open WordHashCommonBackendRepresentation (Rep Cache field)
open WordHashCommonBackendSnapshot (Snapshot snapshot)
open WordHashCommonBackendWrites (referencePut)
open WordHashCommonRAM (data)

theorem copy_refines (dataWidth : Nat) (source destination : Field) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.copy dataWidth source destination) state).1
      (referencePut reference destination (field reference source)) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.copy dataWidth source destination) state).1 := by
  have hs:=WordHashCommonBackendActions.copy_snapshot dataWidth source destination state
  rw [h.fields source] at hs
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h destination _) hs,
    WordHashCommonBackendSnapshot.private_cache state _ cache _ _ hs⟩

theorem load_refines (dataWidth : Nat) (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.load dataWidth) state).1
      (referencePut reference .value (reference.core.store.heap reference.address)) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.load dataWidth) state).1 := by
  have hs:=WordHashCommonBackendActions.load_snapshot dataWidth state
  rw [h.fields .address] at hs
  change snapshot _=snapshot (put state .value (state.machine.core.memory (data (layout dataWidth budget) reference.address))) at hs
  rw [WordHashCommonBackendRepresentation.store_heap h.memory reference.address] at hs
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) hs,
    WordHashCommonBackendSnapshot.private_cache state _ cache _ _ hs⟩

theorem store_refines (dataWidth : Nat) (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.store dataWidth) state).1 (WordHashStackPrimitive.atom .store reference) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.store dataWidth) state).1 := by
  have hs:=WordHashCommonBackendActions.store_snapshot dataWidth state
  rw [h.fields .address,h.fields .value] at hs
  have hm:=congrArg Snapshot.memory hs
  have he:=congrArg Snapshot.extra hs
  have hb:=congrArg Snapshot.base hs
  have hk:=congrArg Snapshot.mask hs
  refine ⟨WordHashCommonBackendWrites.heap_result state _ reference h reference.address reference.value hm he,?_⟩
  exact WordHashCommonBackendWrites.cache_write state _ cache hb hk
    (data (layout dataWidth budget) reference.address) (data (layout dataWidth budget) reference.value)
    (WordHashCommonROMLayout.old_region_before (layout dataWidth budget) .heap _
      (WordHashCommonRAM.data_within (layout dataWidth budget) reference.address)) hm

theorem write_register_refines (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.writeRegister dataWidth location) state).1
      (WordHashStackPrimitive.atom (.register location) reference) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.writeRegister dataWidth location) state).1 := by
  have hs:=WordHashCommonBackendActions.write_register_snapshot dataWidth location state cache.1 cache.2.1
  rw [h.fields .value] at hs
  have hm:=congrArg Snapshot.memory hs
  have he:=congrArg Snapshot.extra hs
  have hb:=congrArg Snapshot.base hs
  have hk:=congrArg Snapshot.mask hs
  refine ⟨WordHashCommonBackendWrites.register_result state _ reference h location reference.value hm he,?_⟩
  exact WordHashCommonBackendWrites.cache_write state _ cache hb hk
    (WordHashCommonLayout.registerAddress (layout dataWidth budget) location) (data (layout dataWidth budget) reference.value)
    (WordHashCommonROMLayout.old_region_before _ .registers _ (WordHashCommonLayout.register_within _ location)) hm

theorem bump_data (cfg : WordHashCommonLayout.Layout) (up : Bool) (value : Word cfg.dataWidth) :
    WordHashCommonCode.bitAnd
      (WordHashCommonPrimitive.calculate (layout:=cfg) (if up then .add else .subtract)
        (data cfg value) (word (width cfg) 1))
      (word (width cfg) (2^cfg.dataWidth-1))=
      data cfg (word cfg.dataWidth (if up then value.val+1 else value.val-1)) := by
  cases up with
  | true =>
    change WordHashCommonCode.bitAnd (WordHashCommonWord.add (data cfg value)
      (word (width cfg) 1)) (word (width cfg) (2^cfg.dataWidth-1))=data cfg (word cfg.dataWidth (value.val+1))
    rw [WordHashCommonCode.bitAnd_mask cfg]
    change WordHashCommonWord.mask cfg.dataWidth (word (width cfg) (value.val+(word (width cfg) 1).val))=_
    rw [WordHashCommonCode.small_value cfg 1 (by decide)]
    exact WordHashCommonWord.mask_word (WordHashCommonLayout.data_width cfg) _
  | false =>
    change WordHashCommonCode.bitAnd (WordHashCommonWord.subtract (data cfg value)
      (word (width cfg) 1)) (word (width cfg) (2^cfg.dataWidth-1))=data cfg (word cfg.dataWidth (value.val-1))
    rw [WordHashCommonWord.subtract_eq,WordHashCommonCode.bitAnd_mask cfg]
    change WordHashCommonWord.mask cfg.dataWidth (word (width cfg) (value.val-(word (width cfg) 1).val))=_
    rw [WordHashCommonCode.small_value cfg 1 (by decide)]
    exact WordHashCommonWord.mask_word (WordHashCommonLayout.data_width cfg) _

theorem bump_refines (dataWidth : Nat) (up : Bool) (destination : Field) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.bump dataWidth up destination) state).1
      (referencePut reference destination (word dataWidth (if up then (field reference destination).val+1 else (field reference destination).val-1))) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.bump dataWidth up destination) state).1 := by
  have hs:=WordHashCommonBackendActions.bump_snapshot dataWidth up destination state
  rw [cache.2.1,h.fields destination] at hs
  have next:=hs.trans (congrArg (fun value : Word (width (layout dataWidth budget))=>snapshot (put state destination value))
    (bump_data (layout dataWidth budget) up (field reference destination)))
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h destination _) next,
    WordHashCommonBackendSnapshot.private_cache state _ cache _ _ next⟩

theorem source_refines (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (WordHashCommonBackendActions.source dataWidth source) state).1
      (WordHashStackPrimitive.atom (.source source) reference) ∧
    Cache dataWidth (execute (WordHashCommonBackendActions.source dataWidth source) state).1 := by
  cases source with
  | saved field => exact copy_refines dataWidth (.saved field) .value state reference h cache
  | cursor => exact copy_refines dataWidth .cursor .value state reference h cache
  | register location =>
    have hg:=WordHashCommonBackendActions.register_load_facts dataWidth location state.machine cache.1 cache.2.1
    have hs : snapshot (execute (WordHashCommonBackendActions.source dataWidth (.register location)) state).1=
        snapshot (put state .value (data (layout dataWidth budget) (reference.core.store.registers location))) := by
      rw [WordHashCommonBackendActions.source,WordHashCommonBackendSnapshot.core_capture]
      rw [hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,WordHashCommonBackendRepresentation.store_register h.memory location] <;> rfl
    exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) hs,
      WordHashCommonBackendSnapshot.private_cache state _ cache _ _ hs⟩
  | literal value =>
    have hg:=WordHashCommonFieldGenerator.generated (layout dataWidth budget) .y (.data value) state.machine (by decide) cache.1 cache.2.1
    have hs : snapshot (execute (WordHashCommonBackendActions.source dataWidth (.literal value)) state).1=
        snapshot (put state .value (data (layout dataWidth budget) (word dataWidth value))) := by
      rw [WordHashCommonBackendActions.source,WordHashCommonBackendSnapshot.core_capture]
      simp only [WordHashCommonMetadataMachine.execute_erasure,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,WordHashCommonFieldGenerator.meaning] <;> rfl
    exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) hs,
      WordHashCommonBackendSnapshot.private_cache state _ cache _ _ hs⟩

theorem source_count (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source) (state : State dataWidth) :
    (execute (WordHashCommonBackendActions.source dataWidth source) state).2≤5 := by
  cases source with
  | saved field | cursor =>
    simp only [WordHashCommonBackendActions.source,WordHashCommonBackendActions.copy_count];omega
  | register location =>
    have hg:=WordHashCommonBackendActions.register_load_count dataWidth location state.machine
    rw [WordHashCommonBackendActions.source,WordHashCommonBackendMachine.sequence_count]
    change (WordHashCommonMetadataMachine.execute _ state.machine).2.length+1≤5
    omega
  | literal value =>
    have hg:=WordHashCommonFieldGenerator.generation_cost (layout dataWidth budget) .y (.data value) state.machine
    rw [WordHashCommonBackendActions.source,WordHashCommonBackendMachine.sequence_count]
    change (WordHashCommonMetadataMachine.execute _ state.machine).2.length+1≤5
    omega

end DynamicLexBFS.WordHashCommonBackendAtomic
