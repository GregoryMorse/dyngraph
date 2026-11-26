module
public import WordHashModelQuery

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashDenseBank
open WordHashLookupPacket

def Rep {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width) : Prop :=
  18<2^width ∧ 5*(capacity+1)+1<2^width ∧ (WordHashArrayKeys.keys records).Nodup ∧
    ∃ state,stored=WordHashGlobalTable.finish width state ∧
      WordHashGlobalBuild.Model hash capacity records state ∧
      WordHashArrayKeys.Model state (WordHashArrayKeys.keys records)

theorem initial (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hw : 18<2^width)
    (hp : 5*(capacity+1)+1<2^width) (hl : records.length≤capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    Rep hash capacity records.reverse (WordHashReservedTable.table width capacity buckets hash records) := by
  have he : WordHashArrayKeys.keys records.reverse=(WordHashArrayKeys.keys records).reverse := by
    simp only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical_reverse,List.map_reverse]
  have hr : (WordHashArrayKeys.keys records.reverse).Nodup := by
    rw [he]
    exact hn.perm (List.reverse_perm _).symm
  refine ⟨hw,hp,hr,WordHashReservedTable.source width capacity buckets hash records,
    WordHashReservedTable.equivalent width capacity buckets hash records hl (by omega),
    WordHashReservedTable.source_model width capacity buckets hash records hl (by omega),?_⟩
  rw [he]
  exact WordHashArrayKeys.source_model width capacity buckets hash records hl hn

theorem query (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key : Word width) :
    (decode (WordHashReservedLookup.lookup stored hash key)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val ∧
    (decode (WordHashReservedLookup.lookup stored hash key)).pc=.done := by
  rcases hr with ⟨hw,hp,_,state,he,hm,_⟩
  rw [he]
  exact WordHashModelQuery.result width capacity buckets hash records state hm key hw hp

theorem overwrite (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value : Word width) :
    Rep hash capacity (records.map (WordHashTypedValue.replace key value))
      (WordHashValueStore.overwrite stored hash key value) := by
  rcases hr with ⟨hw,hp,hn,state,he,hm,hk⟩
  rw [he]
  refine ⟨hw,hp,by rw [WordHashTypedValue.keys];exact hn,?_⟩
  cases ha : WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val with
  | none =>
    have hactual := (WordHashModelQuery.result width capacity buckets hash records state hm key hw hp).1.trans ha
    have hmissing := WordHashTypedValue.lookup_none (WordHashLogicalRecords.logical records) key.val ha
    rw [WordHashValueStore.miss width buckets _ hash key value hactual,
      WordHashTypedValue.miss width key value records hmissing]
    exact ⟨state,rfl,hm,hk⟩
  | some previous =>
    have hncount := hm.count_le
    have hcount : (WordHashGlobalTable.finish width state).count.val=state.count :=
      word_value width _ (by omega)
    have hcounter : 5*((WordHashGlobalTable.finish width state).count.val+1)+1<2^width := by
      rw [hcount];omega
    have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
    have hcapacity : (WordHashGlobalTable.finish width state).data.size/4<2^width := by
      change (WordHashPackedArray.pack width state.data).size/4<2^width
      rw [WordHashPackedArray.size,hm.data_size,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
    have hactual := (WordHashModelQuery.result width capacity buckets hash records state hm key hw hp).1.trans ha
    obtain ⟨record,hread,hkey,_⟩ := WordHashHitCursor.stored_hit width buckets
      (WordHashGlobalTable.finish width state) hash key previous hw hcounter hcapacity hactual
    have image := WordHashValueStore.image width buckets state hash key value previous record (by omega) hdata hactual hread
    dsimp only at image
    obtain ⟨_,hslot,hout⟩ := image
    have preserved := WordHashValueInvariant.model width capacity buckets hash records state _ record key value hm hk hslot hkey
    exact ⟨_,hout,preserved.1,preserved.2⟩

theorem fresh (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (entry : WordHashGlobalBuild.Entry width)
    (hf : entry.1.val∉WordHashArrayKeys.keys records) (hl : records.length<capacity) :
    Rep hash capacity (entry::records) (WordHashFlatBuild.add hash stored entry) := by
  rcases hr with ⟨hw,hp,hn,state,he,hm,hk⟩
  have hc : state.count<capacity := by rw [hm.count_eq];exact hl
  have hi : state.count<state.data.size := by rw [hm.data_size];exact hc
  have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
  rw [he]
  refine ⟨hw,hp,List.nodup_cons.mpr ⟨hf,hn⟩,WordHashGlobalBuild.add hash state entry,
    WordHashFlatBuild.add_equivalent width buckets hash state entry hi hdata,
    WordHashGlobalBuild.add_model width buckets hash capacity records state entry hm hc (by omega),?_⟩
  exact WordHashArrayKeys.add_model width buckets hash state entry _ hk hi hf

theorem overwrite_result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Rep hash capacity records stored) (key value queryKey : Word width) :
    let changed := WordHashValueStore.overwrite stored hash key value
    (decode (WordHashReservedLookup.lookup changed hash queryKey)).answer=
      (WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) queryKey.val).map
        (fun old => if queryKey.val=key.val then value.val else old) ∧
    (decode (WordHashReservedLookup.lookup changed hash queryKey)).pc=.done := by
  have hnew := overwrite width capacity buckets hash records stored hr key value
  have hq := query width capacity buckets hash _ _ hnew queryKey
  rw [WordHashTypedValue.logical,WordHashChainValue.lookup] at hq
  exact hq

end DynamicLexBFS.WordHashDenseBank
