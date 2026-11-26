module
public import WordHashReservedTable

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashReservedLookup
open WordHashLookupPacket WordHashScalarLanguage
open WordHashGlobalTable (Table)
open WordHashReservedTable (table)
open WordHashGlobalLookup (fuel budget initialState head)

def input {width : Nat} (stored : Table width) : Input width :=
  ⟨stored.data,word width (stored.data.size/4)⟩

def lookup {width buckets : Nat} (stored : Table width) (hash : Word width → Fin buckets)
    (query : Word width) : Packet width :=
  WordHashFixedScalarRun.run (budget stored).val (input stored) (initialState stored hash query)

theorem header (width : Nat) (stored : Table width) (hw : stored.data.size/4<2^width) :
    (input stored).count.val=(input stored).data.size/4 := by
  exact word_value width _ hw

theorem packet_equivalent (width buckets : Nat) (stored : Table width)
    (hash : Word width → Fin buckets) (query : Word width) (hw : 18<2^width)
    (hc : stored.data.size/4<2^width) :
    lookup stored hash query=WordHashLookupPacketExec.run (budget stored).val
      (WordHashPackedArray.read width stored.data) (initialState stored hash query) := by
  dsimp only [lookup]
  rw [WordHashFixedScalarRun.equivalent width _ _ _ hw,
    WordHashScalarArrayRun.equivalent width _ _ _ hw,
    WordHashScalarRun.refinement width _ _ _ (by omega) (header width stored hc)]
  rfl

theorem values (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hw : capacity+1<2^width) (hp : 4*capacity<2^width) (hc : 5*(records.length+1)+1<2^width) :
    (fuel (table width capacity buckets hash records)).val=records.length+1 ∧
      (budget (table width capacity buckets hash records)).val=5*(fuel (table width capacity buckets hash records)).val+1 := by
  have hs := WordHashReservedTable.sizes width capacity buckets hash records hl hw hp
  dsimp only [fuel,budget]
  rw [hs.2.2,word_value width _ (by omega : records.length+1<2^width),word_value width _ hc]
  exact ⟨rfl,rfl⟩

theorem result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 18<2^width) (hl : records.length≤capacity)
    (hp : 4*capacity<2^width) (hc : 5*(records.length+1)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup) :
    (decode (lookup (table width capacity buckets hash records) hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val ∧
    (decode (lookup (table width capacity buckets hash records) hash query)).pc=.done := by
  have hs := WordHashReservedTable.sizes width capacity buckets hash records hl (by omega) hp
  have hi : (table width capacity buckets hash records).data.size/4<2^width := by
    rw [hs.2.1,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have hv := values width capacity buckets hash records hl (by omega) hp hc
  rw [packet_equivalent width buckets _ hash query hw hi,hv.2]
  have hr := WordHashLookupPacketExec.result width
    (WordHashPackedArray.read width (table width capacity buckets hash records).data)
    (fuel (table width capacity buckets hash records)) (head (table width capacity buckets hash records) hash query)
    query (by omega)
  have hf : (WordHashGlobalBuild.bucket hash records.reverse (hash query)).length≤
      (fuel (table width capacity buckets hash records)).val := by
    have hb := WordHashGlobalBuild.bucket_length width buckets hash records.reverse (hash query)
    rw [hv.1]
    simp only [List.length_reverse] at hb;omega
  have hm := WordHashLinkedLookup.result _ _ _ query.val _
    (WordHashReservedTable.chain width capacity buckets hash records query hl (by omega) (by omega) hp) hf
  rw [hm,WordHashLogicalRecords.bucket_query,WordHashBucketLookup.lookup_bucket,
    WordHashLogicalRecords.logical_reverse,WordHashLogicalRecords.lookup_reverse _ query.val hn] at hr
  exact hr

theorem fresh_insert_result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (entry : WordHashGlobalBuild.Entry width)
    (query : Word width) (hw : 18<2^width) (hl : records.length<capacity)
    (hp : 4*capacity<2^width) (hc : 5*(records.length+2)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup)
    (ha : entry.1.val∉(WordHashLogicalRecords.logical records).map Prod.fst) :
    let inserted := WordHashFlatBuild.add hash (table width capacity buckets hash records) entry
    (decode (lookup inserted hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (records++[entry])) query.val ∧
    (decode (lookup inserted hash query)).pc=.done := by
  have ht : table width capacity buckets hash (records++[entry])=
      WordHashFlatBuild.add hash (table width capacity buckets hash records) entry := by
    dsimp only [table,WordHashFlatBuild.create]
    rw [WordHashFlatBuild.build_append]
    rfl
  have hm : (WordHashLogicalRecords.logical (records++[entry])).map Prod.fst=
      (WordHashLogicalRecords.logical records).map Prod.fst++[entry.1.val] := by
    simp only [WordHashLogicalRecords.logical,List.map_append,List.map_cons,List.map_nil]
  have hn' : ((WordHashLogicalRecords.logical (records++[entry])).map Prod.fst).Nodup := by
    rw [hm]
    refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
    intro key hk other ho he
    have ho' : other=entry.1.val := List.mem_singleton.mp ho
    rw [ho'] at he
    exact ha (he ▸ hk)
  dsimp only
  rw [←ht]
  exact result width capacity buckets hash (records++[entry]) query hw
    (by simp only [List.length_append,List.length_singleton];omega) hp
    (by simp only [List.length_append,List.length_singleton];omega) hn'

end DynamicLexBFS.WordHashReservedLookup
