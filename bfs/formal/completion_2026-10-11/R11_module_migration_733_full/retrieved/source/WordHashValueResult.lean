module
public import WordHashValueChains

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashValueResult
open WordHashLookupPacket
open WordHashReservedTable (table)

theorem query_result (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (query : Word width) (records : List WordHashBucketLookup.Entry)
    (hw : 18<2^width) (hc : 5*(stored.count.val+1)+1<2^width) (hp : stored.data.size/4<2^width)
    (hchain : WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width stored.data))
      (WordHashGlobalLookup.head stored hash query).val records)
    (hf : records.length≤(WordHashGlobalLookup.fuel stored).val) :
    (decode (WordHashReservedLookup.lookup stored hash query)).answer=WordHashBucketLookup.lookup records query.val ∧
      (decode (WordHashReservedLookup.lookup stored hash query)).pc=.done := by
  have hb : (WordHashGlobalLookup.budget stored).val=5*(WordHashGlobalLookup.fuel stored).val+1 := by
    dsimp only [WordHashGlobalLookup.budget,WordHashGlobalLookup.fuel]
    rw [word_value width _ hc,word_value width _ (by omega : stored.count.val+1<2^width)]
  rw [WordHashReservedLookup.packet_equivalent width buckets stored hash query hw hp,hb]
  have hr := WordHashLookupPacketExec.result width (WordHashPackedArray.read width stored.data)
    (WordHashGlobalLookup.fuel stored) (WordHashGlobalLookup.head stored hash query) query (by omega)
  rw [WordHashLinkedLookup.result _ _ records query.val _ hchain hf] at hr
  exact hr

theorem hit_result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (key value query : Word width) (previous : Nat)
    (hw : 18<2^width) (hl : records.length≤capacity) (hp : 4*capacity<2^width)
    (hc : 5*(records.length+1)+1<2^width) (hn : (WordHashArrayKeys.keys records).Nodup)
    (ha : WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val=some previous) :
    let changed := WordHashValueStore.overwrite (table width capacity buckets hash records) hash key value
    (decode (WordHashReservedLookup.lookup changed hash query)).answer=
      (WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val).map
        (fun old => if query.val=key.val then value.val else old) ∧
    (decode (WordHashReservedLookup.lookup changed hash query)).pc=.done := by
  let changed := WordHashValueStore.overwrite (table width capacity buckets hash records) hash key value
  have hs := WordHashReservedTable.sizes width capacity buckets hash records hl (by omega) hp
  have hm := WordHashValueStore.metadata width buckets (table width capacity buckets hash records) hash key value
  have hcount : changed.count.val=records.length := by rw [hm.2.1,hs.2.2]
  have hsize : changed.data.size=4*capacity := by rw [hm.2.2,hs.2.1]
  have hbudget : 5*(changed.count.val+1)+1<2^width := by rw [hcount];exact hc
  have hcap : changed.data.size/4<2^width := by rw [hsize,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have hfuel : (WordHashGlobalLookup.fuel changed).val=records.length+1 := by
    dsimp only [WordHashGlobalLookup.fuel]
    rw [hcount,word_value width _ (by omega : records.length+1<2^width)]
  have hf : ((WordHashGlobalBuild.bucket hash records.reverse (hash query)).map
      (WordHashChainValue.replace key.val value.val)).length≤(WordHashGlobalLookup.fuel changed).val := by
    have hb := WordHashGlobalBuild.bucket_length width buckets hash records.reverse (hash query)
    rw [List.length_map,hfuel]
    simp only [List.length_reverse] at hb;omega
  have hr := query_result width buckets changed hash query _ hw hbudget hcap
    (WordHashValueChains.chain width capacity buckets hash records key value query previous hw hl hp hc hn ha) hf
  rw [WordHashChainValue.lookup,WordHashLogicalRecords.bucket_query,WordHashBucketLookup.lookup_bucket,
    WordHashLogicalRecords.logical_reverse,WordHashLogicalRecords.lookup_reverse _ query.val hn] at hr
  exact hr

theorem result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (key value query : Word width)
    (hw : 18<2^width) (hl : records.length≤capacity) (hp : 4*capacity<2^width)
    (hc : 5*(records.length+1)+1<2^width) (hn : (WordHashArrayKeys.keys records).Nodup) :
    let changed := WordHashValueStore.overwrite (table width capacity buckets hash records) hash key value
    (decode (WordHashReservedLookup.lookup changed hash query)).answer=
      (WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val).map
        (fun old => if query.val=key.val then value.val else old) ∧
    (decode (WordHashReservedLookup.lookup changed hash query)).pc=.done := by
  cases ha : WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val with
  | none =>
    have hkey := (WordHashReservedLookup.result width capacity buckets hash records key hw hl hp hc hn).1.trans ha
    have hm := WordHashValueStore.miss width buckets (table width capacity buckets hash records) hash key value hkey
    dsimp only
    rw [hm]
    have he : (WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val).map
        (fun old => if query.val=key.val then value.val else old)=
        WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val := by
      by_cases hq : query.val=key.val
      · rw [hq,ha];rfl
      · simp only [hq,ite_false]
        cases WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val <;> rfl
    rw [he]
    exact WordHashReservedLookup.result width capacity buckets hash records query hw hl hp hc hn
  | some previous => exact hit_result width capacity buckets hash records key value query previous hw hl hp hc hn ha

end DynamicLexBFS.WordHashValueResult
