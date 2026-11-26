module
public import WordHashValueStore

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashValueChains
open WordHashLookupPacket
open WordHashReservedTable (table)

theorem chain (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (key value query : Word width) (previous : Nat)
    (hw : 18<2^width) (hl : records.length≤capacity) (hp : 4*capacity<2^width)
    (hc : 5*(records.length+1)+1<2^width) (hn : (WordHashArrayKeys.keys records).Nodup)
    (ha : WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) key.val=some previous) :
    let changed := WordHashValueStore.overwrite (table width capacity buckets hash records) hash key value
    WordHashLinkedLookup.Chain
      (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width changed.data))
      (WordHashGlobalLookup.head changed hash query).val
      ((WordHashGlobalBuild.bucket hash records.reverse (hash query)).map
        (WordHashChainValue.replace key.val value.val)) := by
  let source := WordHashReservedTable.source width capacity buckets hash records
  have hm := WordHashReservedTable.source_model width capacity buckets hash records hl (by omega)
  have hk := WordHashArrayKeys.source_model width capacity buckets hash records hl hn
  have hsizes := WordHashReservedTable.sizes width capacity buckets hash records hl (by omega) hp
  have he := WordHashReservedTable.equivalent width capacity buckets hash records hl hp
  have hwidth : 4*source.data.size<2^width := by rw [hm.data_size];exact hp
  have hcounter : 5*((table width capacity buckets hash records).count.val+1)+1<2^width := by
    rw [hsizes.2.2];exact hc
  have hcapacity : (table width capacity buckets hash records).data.size/4<2^width := by
    rw [hsizes.2.1,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have hactual := (WordHashReservedLookup.result width capacity buckets hash records key hw hl hp hc hn).1.trans ha
  obtain ⟨record,hr,hkey,_⟩ := WordHashHitCursor.stored_hit width buckets
    (table width capacity buckets hash records) hash key previous hw hcounter hcapacity hactual
  rw [he] at hactual hr
  have image := WordHashValueStore.image width buckets source hash key value previous record (by omega) hwidth hactual hr
  dsimp only at image
  obtain ⟨hi,hslot,hout⟩ := image
  let index := (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width source) hash key).cursor.val-1
  change index<source.data.size at hi
  change (source.data[index]?).getD none=some record at hslot
  have htarget : WordHashSharedHeap.heap source.data (index+1)=some (WordHashSharedHeap.node record) := by
    have hz : index+1≠0 := by omega
    simp only [WordHashSharedHeap.heap,hz,ite_false,Nat.add_sub_cancel,hslot,Option.map_some]
  have hu : WordHashChainValue.Unique (WordHashSharedHeap.heap source.data) := by
    intro first second left right hleft hright heq
    exact WordHashArrayKeys.heap_unique width source _ hk first second left right hleft hright heq
  have hchain := WordHashChainValue.chain (WordHashSharedHeap.heap source.data) (index+1)
    (WordHashSharedHeap.node record) value.val hu htarget
    (WordHashGlobalBuild.head source (hash query)).val
    (WordHashGlobalBuild.bucket hash records.reverse (hash query)) (hm.chains (hash query))
  have hv : (WordHashSharedHeap.node record).key=key.val := congrArg Fin.val hkey
  rw [hv,←WordHashValueStore.heap_change width source.data index record value hi] at hchain
  let data := source.data.setIfInBounds index (some {record with value:=value})
  have hf : 4*data.size<2^width := by
    simpa only [data,Array.size_setIfInBounds] using hwidth
  dsimp only
  rw [he,hout]
  change WordHashLinkedLookup.Chain
    (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width (WordHashPackedArray.pack width data)))
    (WordHashGlobalBuild.head source (hash query)).val
    ((WordHashGlobalBuild.bucket hash records.reverse (hash query)).map (WordHashChainValue.replace key.val value.val))
  exact WordHashLookupArray.chain_transport width _ _ _ _
    (WordHashSharedHeap.heap_fits width data) (WordHashGlobalBuild.head source (hash query)).isLt
    (fun address hab => WordHashSharedHeap.packed_view width data address hab (by omega) hf) hchain

end DynamicLexBFS.WordHashValueChains
