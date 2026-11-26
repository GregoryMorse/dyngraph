module
public import WordHashFlatBuild

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashReservedTable
open WordHashLookupPacket WordHashGlobalTable

def source (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) : WordHashGlobalBuild.State width :=
  build hash records (WordHashGlobalBuild.seed width capacity buckets)

def table (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) : Table width :=
  WordHashFlatBuild.create width capacity buckets hash records

theorem source_model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hw : capacity+1<2^width) :
    WordHashGlobalBuild.Model hash capacity records.reverse (source width capacity buckets hash records) := by
  have h := build_model width buckets hash capacity records [] (WordHashGlobalBuild.seed width capacity buckets)
    (WordHashGlobalBuild.seed_model width capacity buckets hash)
    (by change 0+records.length≤capacity;omega) hw
  simpa only [List.append_nil,source] using h

theorem equivalent (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hw : 4*capacity<2^width) :
    table width capacity buckets hash records=finish width (source width capacity buckets hash records) := by
  dsimp only [table,WordHashFlatBuild.create,source]
  rw [WordHashFlatBuild.seed_equivalent]
  exact WordHashFlatBuild.build_equivalent width buckets hash records (WordHashGlobalBuild.seed width capacity buckets)
    (by simp only [WordHashGlobalBuild.seed,Array.size_replicate];omega)
    (by simpa only [WordHashGlobalBuild.seed,Array.size_replicate] using hw)

theorem sizes (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hw : capacity+1<2^width) (hp : 4*capacity<2^width) :
    (table width capacity buckets hash records).heads.size=buckets ∧
    (table width capacity buckets hash records).data.size=4*capacity ∧
    (table width capacity buckets hash records).count.val=records.length := by
  have hm := source_model width capacity buckets hash records hl hw
  rw [equivalent width capacity buckets hash records hl hp]
  dsimp only [finish]
  rw [WordHashPackedArray.size,hm.data_size,word_value width _ (by rw [hm.count_eq,List.length_reverse];omega)]
  exact ⟨hm.heads_size,rfl,by simpa only [List.length_reverse] using hm.count_eq⟩

theorem chain (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hl : records.length≤capacity) (hw : 1<2^width)
    (hc : capacity+1<2^width) (hp : 4*capacity<2^width) :
    WordHashLinkedLookup.Chain
      (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width (table width capacity buckets hash records).data))
      (WordHashGlobalLookup.head (table width capacity buckets hash records) hash query).val
      (WordHashGlobalBuild.bucket hash records.reverse (hash query)) := by
  have hm := source_model width capacity buckets hash records hl hc
  have hf : 4*(source width capacity buckets hash records).data.size<2^width := by rw [hm.data_size];exact hp
  rw [equivalent width capacity buckets hash records hl hp]
  change WordHashLinkedLookup.Chain
    (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width
      (WordHashPackedArray.pack width (source width capacity buckets hash records).data)))
    (WordHashGlobalBuild.head (source width capacity buckets hash records) (hash query)).val
    (WordHashGlobalBuild.bucket hash records.reverse (hash query))
  exact WordHashLookupArray.chain_transport width _ _ _ _
    (WordHashSharedHeap.heap_fits width _)
    (WordHashGlobalBuild.head (source width capacity buckets hash records) (hash query)).isLt
    (fun address ha => WordHashSharedHeap.packed_view width _ address ha hw hf)
    (hm.chains (hash query))

end DynamicLexBFS.WordHashReservedTable
