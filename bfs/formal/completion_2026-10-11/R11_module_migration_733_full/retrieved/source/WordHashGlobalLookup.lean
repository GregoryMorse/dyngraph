module
public import WordHashLogicalRecords
public import WordHashFixedScalarRun

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashGlobalLookup
open WordHashLookupPacket WordHashGlobalTable WordHashScalarLanguage

def head {width buckets : Nat} (table : Table width) (hash : Word width → Fin buckets)
    (query : Word width) : Word width :=
  (table.heads[(hash query).val]?).getD (word width 0)

def input {width : Nat} (table : Table width) : Input width := ⟨table.data,table.count⟩

def fuel {width : Nat} (table : Table width) : Word width := word width (table.count.val+1)

def budget {width : Nat} (table : Table width) : Word width := word width (5*(table.count.val+1)+1)

def initialState {width buckets : Nat} (table : Table width) (hash : Word width → Fin buckets)
    (query : Word width) : Packet width :=
  encode width (WordHashLookupMachine.initial (fuel table).val (head table hash query).val query.val)

def lookup {width buckets : Nat} (table : Table width) (hash : Word width → Fin buckets)
    (query : Word width) : Packet width :=
  WordHashFixedScalarRun.run (budget table).val (input table) (initialState table hash query)

theorem header (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hw : records.length+1<2^width) :
    (input (table width buckets hash records)).count.val=
      (input (table width buckets hash records)).data.size/4 := by
  have hs := sizes width buckets hash records hw
  change (table width buckets hash records).count.val=(table width buckets hash records).data.size/4
  rw [hs.2.1,hs.2.2,Nat.mul_div_cancel_left _ (by decide : 0<4)]

theorem chain (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 1<2^width) (hc : 5*(records.length+1)+1<2^width) :
    WordHashLinkedLookup.Chain
      (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width (table width buckets hash records).data))
      (head (table width buckets hash records) hash query).val
      (WordHashGlobalBuild.bucket hash records.reverse (hash query)) := by
  have hm := create_model width buckets hash records (by omega)
  have hp : 4*(create width buckets hash records).data.size<2^width := by rw [hm.data_size];omega
  change WordHashLinkedLookup.Chain
    (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width
      (WordHashPackedArray.pack width (create width buckets hash records).data)))
    (WordHashGlobalBuild.head (create width buckets hash records) (hash query)).val
    (WordHashGlobalBuild.bucket hash records.reverse (hash query))
  exact WordHashLookupArray.chain_transport width _ _ _ _
    (WordHashSharedHeap.heap_fits width _)
    (WordHashGlobalBuild.head (create width buckets hash records) (hash query)).isLt
    (fun address ha => WordHashSharedHeap.packed_view width _ address ha hw hp)
    (hm.chains (hash query))

theorem packet_equivalent (width buckets : Nat) (stored : Table width)
    (hash : Word width → Fin buckets) (query : Word width) (hw : 18<2^width)
    (hn : stored.count.val=stored.data.size/4) :
    lookup stored hash query=WordHashLookupPacketExec.run (budget stored).val
      (WordHashPackedArray.read width stored.data) (initialState stored hash query) := by
  dsimp only [lookup]
  rw [WordHashFixedScalarRun.equivalent width _ _ _ hw,
    WordHashScalarArrayRun.equivalent width _ _ _ hw,
    WordHashScalarRun.refinement width _ _ _ (by omega) hn]
  rfl

theorem fuel_value (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hc : records.length+1<2^width) :
    (fuel (table width buckets hash records)).val=records.length+1 := by
  have hs := sizes width buckets hash records hc
  dsimp only [fuel]
  rw [hs.2.2,word_value width _ hc]

theorem budget_value (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hc : 5*(records.length+1)+1<2^width) :
    (budget (table width buckets hash records)).val=5*(fuel (table width buckets hash records)).val+1 := by
  have hs := sizes width buckets hash records (by omega)
  rw [fuel_value width buckets hash records (by omega)]
  dsimp only [budget]
  rw [hs.2.2,word_value width _ hc]

theorem result (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 18<2^width) (hc : 5*(records.length+1)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup) :
    (decode (lookup (table width buckets hash records) hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val ∧
    (decode (lookup (table width buckets hash records) hash query)).pc=.done := by
  have hh := header width buckets hash records (by omega)
  rw [packet_equivalent width buckets _ hash query hw hh,budget_value width buckets hash records hc]
  have hp := WordHashLookupPacketExec.result width
    (WordHashPackedArray.read width (table width buckets hash records).data)
    (fuel (table width buckets hash records)) (head (table width buckets hash records) hash query)
    query (by omega)
  change _ ∧ _ at hp
  have hf : (WordHashGlobalBuild.bucket hash records.reverse (hash query)).length≤
      (fuel (table width buckets hash records)).val := by
    have hb := WordHashGlobalBuild.bucket_length width buckets hash records.reverse (hash query)
    rw [fuel_value width buckets hash records (by omega)]
    simp only [List.length_reverse] at hb
    omega
  have hl := WordHashLinkedLookup.result _ _ _ query.val _
    (chain width buckets hash records query (by omega) hc) hf
  rw [hl,WordHashLogicalRecords.bucket_query,WordHashBucketLookup.lookup_bucket,
    WordHashLogicalRecords.logical_reverse,WordHashLogicalRecords.lookup_reverse _ query.val hn] at hp
  exact hp

end DynamicLexBFS.WordHashGlobalLookup
