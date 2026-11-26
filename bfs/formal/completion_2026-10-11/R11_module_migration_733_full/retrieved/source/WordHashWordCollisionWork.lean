module
public import WordHashCollisionCandidates

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCollisionWork
open WordHashLookupPacket WordHashWordFields

def collisions {width buckets : Nat} (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (key : Word width) : Nat :=
  WordHashCollisionCandidates.collisions (WordHashLogicalRecords.hashView hash) key.val (WordHashArrayKeys.keys records)

theorem bucket_bound {width buckets : Nat} (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash key)) key.val≤1+collisions hash records key := by
  rw [WordHashLogicalRecords.bucket_query]
  have h:=WordHashBucketLookup.examined_collisions (WordHashLogicalRecords.hashView hash)
    (WordHashLogicalRecords.logical records) key.val hn
  rw [WordHashCollisionCandidates.records_collisions] at h
  exact h

theorem query_work {width : Nat} (start cap : Nat) (initialized live : Word width) (state : WordHashWordProgram.Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).work≤
      2048*(1+collisions hash records state.packet.value) := by
  have h:=(WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf).2.2.2.2.1
  have hc:=bucket_bound hash records state.packet.value hr.nodup
  omega

theorem put_work {width : Nat} (start cap : Nat) (initialized live replacement : Word width) (state : WordHashWordProgram.Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    (WordHashWordPut.execute (environment width start cap initialized live) replacement state).work≤
      4096*(1+collisions hash records state.packet.value) := by
  have h:=(WordHashWordPut.refinement start cap initialized live replacement state hash records hr hhash hf).2.1
  have hc:=bucket_bound hash records state.packet.value hr.nodup
  omega

theorem unlink_work {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap bank)) (hf : start+7*cap<2^width) :
    (WordHashWordErase.unlink start cap hash bank key).work≤16384*(1+collisions hash records key) := by
  have hm:=WordHashEraseState.initial_shape width cap cap hash records _ hr.model
  have h:=(WordHashWordErase.unlink_shape_work start cap hash bank records key hm hf (by have h:=hr.width_bound;omega)).1
  have hc:=bucket_bound hash records key hr.nodup
  omega

theorem two_unlink_work {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width)) (key tailKey : Word width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap bank)) (hf : start+7*cap<2^width) :
    (WordHashWordErase.unlink start cap hash bank key).work+
      (WordHashWordErase.unlink start cap hash (WordHashWordErase.unlink start cap hash bank key).bank tailKey).work≤
        32768*(1+collisions hash records key+collisions hash records tailKey) := by
  have h:=(WordHashWordErase.two_unlink_work start cap hash bank records key tailKey hr hf).1
  have hc:=bucket_bound hash records key hr.nodup
  have hn:=WordHashDenseCompact.erase_nodup width records key hr.nodup
  have ht:=bucket_bound hash (WordHashEraseState.eraseRecords key records) tailKey hn
  have hm:=WordHashCollisionCandidates.erased_collisions_le (WordHashLogicalRecords.hashView hash) tailKey.val key records
  change collisions hash (WordHashEraseState.eraseRecords key records) tailKey≤collisions hash records tailKey at hm
  omega

theorem plant_work {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (slot key value : Word width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (WordHashWordErase.plant start cap hash bank slot key value).work≤512 := by
  have h:=(WordHashWordErase.plant_refinement start cap hash bank slot key value hf hw).2.1
  omega

end DynamicLexBFS.WordHashWordCollisionWork
