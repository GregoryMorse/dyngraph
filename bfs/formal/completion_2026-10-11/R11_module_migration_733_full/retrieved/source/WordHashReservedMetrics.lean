module
public import WordHashReservedLookup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashReservedMetrics
open WordHashLookupPacket WeightedPrimitiveCost
open WordHashReservedTable (table)
open WordHashGlobalLookup (fuel budget initialState)
variable {σ : Type}

def lookupIterations {width buckets : Nat} (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (query : Word width) : Nat :=
  WordHashGlobalMetrics.iterations (budget stored).val (WordHashReservedLookup.input stored)
    (initialState stored hash query)

theorem length_bound (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 18<2^width) (hl : records.length≤capacity)
    (hp : 4*capacity<2^width) (hc : 5*(records.length+1)+1<2^width) :
    lookupIterations (table width capacity buckets hash records) hash query+1≤
      5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records.reverse (hash query)) query.val+3 := by
  have hs := WordHashReservedTable.sizes width capacity buckets hash records hl (by omega) hp
  have hi : (table width capacity buckets hash records).data.size/4<2^width := by
    rw [hs.2.1,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have hh := WordHashReservedLookup.header width (table width capacity buckets hash records) hi
  have hv := WordHashReservedLookup.values width capacity buckets hash records hl (by omega) hp hc
  dsimp only [lookupIterations]
  rw [WordHashGlobalMetrics.iteration_states width _ _ _ hw,
    WordHashScalarRun.states_refinement width _ _ _ (by omega) hh,hv.2]
  have hf : (WordHashGlobalBuild.bucket hash records.reverse (hash query)).length≤
      (fuel (table width capacity buckets hash records)).val := by
    have hb := WordHashGlobalBuild.bucket_length width buckets hash records.reverse (hash query)
    rw [hv.1]
    simp only [List.length_reverse] at hb;omega
  exact WordHashLookupPacketExec.length_bound width _ _ _ query _ (by omega)
    (WordHashReservedTable.chain width capacity buckets hash records query hl (by omega) (by omega) hp) hf

theorem mean (width capacity buckets : Nat) (hash : σ → Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 18<2^width) (hs : records.length≤capacity)
    (hp : 4*capacity<2^width) (hc : 5*(records.length+1)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup)
    (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ WordHashLogicalRecords.logical records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision
        (fun seed => WordHashLogicalRecords.hashView (hash seed)) query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => lookupIterations (table width capacity buckets (hash seed) records) (hash seed) query+1)
      seeds≤13*mass weight seeds := by
  let logical := WordHashLogicalRecords.logical records
  let hashes := fun seed => WordHashLogicalRecords.hashView (hash seed)
  have hr : (logical.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact hn.perm (List.reverse_perm _).symm
  have hsize : logical.reverse.length≤buckets := by
    simpa only [List.length_reverse,logical,WordHashLogicalRecords.logical,List.length_map] using hl
  have hu' : ∀ pair ∈ logical.reverse,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hashes query.val pair.1) seeds≤mass weight seeds := by
    intro pair hpair he
    exact hu pair (List.mem_reverse.mp hpair) he
  have he := WordHashBucketMean.bucket_visits_mean hashes logical.reverse query.val buckets weight seeds hr hb hsize hu'
  have hm := weighted_mono weight
    (fun seed => lookupIterations (table width capacity buckets (hash seed) records) (hash seed) query+1)
    (fun seed => 5*WordHashBucketLookup.examined (WordHashBucketLookup.bucket (hashes seed) logical.reverse query.val) query.val+3)
    seeds (by
      intro seed _
      have h := length_bound width capacity buckets (hash seed) records query hw hs hp hc
      rw [WordHashLogicalRecords.bucket_query,WordHashLogicalRecords.logical_reverse] at h
      exact h)
  rw [weighted_add,weighted_add,WordHashScalarMean.weighted_scale,weighted_constant,weighted_constant] at hm
  rw [weighted_add,weighted_constant]
  omega

theorem payload_size (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hl : records.length≤capacity)
    (hw : capacity+1<2^width) (hp : 4*capacity<2^width) :
    (table width capacity buckets hash records).heads.size+(table width capacity buckets hash records).data.size+1=
      buckets+4*capacity+1 := by
  have hs := WordHashReservedTable.sizes width capacity buckets hash records hl hw hp
  rw [hs.1,hs.2.1]

end DynamicLexBFS.WordHashReservedMetrics
