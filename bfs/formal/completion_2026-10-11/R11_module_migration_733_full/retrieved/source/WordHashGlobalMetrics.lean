module
public import WordHashGlobalLookup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashGlobalMetrics
open WordHashLookupPacket WordHashScalarLanguage WordHashGlobalLookup WordHashGlobalTable
open WeightedPrimitiveCost
variable {σ : Type}

def iterations {width : Nat} : Nat → Input width → Packet width → Nat
  | 0,_,_ => 0
  | budget+1,input,packet => if pc packet.pc.val=.done then 0 else
      1+iterations budget input (WordHashFixedScalarStep.exec input WordHashScalarStep.code packet)

def lookupIterations {width buckets : Nat} (stored : Table width) (hash : Word width → Fin buckets)
    (query : Word width) : Nat :=
  iterations (budget stored).val (input stored) (initialState stored hash query)

theorem iteration_states (width steps : Nat) (environment : Input width) (packet : Packet width)
    (hw : 18<2^width) :
    iterations steps environment packet+1=(WordHashScalarRun.states steps environment packet).length := by
  induction steps generalizing packet with
  | zero => rfl
  | succ steps ih =>
    simp only [iterations,WordHashScalarRun.states]
    split
    · rfl
    · rw [WordHashFixedScalarStep.fixed_equivalent width environment packet hw,
        WordHashScalarArrayStep.fixed_equivalent width environment packet hw]
      have h := ih (WordHashScalarLanguage.exec environment WordHashScalarStep.code packet)
      simp only [List.length_cons]
      omega

theorem length_bound (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 18<2^width) (hc : 5*(records.length+1)+1<2^width) :
    lookupIterations (table width buckets hash records) hash query+1≤
      5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records.reverse (hash query)) query.val+3 := by
  have hh := header width buckets hash records (by omega)
  dsimp only [lookupIterations]
  rw [iteration_states width _ _ _ hw,WordHashScalarRun.states_refinement width _ _ _ (by omega) hh,
    budget_value width buckets hash records hc]
  have hf : (WordHashGlobalBuild.bucket hash records.reverse (hash query)).length≤
      (fuel (table width buckets hash records)).val := by
    have hb := WordHashGlobalBuild.bucket_length width buckets hash records.reverse (hash query)
    rw [fuel_value width buckets hash records (by omega)]
    simp only [List.length_reverse] at hb
    omega
  exact WordHashLookupPacketExec.length_bound width _ _ _ query _ (by omega)
    (chain width buckets hash records query (by omega) hc) hf

theorem mean (width buckets : Nat) (hash : σ → Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 18<2^width) (hc : 5*(records.length+1)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup)
    (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ WordHashLogicalRecords.logical records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision
        (fun seed => WordHashLogicalRecords.hashView (hash seed)) query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => lookupIterations (table width buckets (hash seed) records) (hash seed) query+1)
      seeds≤13*mass weight seeds := by
  let logical := WordHashLogicalRecords.logical records
  let hashes := fun seed => WordHashLogicalRecords.hashView (hash seed)
  have hr : (logical.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    exact hn.perm (List.reverse_perm _).symm
  have hs : logical.reverse.length≤buckets := by
    simpa only [List.length_reverse,logical,WordHashLogicalRecords.logical,List.length_map] using hl
  have hu' : ∀ pair ∈ logical.reverse,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hashes query.val pair.1) seeds≤mass weight seeds := by
    intro pair hp he
    exact hu pair (List.mem_reverse.mp hp) he
  have he := WordHashBucketMean.bucket_visits_mean hashes logical.reverse query.val buckets weight seeds hr hb hs hu'
  have hm := weighted_mono weight
    (fun seed => lookupIterations (table width buckets (hash seed) records) (hash seed) query+1)
    (fun seed => 5*WordHashBucketLookup.examined (WordHashBucketLookup.bucket (hashes seed) logical.reverse query.val) query.val+3)
    seeds (by
      intro seed _
      have h := length_bound width buckets (hash seed) records query hw hc
      rw [WordHashLogicalRecords.bucket_query,WordHashLogicalRecords.logical_reverse] at h
      exact h)
  rw [weighted_add,weighted_add,WordHashScalarMean.weighted_scale,weighted_constant,weighted_constant] at hm
  rw [weighted_add,weighted_constant]
  omega

theorem payload_size (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hc : records.length+1<2^width) :
    (table width buckets hash records).heads.size+(table width buckets hash records).data.size+1=
      buckets+4*records.length+1 := by
  have hs := sizes width buckets hash records hc
  rw [hs.1,hs.2.1]

end DynamicLexBFS.WordHashGlobalMetrics
