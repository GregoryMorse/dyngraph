module
public import WordHashScalarRun

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarMean
open WordHashScalarRun WordHashLookupPacket WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

theorem weighted_scale (weight cost : σ → Nat) (seeds : List σ) (factor : Nat) :
    weighted weight (fun seed => factor*cost seed) seeds=factor*weighted weight cost seeds := by
  induction seeds with
  | nil => simp only [weighted,Nat.mul_zero]
  | cons seed rest ih =>
    simp only [weighted]
    rw [Nat.mul_left_comm (weight seed) factor,ih,Nat.mul_add]

theorem mean (width : Nat) (hash : σ → Nat → Nat) (records : List Entry) (query : Word width) (buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hash query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed =>
      lookupCharge width (prepare width (WordHashLookupArrayFast.create width (bucket (hash seed) records query.val))) query)
      seeds≤1924*mass weight seeds := by
  let visits := fun seed => examined (bucket (hash seed) records query.val) query.val
  have h := weighted_mono weight
    (fun seed => lookupCharge width (prepare width (WordHashLookupArrayFast.create width (bucket (hash seed) records query.val))) query)
    (fun seed => 148*(5*visits seed+3)) seeds (by
      intro seed _
      have hlen : (bucket (hash seed) records query.val).length≤records.length := List.length_filter_le _ _
      exact lookup_charge_bound width _ query hw (fun pair hp => hv pair (List.mem_filter.mp hp).1) (by omega))
  rw [weighted_scale,weighted_add,weighted_scale,weighted_constant] at h
  have he := WordHashBucketMean.bucket_visits_mean hash records query.val buckets weight seeds hn hb hl hu
  change weighted weight visits seeds≤2*mass weight seeds at he
  omega

theorem packed_words (width : Nat) (records : List Entry) :
    (prepare width (WordHashLookupArrayFast.create width records)).data.size=4*records.length := by
  simp only [prepare,WordHashPackedArray.size,WordHashLookupArrayFast.size]

end DynamicLexBFS.WordHashScalarMean
