module
public import WordHashBucketLookup
public import WeightedPrimitiveCost

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBucketMean
open WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

def collision (hash : σ → Nat → Nat) (query key : Nat) (seed : σ) : Nat :=
  if hash seed key=hash seed query then 1 else 0

theorem weighted_collisions (hash : σ → Nat → Nat) (records : List Entry) (query buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (collision hash query pair.1) seeds≤mass weight seeds) :
    buckets*weighted weight (fun seed => collisions (hash seed) query records) seeds≤
      records.length*mass weight seeds := by
  induction records with
  | nil => simp only [collisions,weighted_zero,List.length_nil,Nat.mul_zero,Nat.zero_mul];exact Nat.le_refl 0
  | cons pair rest ih =>
    have hr := ih (fun other ho => hu other (List.mem_cons_of_mem pair ho))
    by_cases he : pair.1=query
    · have hf : (fun seed => collisions (hash seed) query (pair::rest))=
          (fun seed => collisions (hash seed) query rest) := by
        funext seed;simp [collisions,he]
      rw [hf]
      exact Nat.le_trans hr (Nat.mul_le_mul_right (mass weight seeds) (by simp))
    · have hf : (fun seed => collisions (hash seed) query (pair::rest))=
          (fun seed => collision hash query pair.1 seed+collisions (hash seed) query rest) := by
        funext seed;simp [collisions,collision,he]
      rw [hf,weighted_add,Nat.mul_add]
      have hp := hu pair (List.mem_cons_self) he
      have h := Nat.add_le_add hp hr
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using h

theorem bucket_visits_mean (hash : σ → Nat → Nat) (records : List Entry) (query buckets : Nat)
    (weight : σ → Nat) (seeds : List σ) (hn : (records.map Prod.fst).Nodup)
    (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds≤
      2*mass weight seeds := by
  have hv := weighted_mono weight
    (fun seed => examined (bucket (hash seed) records query) query)
    (fun seed => 1+collisions (hash seed) query records) seeds
    (fun seed _ => examined_collisions (hash seed) records query hn)
  rw [weighted_add,weighted_constant] at hv
  have hc := weighted_collisions hash records query buckets weight seeds hu
  have hx := Nat.mul_le_mul_left buckets hv
  rw [Nat.mul_add] at hx
  have hsize := Nat.mul_le_mul_right (mass weight seeds) hl
  have hs : buckets*weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds≤
      buckets*(2*mass weight seeds) := by
    simp only [Nat.one_mul] at hx
    calc
      buckets*weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds
          ≤ buckets*mass weight seeds+records.length*mass weight seeds :=
        Nat.le_trans hx (Nat.add_le_add_left hc _)
      _ ≤ buckets*mass weight seeds+buckets*mass weight seeds := Nat.add_le_add_left hsize _
      _ = buckets*(2*mass weight seeds) := by
        rw [←Nat.mul_assoc buckets 2 (mass weight seeds),Nat.mul_comm buckets 2,
          Nat.mul_assoc 2 buckets (mass weight seeds)]
        omega
  exact Nat.le_of_mul_le_mul_left hs hb

def LookupCost (hash : σ → Nat → Nat) (records : List Entry) (query : Nat) (seed : σ) : Nat :=
  7*examined (bucket (hash seed) records query) query+4

theorem lookup_mean (hash : σ → Nat → Nat) (records : List Entry) (query buckets : Nat)
    (weight : σ → Nat) (seeds : List σ) (hn : (records.map Prod.fst).Nodup)
    (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (LookupCost hash records query) seeds≤18*mass weight seeds := by
  have h := bucket_visits_mean hash records query buckets weight seeds hn hb hl hu
  have hm : weighted weight (LookupCost hash records query) seeds=
      7*weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds+4*mass weight seeds := by
    clear hu h
    induction seeds with
    | nil => rfl
    | cons seed rest ih =>
      simp only [LookupCost,weighted,mass] at ih ⊢
      rw [Nat.mul_add (weight seed),Nat.mul_left_comm (weight seed) 7]
      omega
  rw [hm]
  have hs := Nat.mul_le_mul_left 7 h
  omega

end DynamicLexBFS.WordHashBucketMean
