module
public import WordHashLinkedBuild

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLinkedTable
open WordHashBucketLookup WordHashLinkedLookup WeightedPrimitiveCost
variable {σ : Type}

structure State where
  count : Nat
  heads : Nat → Nat
  heaps : Nat → Heap

def create (hash : Nat → Nat) (records : List Entry) : State :=
  ⟨records.length,
   fun index => (WordHashLinkedBuild.build (records.filter fun pair => decide (hash pair.1=index)) 1).1,
   fun index => (WordHashLinkedBuild.build (records.filter fun pair => decide (hash pair.1=index)) 1).2⟩

def exec (hash : Nat → Nat) (state : State) (query : Nat) : Option Nat :=
  WordHashLinkedLookup.exec (state.count+1) (state.heaps (hash query)) (state.heads (hash query)) query

def trace (hash : Nat → Nat) (state : State) (query : Nat) : List WordHashLinkedLookup.Observation :=
  WordHashLinkedLookup.trace (state.count+1) (state.heaps (hash query)) (state.heads (hash query)) query

theorem queried_chain (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    Chain ((create hash records).heaps (hash query)) ((create hash records).heads (hash query)) (bucket hash records query) :=
  WordHashLinkedBuild.chain (bucket hash records query) 1 (by decide)

theorem queried_fuel (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    (bucket hash records query).length≤(create hash records).count+1 := by
  have h : (bucket hash records query).length≤records.length := List.length_filter_le _ _
  change (bucket hash records query).length≤records.length+1
  omega

theorem result (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    exec hash (create hash records) query=lookup records query :=
  WordHashLinkedLookup.bucket_result _ _ records hash query _
    (queried_chain hash records query) (queried_fuel hash records query)

theorem representation_independent (first second : Nat → Nat) (records : List Entry) (query : Nat) :
    exec first (create first records) query=exec second (create second records) query := by
  rw [result,result]

theorem length_bound (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    (trace hash (create hash records) query).length≤12*examined (bucket hash records query) query+8 :=
  WordHashLinkedLookup.length_bound _ _ _ query _
    (queried_chain hash records query) (queried_fuel hash records query)

theorem mean (hash : σ → Nat → Nat) (records : List Entry) (query buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (WordHashBucketMean.collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => (trace (hash seed) (create (hash seed) records) query).length) seeds≤32*mass weight seeds :=
  WordHashLinkedLookup.mean hash
    (fun seed => (create (hash seed) records).heaps (hash seed query))
    (fun seed => (create (hash seed) records).heads (hash seed query))
    (fun seed => (create (hash seed) records).count+1) records query buckets weight seeds
    (fun seed _ => queried_chain (hash seed) records query)
    (fun seed _ => queried_fuel (hash seed) records query) hn hb hl hu

end DynamicLexBFS.WordHashLinkedTable
