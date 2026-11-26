module
public import WordHashBucketMean

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLinkedLookup
open WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

structure Node where
  key : Nat
  value : Nat
  next : Nat

abbrev Heap := Nat → Option Node

inductive Chain (heap : Heap) : Nat → List Entry → Prop where
  | nil : Chain heap 0 []
  | cons (address : Nat) (node : Node) (rest : List Entry)
      (positive : address≠0) (stored : heap address=some node)
      (tail : Chain heap node.next rest) : Chain heap address ((node.key,node.value)::rest)

def exec : Nat → Heap → Nat → Nat → Option Nat
  | 0,_,_,_ => none
  | fuel+1,heap,address,query =>
      if address=0 then none else
        match heap address with
        | none => none
        | some node => if node.key=query then some node.value else exec fuel heap node.next query

inductive Observation where
  | fuelRead (value : Nat)
  | branch (flag : Bool)
  | zero (address : Nat) (result : Bool)
  | pointerRead (address : Nat)
  | pointerTag (present : Bool)
  | keyRead (key : Nat)
  | equal (key query : Nat) (result : Bool)
  | valueRead (value : Nat)
  | nextRead (address : Nat)
  | predecessor (value : Nat)
  | resultTag (present : Bool)
  | resultValue (value : Nat)

def trace : Nat → Heap → Nat → Nat → List Observation
  | 0,_,_,_ => [.fuelRead 0,.branch false,.resultTag false]
  | fuel+1,heap,address,query =>
      [.fuelRead (fuel+1),.branch true,.zero address (decide (address=0)),.branch (decide (address=0))]++
        if address=0 then [.resultTag false] else
          let found := heap address
          [.pointerRead address,.pointerTag found.isSome]++
            match found with
            | none => [.resultTag false]
            | some node =>
              [.keyRead node.key,.equal node.key query (decide (node.key=query)),.branch (decide (node.key=query))]++
                if node.key=query then [.valueRead node.value,.resultTag true,.resultValue node.value]
                else [.nextRead node.next,.predecessor (fuel+1)]++trace fuel heap node.next query

theorem result (heap : Heap) (address : Nat) (records : List Entry) (query fuel : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel) :
    exec fuel heap address query=lookup records query := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons address node rest hn hs ht ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hr : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      simp only [exec,hn,ite_false,hs,lookup]
      split
      · rfl
      · exact ih fuel hr

theorem length_bound (heap : Heap) (address : Nat) (records : List Entry) (query fuel : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel) :
    (trace fuel heap address query).length≤12*examined records query+8 := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> simp only [trace,examined,ite_true,List.length_append,List.length_cons,List.length_nil] <;> omega
  | cons address node rest hn hs ht ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hr : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      have h := ih fuel hr
      by_cases he : node.key=query <;>
        simp only [trace,examined,hn,hs,he,ite_true,ite_false,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem bucket_result (heap : Heap) (address : Nat) (records : List Entry)
    (hash : Nat → Nat) (query fuel : Nat)
    (hc : Chain heap address (bucket hash records query)) (hf : (bucket hash records query).length≤fuel) :
    exec fuel heap address query=lookup records query :=
  (result heap address _ query fuel hc hf).trans (lookup_bucket hash records query)

theorem mean (hash : σ → Nat → Nat) (heaps : σ → Heap) (heads : σ → Nat) (fuel : σ → Nat)
    (records : List Entry) (query buckets : Nat) (weight : σ → Nat) (seeds : List σ)
    (hc : ∀ seed ∈ seeds,Chain (heaps seed) (heads seed) (bucket (hash seed) records query))
    (hf : ∀ seed ∈ seeds,(bucket (hash seed) records query).length≤fuel seed)
    (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (WordHashBucketMean.collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => (trace (fuel seed) (heaps seed) (heads seed) query).length) seeds≤32*mass weight seeds := by
  have hv := weighted_mono weight
    (fun seed => (trace (fuel seed) (heaps seed) (heads seed) query).length)
    (fun seed => 12*examined (bucket (hash seed) records query) query+8) seeds
    (fun seed hs => length_bound (heaps seed) (heads seed) _ query (fuel seed) (hc seed hs) (hf seed hs))
  have hm : weighted weight (fun seed => 12*examined (bucket (hash seed) records query) query+8) seeds=
      12*weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds+8*mass weight seeds := by
    clear hu hv hc hf
    induction seeds with
    | nil => rfl
    | cons seed rest ih =>
      simp only [weighted,mass]
      rw [Nat.mul_add (weight seed),Nat.mul_left_comm (weight seed) 12,ih]
      omega
  rw [hm] at hv
  have h := WordHashBucketMean.bucket_visits_mean hash records query buckets weight seeds hn hb hl hu
  have hs := Nat.mul_le_mul_left 12 h
  omega

end DynamicLexBFS.WordHashLinkedLookup
