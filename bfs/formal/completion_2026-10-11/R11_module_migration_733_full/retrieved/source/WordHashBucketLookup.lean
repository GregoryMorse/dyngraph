module
public import Std

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBucketLookup

abbrev Entry := Nat × Nat

def lookup : List Entry → Nat → Option Nat
  | [],_ => none
  | (key,value)::rest,query => if key=query then some value else lookup rest query

def examined : List Entry → Nat → Nat
  | [],_ => 0
  | (key,_)::rest,query => if key=query then 1 else 1+examined rest query

def bucket (hash : Nat → Nat) (records : List Entry) (query : Nat) : List Entry :=
  records.filter fun pair => decide (hash pair.1=hash query)

def own (query : Nat) : List Entry → Nat
  | [] => 0
  | pair::rest => (if pair.1=query then 1 else 0)+own query rest

def collisions (hash : Nat → Nat) (query : Nat) : List Entry → Nat
  | [] => 0
  | pair::rest => (if pair.1≠query ∧ hash pair.1=hash query then 1 else 0)+collisions hash query rest

theorem lookup_bucket (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    lookup (bucket hash records query) query=lookup records query := by
  induction records with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    dsimp only [bucket] at ih
    by_cases he : key=query
    · subst key
      simp only [bucket,List.filter_cons,decide_true,ite_true,lookup]
    · by_cases hh : hash key=hash query <;> simp [bucket,lookup,he,hh,ih]

theorem examined_bound (records : List Entry) (query : Nat) : examined records query≤records.length := by
  induction records with
  | nil => exact Nat.le_refl 0
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    simp only [examined,List.length_cons]
    split <;> omega

theorem own_zero (records : List Entry) (query : Nat) (hn : query∉records.map Prod.fst) : own query records=0 := by
  induction records with
  | nil => rfl
  | cons pair rest ih =>
    have he : pair.1≠query := by intro h;apply hn;rw [←h];exact List.mem_cons_self
    have hr : query∉rest.map Prod.fst := by intro h;exact hn (List.mem_cons_of_mem _ h)
    simp only [own,he,ite_false,Nat.zero_add,ih hr]

theorem own_bound (records : List Entry) (query : Nat) (hn : (records.map Prod.fst).Nodup) : own query records≤1 := by
  induction records with
  | nil => exact Nat.zero_le 1
  | cons pair rest ih =>
    have hparts := List.nodup_cons.mp hn
    by_cases he : pair.1=query
    · have hr : query∉rest.map Prod.fst := by rw [←he];exact hparts.1
      simp [own,he,own_zero rest query hr]
    · simp only [own,he,ite_false,Nat.zero_add]
      exact ih hparts.2

theorem bucket_length (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    (bucket hash records query).length=own query records+collisions hash query records := by
  induction records with
  | nil => rfl
  | cons pair rest ih =>
    dsimp only [bucket] at ih
    by_cases he : pair.1=query
    · simp [bucket,own,collisions,he]
      omega
    · by_cases hh : hash pair.1=hash query <;> simp [bucket,own,collisions,he,hh] <;> omega

theorem examined_collisions (hash : Nat → Nat) (records : List Entry) (query : Nat)
    (hn : (records.map Prod.fst).Nodup) :
    examined (bucket hash records query) query≤1+collisions hash query records := by
  have hb := examined_bound (bucket hash records query) query
  have ho := own_bound records query hn
  rw [bucket_length] at hb
  omega

end DynamicLexBFS.WordHashBucketLookup
