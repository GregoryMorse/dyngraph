module
public import WordHashArrayKeys

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashChainValue
open WordHashLinkedLookup WordHashBucketLookup

def Unique (heap : Heap) : Prop :=
  ∀ (first second : Nat) (left right : Node),heap first=some left → heap second=some right →
    left.key=right.key → first=second

def replace (key value : Nat) (entry : Entry) : Entry :=
  if entry.1=key then (entry.1,value) else entry

def overwrite (heap : Heap) (address : Nat) (node : Node) (value : Nat) : Heap :=
  WordHashLinkedBuild.write heap address {node with value:=value}

theorem chain (heap : Heap) (target : Nat) (node : Node) (value : Nat)
    (hu : Unique heap) (ht : heap target=some node) (address : Nat) (records : List Entry)
    (hc : Chain heap address records) :
    Chain (overwrite heap target node value) address (records.map (replace node.key value)) := by
  induction hc with
  | nil => exact Chain.nil
  | cons address stored rest hn hs ht' ih =>
    by_cases he : address=target
    · subst address
      have hv := Option.some.inj (hs.symm.trans ht)
      subst stored
      have hr : replace node.key value (node.key,node.value)=(node.key,value) := by simp [replace]
      rw [List.map_cons,hr]
      exact Chain.cons target {node with value:=value} (rest.map (replace node.key value)) hn
        (by simp only [overwrite,WordHashLinkedBuild.write,ite_true]) ih
    · have hk : stored.key≠node.key := by intro hk;exact he (hu address target stored node hs ht hk)
      have hr : replace node.key value (stored.key,stored.value)=(stored.key,stored.value) := by
        simp only [replace,hk,ite_false]
      rw [List.map_cons,hr]
      exact Chain.cons address stored (rest.map (replace node.key value)) hn
        (by rw [overwrite,WordHashLinkedBuild.write,ite_eq_right he];exact hs) ih

theorem lookup (records : List Entry) (query key value : Nat) :
    WordHashBucketLookup.lookup (records.map (replace key value)) query=
      (WordHashBucketLookup.lookup records query).map (fun previous => if query=key then value else previous) := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨stored,previous⟩
    by_cases hk : stored=key
    · have hr : replace key value (stored,previous)=(stored,value) := by simp only [replace,hk,ite_true]
      rw [List.map_cons,hr]
      by_cases hq : stored=query
      · have he : query=key := hq.symm.trans hk
        simp only [WordHashBucketLookup.lookup,hq,ite_true,Option.map_some,he]
      · simp only [WordHashBucketLookup.lookup,hq,ite_false]
        exact ih
    · have hr : replace key value (stored,previous)=(stored,previous) := by simp only [replace,hk,ite_false]
      rw [List.map_cons,hr]
      by_cases hq : stored=query
      · subst stored
        simp only [WordHashBucketLookup.lookup,ite_true,Option.map_some,hk,ite_false]
      · simp only [WordHashBucketLookup.lookup,hq,ite_false]
        exact ih

end DynamicLexBFS.WordHashChainValue
