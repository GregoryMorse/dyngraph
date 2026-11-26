module
public import WordHashLinkedLookup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLinkedBuild
open WordHashBucketLookup WordHashLinkedLookup

def write (heap : Heap) (address : Nat) (node : Node) : Heap :=
  fun key => if key=address then some node else heap key

theorem chain_write_fresh (heap : Heap) (address : Nat) (records : List Entry)
    (hc : Chain heap address records) (fresh : Nat) (node : Node) (hf : heap fresh=none) :
    Chain (write heap fresh node) address records := by
  induction hc with
  | nil => exact Chain.nil
  | cons address current rest hn hs ht ih =>
    have he : address≠fresh := by
      intro he;rw [he,hf] at hs;cases hs
    exact Chain.cons address current rest hn (by simp only [write,he,ite_false,hs]) ih

def build : List Entry → Nat → Nat × Heap
  | [],_ => (0,fun _ => none)
  | (key,value)::rest,base =>
      let tail := build rest (base+1)
      (base,write tail.2 base ⟨key,value,tail.1⟩)

theorem below_empty (records : List Entry) (base key : Nat) (hb : key<base) :
    (build records base).2 key=none := by
  induction records generalizing base with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨vertex,value⟩
    have he : key≠base := by omega
    simp only [build,write,he,ite_false]
    exact ih (base+1) (by omega)

theorem chain (records : List Entry) (base : Nat) (hb : 0<base) :
    Chain (build records base).2 (build records base).1 records := by
  induction records generalizing base with
  | nil => exact Chain.nil
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    have ht := ih (base+1) (by omega)
    have hf := below_empty rest (base+1) base (by omega)
    have hp := chain_write_fresh _ _ _ ht base ⟨key,value,(build rest (base+1)).1⟩ hf
    exact Chain.cons base ⟨key,value,(build rest (base+1)).1⟩ rest (by omega)
      (by simp only [build,write,ite_true]) hp

theorem support (records : List Entry) (base key : Nat) (node : Node)
    (hs : (build records base).2 key=some node) : base≤key ∧ key<base+records.length := by
  induction records generalizing base with
  | nil => cases hs
  | cons pair rest ih =>
    rcases pair with ⟨vertex,value⟩
    by_cases he : key=base
    · subst key;simp only [List.length_cons];omega
    · simp only [build,write,he,ite_false] at hs
      have h := ih (base+1) hs
      simp only [List.length_cons]
      omega

theorem result (records : List Entry) (query base fuel : Nat) (hb : 0<base) (hf : records.length≤fuel) :
    WordHashLinkedLookup.exec fuel (build records base).2 (build records base).1 query=lookup records query :=
  WordHashLinkedLookup.result _ _ records query fuel (chain records base hb) hf

theorem length_bound (records : List Entry) (query base fuel : Nat) (hb : 0<base) (hf : records.length≤fuel) :
    (WordHashLinkedLookup.trace fuel (build records base).2 (build records base).1 query).length≤
      12*examined records query+8 :=
  WordHashLinkedLookup.length_bound _ _ records query fuel (chain records base hb) hf

end DynamicLexBFS.WordHashLinkedBuild
