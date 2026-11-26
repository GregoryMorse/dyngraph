module
public import WordHashChainValue

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashChainErase
open WordHashLinkedLookup WordHashBucketLookup

def clear (heap : Heap) (target : Nat) : Heap :=
  fun address => if address=target then none else heap address

def remove (key : Nat) : List Entry → List Entry
  | [] => []
  | entry::rest => if entry.1=key then rest else entry::remove key rest

-- Follow only this bucket. On a miss no writes are performed. On a hit,
-- clear the victim and repair just its predecessor (or return a new head).
def erase : Nat → Heap → Nat → Nat → Nat × Heap
  | 0,heap,address,_ => (address,heap)
  | fuel+1,heap,address,key =>
    if address=0 then (0,heap) else
      match heap address with
      | none => (address,heap)
      | some node =>
        if node.key=key then (node.next,clear heap address) else
          let tail := erase fuel heap node.next key
          if tail.1=node.next then (address,tail.2)
          else (address,WordHashLinkedBuild.write tail.2 address {node with next:=tail.1})

theorem remove_subset (key : Nat) (records : List Entry) (name : Nat)
    (hm : name ∈ (remove key records).map Prod.fst) :
    name ∈ records.map Prod.fst := by
  induction records with
  | nil => cases hm
  | cons entry rest ih =>
    by_cases he : entry.1=key
    · simp only [remove,he,ite_true] at hm
      exact List.mem_cons_of_mem _ hm
    · simp only [remove,he,ite_false,List.map_cons] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact List.mem_cons.mpr (Or.inl hm)
      · exact List.mem_cons_of_mem _ (ih hm)

theorem transfer (heap changed : Heap) (address : Nat) (records : List Entry)
    (hc : Chain heap address records)
    (he : ∀ cursor node, heap cursor=some node → node.key ∈ records.map Prod.fst →
      changed cursor=some node) : Chain changed address records := by
  induction hc with
  | nil => exact Chain.nil
  | cons address node rest hn hs ht ih =>
    exact Chain.cons address node rest hn (he address node hs List.mem_cons_self)
      (ih (fun cursor node hs hm => he cursor node hs (List.mem_cons_of_mem _ hm)))

theorem write_outside (heap : Heap) (target : Nat) (old replacement : Node)
    (hs : heap target=some old) (address : Nat) (records : List Entry)
    (hc : Chain heap address records) (hn : old.key ∉ records.map Prod.fst) :
    Chain (WordHashLinkedBuild.write heap target replacement) address records := by
  apply transfer heap _ address records hc
  intro cursor node hread hmem
  have he : cursor≠target := by
    intro he
    subst cursor
    have hv := Option.some.inj (hread.symm.trans hs)
    subst node
    exact hn hmem
  simp only [WordHashLinkedBuild.write,he,ite_false,hread]

theorem clear_outside (heap : Heap) (target : Nat) (old : Node)
    (hs : heap target=some old) (address : Nat) (records : List Entry)
    (hc : Chain heap address records) (hn : old.key ∉ records.map Prod.fst) :
    Chain (clear heap target) address records := by
  apply transfer heap _ address records hc
  intro cursor node hread hmem
  have he : cursor≠target := by
    intro he
    subst cursor
    have hv := Option.some.inj (hread.symm.trans hs)
    subst node
    exact hn hmem
  simp only [clear,he,ite_false,hread]

theorem untouched (heap : Heap) (address : Nat) (records : List Entry) (query fuel guardAddress : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel)
    (hp : ∀ node, heap guardAddress=some node → node.key ∉ records.map Prod.fst) :
    (erase fuel heap address query).2 guardAddress=heap guardAddress := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons address node rest hn hs ht ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hrest : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      have ha : address≠guardAddress := by
        intro he;subst guardAddress
        exact hp node hs List.mem_cons_self
      have hr := ih fuel hrest (fun stored hread hm => hp stored hread (List.mem_cons_of_mem _ hm))
      simp only [erase,hn,ite_false,hs]
      split
      · simp only [clear,Ne.symm ha,ite_false]
      · split
        · exact hr
        · simp only [WordHashLinkedBuild.write,Ne.symm ha,ite_false];exact hr

theorem chain (heap : Heap) (address : Nat) (records : List Entry) (query fuel : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel)
    (hu : (records.map Prod.fst).Nodup) :
    Chain (erase fuel heap address query).2 (erase fuel heap address query).1 (remove query records) := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> exact Chain.nil
  | cons address node rest hn hs ht ih =>
    have hu' := List.nodup_cons.mp hu
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hrest : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      by_cases he : node.key=query
      · simp only [erase,hn,ite_false,hs,he,ite_true,remove]
        exact clear_outside heap address node hs node.next rest ht hu'.1
      · have htail := ih fuel hrest hu'.2
        have hread : (erase fuel heap node.next query).2 address=some node := by
          rw [untouched heap node.next rest query fuel address ht hrest]
          · exact hs
          · intro stored hstored
            have hv := Option.some.inj (hstored.symm.trans hs)
            subst stored;exact hu'.1
        have hmissing : node.key ∉ (remove query rest).map Prod.fst := by
          intro hm;exact hu'.1 (remove_subset query rest node.key hm)
        simp only [erase,hn,ite_false,hs,he,remove]
        split
        · rename_i same
          rw [same] at htail
          exact Chain.cons address node _ hn hread htail
        · exact Chain.cons address {node with next:=(erase fuel heap node.next query).1} _ hn
            (by simp only [WordHashLinkedBuild.write,ite_true])
            (write_outside _ address node _ hread _ _ htail hmissing)

theorem miss (heap : Heap) (address : Nat) (records : List Entry) (query fuel : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel)
    (hm : query ∉ records.map Prod.fst) :
    erase fuel heap address query=(address,heap) := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons address node rest hn hs ht ih =>
    have he : node.key≠query := by intro he;exact hm (List.mem_cons.mpr (Or.inl he.symm))
    have hr : query ∉ rest.map Prod.fst := by intro h;exact hm (List.mem_cons_of_mem _ h)
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hl : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      simp only [erase,hn,ite_false,hs,he,ih fuel hl hr,ite_true]

end DynamicLexBFS.WordHashChainErase
