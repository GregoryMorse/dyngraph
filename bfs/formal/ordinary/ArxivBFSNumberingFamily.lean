module
public import ArxivBFSBridge

@[expose] public section

set_option autoImplicit false

namespace DynamicLexBFS.ArxivBFSNumberingFamily
open Metric

inductive Vertex (k : Nat) where
  | root
  | a (index : Fin k)
  | b (index : Fin k)
  deriving DecidableEq

def edge {k : Nat} (added : Bool) : Vertex k → Vertex k → Bool
  | .root,.a _ => true
  | .a i,.b j => decide (i=j ∨ added=true ∧ i.val=0 ∧ j.val+1=k)
  | _,_ => false

def level {k : Nat} : Vertex k → Nat
  | .root => 0
  | .a _ => 1
  | .b _ => 2

theorem edge_levels {k : Nat} (added : Bool) (u v : Vertex k) (he : edge added u v=true) :
    level v=level u+1 := by
  cases u <;> cases v <;> simp_all [edge,level]

theorem walk_level {k : Nat} (added : Bool) (v : Vertex k) (n : Nat)
    (hw : Walk (edge added) .root v n) : n=level v := by
  induction hw with
  | root => rfl
  | @step u v n _ he ih =>
    have hl:=edge_levels added u v he
    omega

theorem shortest {k : Nat} (added : Bool) (v : Vertex k) :
    Walk (edge added) .root v (level v) ∧ ∀ n,Walk (edge added) .root v n → level v≤n := by
  refine ⟨?_,?_⟩
  · cases v with
    | root => exact .root
    | a i => exact .step .root rfl
    | b i =>
      have ha : Walk (edge added) .root (.a i) 1:=.step .root rfl
      exact .step ha (by simp [edge])
  · intro n hn
    rw [walk_level added v n hn]
    exact Nat.le_refl _

def parent {k : Nat} (added : Bool) : Vertex k → Option (Vertex k)
  | .root => none
  | .a _ => some .root
  | .b i => some (.a (if added=true ∧ i.val+1=k then ⟨0,by have h:=i.isLt;omega⟩ else i))

theorem parent_unchanged {k : Nat} (v : Vertex k)
    (hn : ∀ i : Fin k,v=Vertex.b i → i.val+1≠k) : parent true v=parent false v := by
  cases v with
  | root => rfl
  | a i => rfl
  | b i => simp [parent,hn i rfl]

theorem last_parent_changes (k : Nat) (hk : 2≤k) (i : Fin k) (hi : i.val+1=k) :
    parent true (.b i)≠parent false (.b i) := by
  let first : Fin k:=⟨0,by omega⟩
  have ht : parent true (.b i)=some (.a first):=by simp [parent,hi,first]
  have hf : parent false (.b i)=some (.a i):=by simp [parent]
  rw [ht,hf]
  intro he
  have hv:=congrArg Fin.val (Vertex.a.inj (Option.some.inj he))
  change 0=i.val at hv
  omega

theorem one_parent_changes (k : Nat) (hk : 2≤k) :
    ∃ target : Vertex k,parent true target≠parent false target ∧
      ∀ v,v≠target → parent true v=parent false v := by
  let last : Fin k:=⟨k-1,by omega⟩
  have hl : last.val+1=k:=by dsimp only [last];omega
  refine ⟨.b last,last_parent_changes k hk last hl,?_⟩
  intro v hv
  apply parent_unchanged v
  intro i hvi hi
  apply hv
  rw [hvi]
  apply congrArg Vertex.b
  apply Fin.ext
  change i.val=k-1
  omega

theorem insertion_graph (k : Nat) (hk : 2≤k) :
    edge (k:=k) true=Dynamic.update true (edge false)
      (.a ⟨0,by omega⟩) (.b ⟨k-1,by omega⟩) := by
  funext u v
  cases u with
  | root => cases v <;> simp [edge,Dynamic.update]
  | b i => cases v <;> simp [edge,Dynamic.update]
  | a i =>
    cases v with
    | root => simp [edge,Dynamic.update,Dynamic.changed]
    | a j => simp [edge,Dynamic.update,Dynamic.changed]
    | b j =>
      have hjiff : j.val=k-1 ↔ j.val+1=k:=by omega
      by_cases hi : i.val=0 <;> by_cases hj : j.val+1=k <;>
        simp [edge,Dynamic.update,Dynamic.changed,Fin.ext_iff,hjiff,hi,hj]

-- Vertex labels are 0 for the root, 1..k for a, and k+1..2*k for b.
-- The two options emit b_last before or after b_0 inside a_0's child block.
def newAt (k : Nat) (afterFirst : Bool) (position : Nat) : Nat :=
  if position≤k then position else
    let offset:=position-(k+1)
    if afterFirst then
      if offset=0 then k+1 else if offset=1 then 2*k else position-1
    else if offset=0 then 2*k else position-1

theorem changed_position (k : Nat) (hk : 3≤k) (afterFirst : Bool)
    (j : Fin (k-1)) : newAt k afterFirst (k+2+j.val)≠k+2+j.val := by
  have hj:=j.isLt
  have hp : ¬ k+2+j.val≤k:=by omega
  have hz : k+2+j.val-(k+1)≠0:=by omega
  simp only [newAt,hp,ite_false,hz]
  cases afterFirst with
  | false => simp only [Bool.false_eq_true,ite_false];omega
  | true =>
    simp only [ite_true]
    split <;> omega

theorem numbering_positions (k : Nat) (hk : 3≤k) (afterFirst : Bool) :
    ∃ positions : Fin (k-1) → Nat,
      (∀ i j,positions i=positions j → i=j) ∧
      ∀ j,positions j<2*k+1 ∧ newAt k afterFirst (positions j)≠positions j := by
  refine ⟨fun j=>k+2+j.val,?_,?_⟩
  · intro i j he
    change k+2+i.val=k+2+j.val at he
    apply Fin.ext
    omega
  · intro j
    constructor
    · change k+2+j.val<2*k+1
      have h:=j.isLt
      omega
    · exact changed_position k hk afterFirst j

theorem k2_unchanged : (List.range 5).map (newAt 2 true)=List.range 5 := by decide

theorem k2_parent_blocks (i j : Fin 2) :
    (if i.val+1=2 then 0 else i.val)≤(if j.val+1=2 then 0 else j.val) := by
  have hi:=i.isLt
  have hj:=j.isLt
  split <;> split <;> omega

end DynamicLexBFS.ArxivBFSNumberingFamily
