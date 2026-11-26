module

public import LNF.Reachability
public import FiniteGraph

public section

/-! A fixed registered vertex universe and the actual single-edge graph edits.
Self arcs are ordinary matrix positions; no vertex is silently created. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

structure GraphState (n : Nat) where
  adjacency : Adjacency n
  entry : Fin n

def GraphState.Arc {n : Nat} (G : GraphState n) (a b : Fin n) : Prop :=
  G.adjacency a b = true

def GraphState.insert {n : Nat} (G : GraphState n) (x y : Fin n) : GraphState n :=
  ⟨fun a b => if a = x ∧ b = y then true else G.adjacency a b, G.entry⟩

def GraphState.remove {n : Nat} (G : GraphState n) (x y : Fin n) : GraphState n :=
  ⟨fun a b => if a = x ∧ b = y then false else G.adjacency a b, G.entry⟩

theorem registered_universe_nonempty {n : Nat} (G : GraphState n) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le G.entry.val) G.entry.isLt

theorem insert_arc_iff {n : Nat} (G : GraphState n) (x y a b : Fin n) :
    (G.insert x y).Arc a b ↔ insertEdge G.Arc x y a b := by
  by_cases selected : a = x ∧ b = y
  · simp [GraphState.Arc, GraphState.insert, insertEdge, selected]
  · simp [GraphState.Arc, GraphState.insert, insertEdge, selected]

theorem remove_arc_iff {n : Nat} (G : GraphState n) (x y a b : Fin n) :
    (G.remove x y).Arc a b ↔ removeEdge G.Arc x y a b := by
  by_cases selected : a = x ∧ b = y
  · simp [GraphState.Arc, GraphState.remove, removeEdge, selected]
  · simp only [GraphState.Arc, GraphState.remove, if_neg selected]
    constructor
    · intro arc
      exact ⟨arc, selected⟩
    · intro arc
      exact arc.1

theorem insert_other_arc {n : Nat} (G : GraphState n) (x y a b : Fin n)
    (other : ¬ (a = x ∧ b = y)) :
    (G.insert x y).Arc a b ↔ G.Arc a b := by
  simpa [insertEdge, other] using insert_arc_iff G x y a b

theorem remove_other_arc {n : Nat} (G : GraphState n) (x y a b : Fin n)
    (other : ¬ (a = x ∧ b = y)) :
    (G.remove x y).Arc a b ↔ G.Arc a b := by
  simpa [removeEdge, other] using remove_arc_iff G x y a b

theorem registered_updates_exact {n : Nat} (G : GraphState n) (x y : Fin n) :
    (∀ a b, (G.insert x y).Arc a b ↔ insertEdge G.Arc x y a b) ∧
    (∀ a b, (G.remove x y).Arc a b ↔ removeEdge G.Arc x y a b) ∧
    (G.insert x y).entry = G.entry ∧ (G.remove x y).entry = G.entry :=
  ⟨insert_arc_iff G x y, remove_arc_iff G x y, rfl, rfl⟩

end LNF
