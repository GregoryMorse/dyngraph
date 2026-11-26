module
public import Graph

@[expose] public section

/-! A finite Boolean adjacency interface for the enumerative results. -/

namespace ReducibleFlow.Formal

/-- The manuscript counts directed graphs on a fixed finite vertex set.
    `Fin n` avoids any implicit quotient by isomorphism at this layer. -/
abbrev Adjacency (n : Nat) := Fin n → Fin n → Bool

def Arc {n : Nat} (G : Adjacency n) (u v : Fin n) : Prop :=
  G u v = true

def eraseLoops {n : Nat} (G : Adjacency n) : Adjacency n :=
  fun u v => if u = v then false else G u v

theorem arc_eraseLoops_iff {n : Nat} (G : Adjacency n) (u v : Fin n) :
    Arc (eraseLoops G) u v ↔ withoutLoops (Arc G) u v := by
  by_cases h : u = v
  · subst v
    simp [Arc, eraseLoops, withoutLoops]
  · simp [Arc, eraseLoops, withoutLoops, h]

theorem reach_eraseLoops_iff {n : Nat} (G : Adjacency n) (u v : Fin n) :
    Reach (Arc (eraseLoops G)) u v ↔ Reach (Arc G) u v := by
  constructor
  · intro h
    exact reach_mono (fun a b e =>
      (arc_eraseLoops_iff G a b).mp e |>.2) h
  · intro h
    have h' : Reach (withoutLoops (Arc G)) u v := reach_withoutLoops.mpr h
    exact reach_mono (fun a b e => (arc_eraseLoops_iff G a b).mpr e) h'

theorem strong_eraseLoops_iff {n : Nat} (G : Adjacency n) :
    Strong (Arc (eraseLoops G)) ↔ Strong (Arc G) := by
  constructor
  · intro h u v
    exact (reach_eraseLoops_iff G u v).mp (h u v)
  · intro h u v
    exact (reach_eraseLoops_iff G u v).mpr (h u v)

theorem deleted_reach_eraseLoops_iff {n : Nat} (G : Adjacency n)
    (x a b : Fin n) :
    Reach (deleteVertex (Arc (eraseLoops G)) x) a b ↔
      Reach (deleteVertex (Arc G) x) a b := by
  have edge_iff (u v : Fin n) :
      deleteVertex (Arc (eraseLoops G)) x u v ↔
        withoutLoops (deleteVertex (Arc G) x) u v := by
    constructor
    · intro ⟨hu, hv, edge⟩
      have h := (arc_eraseLoops_iff G u v).mp edge
      exact ⟨h.1, hu, hv, h.2⟩
    · intro ⟨hne, hu, hv, edge⟩
      exact ⟨hu, hv, (arc_eraseLoops_iff G u v).mpr ⟨hne, edge⟩⟩
  constructor
  · intro h
    have h' : Reach (withoutLoops (deleteVertex (Arc G) x)) a b :=
      reach_mono (fun u v edge => (edge_iff u v).mp edge) h
    exact reach_withoutLoops.mp h'
  · intro h
    have h' : Reach (withoutLoops (deleteVertex (Arc G) x)) a b :=
      reach_withoutLoops.mpr h
    exact reach_mono (fun u v edge => (edge_iff u v).mpr edge) h'

theorem dominates_eraseLoops_iff {n : Nat} (G : Adjacency n)
    (root x target : Fin n) :
    Dominates (Arc (eraseLoops G)) root x target ↔
      Dominates (Arc G) root x target := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (fun path =>
        h ((deleted_reach_eraseLoops_iff G x root target).mpr path)))
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (fun path =>
        h ((deleted_reach_eraseLoops_iff G x root target).mp path)))

def StrongGraph {n : Nat} (G : Adjacency n) : Prop := Strong (Arc G)

def SCCAfterDeletion {n : Nat} (G : Adjacency n)
    (x a b : Fin n) : Prop :=
  SameSCC (deleteVertex (Arc G) x) a b

/-- Removing self-loops preserves every SCC, as well as connectivity. -/
theorem scc_eraseLoops_iff {n : Nat} (G : Adjacency n)
    (a b : Fin n) :
    SameSCC (Arc (eraseLoops G)) a b ↔ SameSCC (Arc G) a b := by
  constructor
  · intro h
    exact ⟨(reach_eraseLoops_iff G a b).mp h.1,
      (reach_eraseLoops_iff G b a).mp h.2⟩
  · intro h
    exact ⟨(reach_eraseLoops_iff G a b).mpr h.1,
      (reach_eraseLoops_iff G b a).mpr h.2⟩

end ReducibleFlow.Formal

