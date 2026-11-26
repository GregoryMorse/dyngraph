module

public import SccReach.Basic.SCC
public import SccReach.Basic.DAG

/-! Claims of the introduction (R42; INT-10, REL-8, REL-16, E17): insertion coarsens the SCC partition, so the number of SCCs
never increases and the set of vertices on a cycle never shrinks (E17); a strong bridge is an edge inside one SCC; a virtual
root is a trivial SCC that changes nothing among the old vertices. -/

namespace SccReach.Misc

public section

open Classical SccReach

variable {n : Nat}

/-- Adding edges keeps vertices in one SCC together. -/
theorem coarsen_of_le {G H : Digraph n} (hle : ∀ x y, G.Edge x y → H.Edge x y) {u w : Fin n}
    (h : G.SameSCC u w) : H.SameSCC u w := by
  rcases h with rfl | ⟨a, b⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a.mono hle, b.mono hle⟩

/-- **INT-10 / E17.** Inserting an edge only merges SCCs: the partition coarsens. -/
theorem insert_coarsens_scc (G : Digraph n) (a b : Fin n) {u w : Fin n} (h : G.SameSCC u w) :
    (G.insertEdge a b).SameSCC u w :=
  coarsen_of_le (fun x y e => (Digraph.edge_insertEdge G a b x y).2 (Or.inl e)) h

/-- The least vertex of every SCC represents it. -/
@[expose] def sccReps (G : Digraph n) : VSet n := VSet.ofPred fun v => ∀ w, G.SameSCC v w → v ≤ w

/-- The number of SCCs. -/
@[expose] noncomputable def sccCount (G : Digraph n) : Nat := (sccReps G).card

/-- **INT-10 / E17.** More edges, fewer (or as many) SCCs. -/
theorem sccCount_antitone {G H : Digraph n} (hle : ∀ x y, G.Edge x y → H.Edge x y) : sccCount H ≤ sccCount G := by
  apply VSet.card_mono
  intro v hv
  have hv' : ∀ w, H.SameSCC v w → v ≤ w := hv
  exact fun w hw => hv' w (coarsen_of_le hle hw)

theorem sccCount_insertEdge_le (G : Digraph n) (a b : Fin n) : sccCount (G.insertEdge a b) ≤ sccCount G :=
  sccCount_antitone fun x y e => (Digraph.edge_insertEdge G a b x y).2 (Or.inl e)

/-- The vertices on a cycle (in a non-trivial SCC). -/
@[expose] def nontrivialSet (G : Digraph n) : VSet n := VSet.ofPred fun v => G.Reaches v v

/-- **E17.** The set of vertices in non-trivial SCCs never shrinks under insertion. -/
theorem nontrivialSet_monotone {G H : Digraph n} (hle : ∀ x y, G.Edge x y → H.Edge x y) :
    nontrivialSet G ⊆ nontrivialSet H := by
  intro v hv
  have hv' : G.Reaches v v := hv
  exact hv'.mono hle

/-! ### Strong bridges -/

/-- A strong bridge: an edge whose deletion increases the number of SCCs. -/
@[expose] def StrongBridge (G : Digraph n) (a b : Fin n) : Prop :=
  G.Edge a b ∧ sccCount G < sccCount (G.deleteEdge a b)

/-- Deleting an edge between two different SCCs changes no SCC. -/
theorem delete_sameSCC_of_not_sameSCC {G : Digraph n} {a b : Fin n} (e : G.Edge a b) (hn : ¬ G.SameSCC a b)
    {u w : Fin n} : (G.deleteEdge a b).SameSCC u w ↔ G.SameSCC u w := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Digraph.reaches_deleteEdge_mono G a b h1, Digraph.reaches_deleteEdge_mono G a b h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · have close : G.ReachesRefl b a → False := fun hba =>
        hn ((Digraph.sameSCC_iff_mutualRefl G a b).2 ⟨Or.inr (Digraph.Reaches.edge e), hba⟩)
      refine Or.inr ⟨?_, ?_⟩
      · rcases Digraph.reaches_deleteEdge_cases G a b h1 with p | ⟨q1, q2⟩
        · exact p
        · exact (close (Digraph.ReachesRefl.trans
            (Digraph.reachesRefl_deleteEdge_mono G a b q2)
            (Digraph.ReachesRefl.trans (Or.inr h2) (Digraph.reachesRefl_deleteEdge_mono G a b q1)))).elim
      · rcases Digraph.reaches_deleteEdge_cases G a b h2 with p | ⟨q1, q2⟩
        · exact p
        · exact (close (Digraph.ReachesRefl.trans
            (Digraph.reachesRefl_deleteEdge_mono G a b q2)
            (Digraph.ReachesRefl.trans (Or.inr h1) (Digraph.reachesRefl_deleteEdge_mono G a b q1)))).elim

/-- **REL-8.** A strong bridge lies inside one SCC: deleting an edge between two SCCs never increases their number. -/
theorem strongBridge_endpoints_same_scc {G : Digraph n} {a b : Fin n} (h : StrongBridge G a b) : G.SameSCC a b := by
  apply Classical.byContradiction
  intro hn
  have e : sccReps (G.deleteEdge a b) = sccReps G := by
    apply VSet.ext
    intro v
    constructor
    · intro hv
      have hv' : ∀ w, (G.deleteEdge a b).SameSCC v w → v ≤ w := hv
      exact fun w hw => hv' w ((delete_sameSCC_of_not_sameSCC h.1 hn).2 hw)
    · intro hv
      have hv' : ∀ w, G.SameSCC v w → v ≤ w := hv
      exact fun w hw => hv' w ((delete_sameSCC_of_not_sameSCC h.1 hn).1 hw)
  have h2 := h.2
  unfold sccCount at h2
  rw [e] at h2
  exact Nat.lt_irrefl _ h2

/-! ### The virtual root -/

/-- Add a fresh vertex `last n` with an edge to every old vertex. -/
@[expose] def withRoot (G : Digraph n) : Digraph (n + 1) := fun x =>
  VSet.ofPred fun y => (x = Fin.last n ∧ y ≠ Fin.last n) ∨
    ∃ a b, G.Edge a b ∧ x = Fin.castSucc a ∧ y = Fin.castSucc b

theorem cs_ne_last (a : Fin n) : Fin.castSucc a ≠ Fin.last n := by
  intro h
  have := congrArg Fin.val h
  have h2 := a.isLt
  simp at this
  omega

theorem no_edge_to_root (G : Digraph n) {x : Fin (n + 1)} : ¬ (withRoot G).Edge x (Fin.last n) := by
  rintro (⟨_, h⟩ | ⟨a, b, _, _, h⟩)
  · exact h rfl
  · exact cs_ne_last b h.symm

theorem reaches_ne_root (G : Digraph n) {x y : Fin (n + 1)} (p : (withRoot G).Reaches x y) : y ≠ Fin.last n := by
  induction p with
  | edge e => exact fun h => no_edge_to_root G (h ▸ e)
  | tail _ e _ => exact fun h => no_edge_to_root G (h ▸ e)

theorem root_reaches (G : Digraph n) (a : Fin n) : (withRoot G).Reaches (Fin.last n) (Fin.castSucc a) :=
  Digraph.Reaches.edge (Or.inl ⟨rfl, cs_ne_last a⟩)

theorem reaches_of_castSucc {G : Digraph n} {x y : Fin (n + 1)} (p : (withRoot G).Reaches x y) :
    ∀ a, x = Fin.castSucc a → ∃ b, y = Fin.castSucc b ∧ G.Reaches a b := by
  induction p with
  | edge e =>
    intro a ha
    rcases e with ⟨h, _⟩ | ⟨a1, b1, he, hx, hy⟩
    · exact absurd (ha ▸ h) (cs_ne_last a)
    · have : a1 = a := Fin.castSucc_inj.1 (hx.symm.trans ha)
      subst this
      exact ⟨b1, hy, Digraph.Reaches.edge he⟩
  | tail _ e ih =>
    intro a ha
    obtain ⟨b, hb, hr⟩ := ih a ha
    rcases e with ⟨h, _⟩ | ⟨a1, b1, he, hx, hy⟩
    · exact absurd (hb ▸ h) (cs_ne_last b)
    · have : a1 = b := Fin.castSucc_inj.1 (hx.symm.trans hb)
      subst this
      exact ⟨b1, hy, hr.tail he⟩

/-- **REL-16.** The virtual root changes no reachability among the old vertices. -/
theorem withRoot_reaches (G : Digraph n) {a b : Fin n} :
    (withRoot G).Reaches (Fin.castSucc a) (Fin.castSucc b) ↔ G.Reaches a b := by
  constructor
  · intro p
    obtain ⟨b1, hb, hr⟩ := reaches_of_castSucc p a rfl
    exact (Fin.castSucc_inj.1 hb) ▸ hr
  · intro p
    induction p with
    | edge e => exact Digraph.Reaches.edge (Or.inr ⟨_, _, e, rfl, rfl⟩)
    | tail _ e ih => exact ih.tail (Or.inr ⟨_, _, e, rfl, rfl⟩)

/-- **REL-16.** ... nor any SCC among the old vertices. -/
theorem withRoot_sameSCC (G : Digraph n) {a b : Fin n} :
    (withRoot G).SameSCC (Fin.castSucc a) (Fin.castSucc b) ↔ G.SameSCC a b := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (Fin.castSucc_inj.1 h)
    · exact Or.inr ⟨(withRoot_reaches G).1 h1, (withRoot_reaches G).1 h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(withRoot_reaches G).2 h1, (withRoot_reaches G).2 h2⟩

/-- **REL-16.** The virtual root reaches every old vertex and is a trivial SCC: it is not on a cycle and shares its SCC with
no other vertex. -/
theorem virtualRoot_trivial (G : Digraph n) :
    (∀ a, (withRoot G).Reaches (Fin.last n) (Fin.castSucc a)) ∧ ¬ (withRoot G).Reaches (Fin.last n) (Fin.last n) ∧
      ∀ v, (withRoot G).SameSCC (Fin.last n) v → v = Fin.last n := by
  refine ⟨root_reaches G, fun p => reaches_ne_root G p rfl, ?_⟩
  rintro v (rfl | ⟨_, h2⟩)
  · rfl
  · exact absurd rfl (reaches_ne_root G h2)

end

end SccReach.Misc
