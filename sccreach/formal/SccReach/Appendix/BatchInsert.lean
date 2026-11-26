module

public import SccReach.Spec.State
public import SccReach.Basic.SCC

/-! Appendix B, incremental batching (R40; APB-2, APB-6, APB-7, APB-10). A batch is a set `A` of edges, added at once:
`G.addAll A`. Filtering self-loops and edges inside one existing component is sound (`batchInsert_filter_sound`); the graph
with the existing SCCs collapsed and the batch mapped in has the same reachability and SCCs (`condensation_insert_commutes`,
`condensation_sameSCC`, method 1); merges only happen among the vertices reachable from the endpoints of the batch
(`batchInsert_merge_local`, method 2); and with stale reachability a merge can be missed (`stale_reach_misses_merge`). -/

namespace SccReach.Appendix

public section

open Classical

namespace BatchInsert

variable {n : Nat}

/-- Add a set of edges at once. -/
@[expose] def _root_.SccReach.Digraph.addAll (G : Digraph n) (A : Fin n → Fin n → Prop) : Digraph n :=
  fun x => VSet.ofPred fun y => G.Edge x y ∨ A x y

theorem edge_addAll (G : Digraph n) (A : Fin n → Fin n → Prop) (x y : Fin n) :
    (G.addAll A).Edge x y ↔ G.Edge x y ∨ A x y := Iff.rfl

theorem le_addAll (G : Digraph n) (A : Fin n → Fin n → Prop) : ∀ x y, G.Edge x y → (G.addAll A).Edge x y :=
  fun _ _ e => Or.inl e

/-- Two graphs whose edges are paths of each other have the same reachability. -/
theorem reaches_iff_of_edges {H K : Digraph n} (h1 : ∀ x y, H.Edge x y → K.Reaches x y)
    (h2 : ∀ x y, K.Edge x y → H.Reaches x y) {u w : Fin n} : H.Reaches u w ↔ K.Reaches u w := by
  constructor
  · intro p
    induction p with
    | edge e => exact h1 _ _ e
    | tail _ e ih => exact ih.trans (h1 _ _ e)
  · intro p
    induction p with
    | edge e => exact h2 _ _ e
    | tail _ e ih => exact ih.trans (h2 _ _ e)

/-- Edges whose endpoints are already connected by a path change nothing. -/
theorem reaches_addAll_redundant (H : Digraph n) (B : Fin n → Fin n → Prop) (h : ∀ x y, B x y → H.Reaches x y)
    {u w : Fin n} : (H.addAll B).Reaches u w ↔ H.Reaches u w := by
  constructor
  · intro p
    induction p with
    | edge e =>
      rcases e with e | e
      · exact Digraph.Reaches.edge e
      · exact h _ _ e
    | @tail y z _ e ih =>
      rcases e with e | e
      · exact ih.tail e
      · exact ih.trans (h _ _ e)
  · intro p
    exact p.mono (le_addAll H B)

/-- The effect of self-loops: they only make the components of their vertices nontrivial. -/
theorem reaches_addLoops (H : Digraph n) (L : Fin n → Prop) {u w : Fin n} :
    (H.addAll (fun x y => x = y ∧ L x)).Reaches u w ↔ H.Reaches u w ∨ (u = w ∧ ∃ x, L x ∧ H.SameSCC u x) := by
  constructor
  · intro p
    induction p with
    | edge e =>
      rcases e with e | e
      · exact Or.inl (Digraph.Reaches.edge e)
      · exact Or.inr ⟨e.1, _, e.2, Digraph.sameSCC_refl H _⟩
    | @tail y z _ e ih =>
      rcases ih with h | ⟨huy, x, hx, hs⟩
      · rcases e with e | e
        · exact Or.inl (h.tail e)
        · exact Or.inl (e.1 ▸ h)
      · rcases e with e | e
        · exact Or.inl (Digraph.Reaches.edge (huy ▸ e))
        · exact Or.inr ⟨huy.trans e.1, x, hx, hs⟩
  · rintro (h | ⟨rfl, x, hx, hs⟩)
    · exact h.mono (le_addAll H _)
    · have hm := (Digraph.sameSCC_iff_mutualRefl H u x).1 hs
      have h1 := hm.1.mono (le_addAll H (fun x y => x = y ∧ L x))
      have h2 := hm.2.mono (le_addAll H (fun x y => x = y ∧ L x))
      have hl : (H.addAll (fun x y => x = y ∧ L x)).Reaches x x := Digraph.Reaches.edge (Or.inr ⟨rfl, hx⟩)
      exact (h1.trans_reaches hl).trans_refl h2

/-- The part of the batch that is kept: edges between two different components of `G`. -/
@[expose] def kept (G : Digraph n) (A : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun x y => A x y ∧ x ≠ y ∧ ¬ G.SameSCC x y

/-- **APB-2.** Filtering the self-loops and the edges inside a component of `G` is sound: the batch reaches exactly what the
kept edges reach, plus the effect of the self-loops, which only make the components of their vertices nontrivial. -/
theorem batchInsert_filter_sound (G : Digraph n) (A : Fin n → Fin n → Prop) {u w : Fin n} :
    (G.addAll A).Reaches u w ↔
      (G.addAll (kept G A)).Reaches u w ∨ (u = w ∧ ∃ x, A x x ∧ (G.addAll (kept G A)).SameSCC u x) := by
  have e : (G.addAll A).Reaches u w ↔ ((G.addAll (kept G A)).addAll (fun x y => x = y ∧ A x x)).Reaches u w := by
    apply reaches_iff_of_edges
    · intro x y hxy
      rcases hxy with hg | ha
      · exact Digraph.Reaches.edge (Or.inl (Or.inl hg))
      · by_cases hxy : x = y
        · subst hxy
          exact Digraph.Reaches.edge (Or.inr ⟨rfl, ha⟩)
        · by_cases hs : G.SameSCC x y
          · rcases hs with h | ⟨h1, _⟩
            · exact absurd h hxy
            · exact h1.mono (fun a b e => Or.inl (Or.inl e))
          · exact Digraph.Reaches.edge (Or.inl (Or.inr ⟨ha, hxy, hs⟩))
    · intro x y hxy
      rcases hxy with hk | hl
      · rcases hk with hg | hk
        · exact Digraph.Reaches.edge (Or.inl hg)
        · exact Digraph.Reaches.edge (Or.inr hk.1)
      · exact Digraph.Reaches.edge (Or.inr (hl.1 ▸ hl.2))
  rw [e]
  exact reaches_addLoops _ _

/-! ### Method 1: collapsing the existing components -/

/-- The graph with the vertices replaced by their representatives (edges inside a component become self-loops). -/
@[expose] def collapse (H : Digraph n) (rep : Fin n → Fin n) : Digraph n :=
  fun a => VSet.ofPred fun b => ∃ x y, H.Edge x y ∧ rep x = a ∧ rep y = b

/-- **APB-6.** Recomputing reachability on the graph in which the existing SCCs of `G` are collapsed and the batch is mapped in
gives the reachability of `G + A`: the results can be merged directly. -/
theorem condensation_insert_commutes {G : Digraph n} {A : Fin n → Fin n → Prop} {rep : Fin n → Fin n}
    (hrep : ∀ v w, rep v = rep w ↔ G.SameSCC v w) {u w : Fin n} :
    (G.addAll A).Reaches u w ↔ (collapse (G.addAll A) rep).Reaches (rep u) (rep w) := by
  constructor
  · intro p
    induction p with
    | edge e => exact Digraph.Reaches.edge ⟨_, _, e, rfl, rfl⟩
    | @tail y z _ e ih => exact ih.tail ⟨y, z, e, rfl, rfl⟩
  · intro q
    have key : ∀ a b, (collapse (G.addAll A) rep).Reaches a b → ∀ u w, rep u = a → rep w = b →
        (G.addAll A).Reaches u w := by
      intro a b q
      induction q with
      | edge e =>
        intro u w hu hw
        obtain ⟨x, y, hxy, hx, hy⟩ := e
        have h1 := ((Digraph.sameSCC_iff_mutualRefl G u x).1 ((hrep u x).1 (hu.trans hx.symm))).1.mono
          (le_addAll G A)
        have h2 := ((Digraph.sameSCC_iff_mutualRefl G y w).1 ((hrep y w).1 (hy.trans hw.symm))).1.mono
          (le_addAll G A)
        exact (Digraph.ReachesRefl.head hxy h2 |> fun r => h1.trans_reaches r)
      | @tail c d _ e ih =>
        intro u w hu hw
        obtain ⟨x, y, hxy, hx, hy⟩ := e
        have h1 := ih u x hu hx
        have h2 := ((Digraph.sameSCC_iff_mutualRefl G y w).1 ((hrep y w).1 (hy.trans hw.symm))).1.mono
          (le_addAll G A)
        exact (h1.tail hxy).trans_refl h2
    exact key _ _ q u w rfl rfl

/-- **APB-6.** The SCCs of `G + A` are those of the collapsed graph. -/
theorem condensation_sameSCC {G : Digraph n} {A : Fin n → Fin n → Prop} {rep : Fin n → Fin n}
    (hrep : ∀ v w, rep v = rep w ↔ G.SameSCC v w) {u w : Fin n} :
    (G.addAll A).SameSCC u w ↔ (collapse (G.addAll A) rep).SameSCC (rep u) (rep w) := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(condensation_insert_commutes hrep).1 h1, (condensation_insert_commutes hrep).1 h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · have hs := (hrep u w).1 h
      rcases hs with rfl | ⟨a, b⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a.mono (le_addAll G A), b.mono (le_addAll G A)⟩
    · exact Or.inr ⟨(condensation_insert_commutes hrep).2 h1, (condensation_insert_commutes hrep).2 h2⟩

/-! ### Method 2: merges are local to the endpoints of the batch -/

/-- Every vertex reachable (in `G`) from a source or a target of an edge of the batch. -/
@[expose] def endpointReach (G : Digraph n) (A : Fin n → Fin n → Prop) : VSet n :=
  VSet.ofPred fun v => ∃ x y, A x y ∧ (G.ReachesRefl x v ∨ G.ReachesRefl y v)

/-- A path of `G + A` is a path of `G`, or ends with a path of `G` that starts at the target of a batch edge. -/
theorem reaches_addAll_cases {G : Digraph n} {A : Fin n → Fin n → Prop} {u v : Fin n}
    (p : (G.addAll A).Reaches u v) : G.Reaches u v ∨ ∃ x y, A x y ∧ G.ReachesRefl y v := by
  induction p with
  | edge e =>
    rcases e with e | e
    · exact Or.inl (Digraph.Reaches.edge e)
    · exact Or.inr ⟨_, _, e, Or.inl rfl⟩
  | @tail y z _ e ih =>
    rcases e with e | e
    · rcases ih with h | ⟨a, b, hab, hr⟩
      · exact Or.inl (h.tail e)
      · exact Or.inr ⟨a, b, hab, Or.inr (hr.tail e)⟩
    · exact Or.inr ⟨_, _, e, Or.inl rfl⟩

/-- **APB-7.** Two vertices that are in one SCC of `G + A` but not of `G` are both reachable from the endpoints of the batch:
the SCC computation can be restricted to those components. -/
theorem batchInsert_merge_local {G : Digraph n} {A : Fin n → Fin n → Prop} {u w : Fin n}
    (h : (G.addAll A).SameSCC u w) (hn : ¬ G.SameSCC u w) :
    u ∈ endpointReach G A ∧ w ∈ endpointReach G A := by
  rcases h with rfl | ⟨huw, hwu⟩
  · exact absurd (Digraph.sameSCC_refl G _) hn
  have tgt : ∀ v, (∃ x y, A x y ∧ G.ReachesRefl y v) → v ∈ endpointReach G A := by
    rintro v ⟨x, y, hxy, hr⟩
    exact ⟨x, y, hxy, Or.inr hr⟩
  have step : ∀ a b, (∃ x y, A x y ∧ G.ReachesRefl y a) → G.Reaches a b → (∃ x y, A x y ∧ G.ReachesRefl y b) := by
    rintro a b ⟨x, y, hxy, hr⟩ hab
    exact ⟨x, y, hxy, Or.inr (hr.trans_reaches hab)⟩
  rcases reaches_addAll_cases huw with h1 | h1 <;> rcases reaches_addAll_cases hwu with h2 | h2
  · exact absurd (Or.inr ⟨h1, h2⟩) hn
  · exact ⟨tgt _ h2, tgt _ (step _ _ h2 h1)⟩
  · exact ⟨tgt _ (step _ _ h1 h2), tgt _ h1⟩
  · exact ⟨tgt _ h2, tgt _ h1⟩

/-! ### Stale reachability -/

/-- The batch `{(0, 1), (1, 0)}` on two vertices. -/
@[expose] def swapBatch : Fin 2 → Fin 2 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

theorem no_reach_empty {x y : Fin 2} : ¬ (Digraph.empty : Digraph 2).Reaches x y := by
  intro p
  induction p with
  | edge e => exact absurd e (by simp)
  | tail _ e ih => exact absurd e (by simp)

/-- **APB-10.** With stale reachability the merge test misses the merge: on the empty graph the reachability information
(valid for the graph before the batch) answers "no" for the test "does the target reach the source" of both edges of the
batch `{(0, 1), (1, 0)}`, yet the two vertices form one SCC after the batch. -/
theorem stale_reach_misses_merge :
    (∀ st : State 2, Inv (Digraph.empty : Digraph 2) st → ∀ x y, swapBatch x y → ¬ st.query y x) ∧
    (Digraph.empty.addAll swapBatch).SameSCC 0 1 ∧ (0 : Fin 2) ≠ 1 := by
  refine ⟨fun st hI x y _ hq => no_reach_empty ((hI.query_correct y x).1 hq), ?_, by decide⟩
  refine Or.inr ⟨Digraph.Reaches.edge (Or.inr (Or.inl ⟨rfl, rfl⟩)), Digraph.Reaches.edge (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- **APB-10.** With continuously updated reachability the second edge of the batch is detected: after the first edge `(0, 1)`
is processed, every valid state answers that `0` reaches `1`, which is the merge test for the edge `(1, 0)`. -/
theorem updated_reach_detects {st : State 2} (hI : Inv ((Digraph.empty : Digraph 2).insertEdge 0 1) st) :
    st.query 0 1 := by
  refine (hI.query_correct 0 1).2 (Digraph.Reaches.edge ?_)
  exact (Digraph.edge_insertEdge _ 0 1 0 1).2 (Or.inr ⟨rfl, rfl⟩)

end BatchInsert

end

end SccReach.Appendix
