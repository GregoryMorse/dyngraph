module

public import SccReach.Appendix.BatchInsert
public import SccReach.Proof.RefuteData

/-! Appendix B, decremental and intermixed batching (R41; APB-4, APB-8, APB-9, APB-13; E20, E21, E22). A batch of deletions
is a set `D` of edges, removed at once: `G.delAll D`. Components of `G` without a deleted internal edge stay strongly connected
(`batchDelete_untouched_scc_stays_strong`), reachability is lost only through a deleted edge
(`batchDelete_lost_local`), filtering edges whose source still reaches the target in the graph *after the batch* is sound
(`batchDelete_filter_sound_post_batch`) while the per-edge check is not (`batchDelete_perEdge_filter_unsound`, E20), self-loop
deletions cannot be dropped (E22), and netting an intermixed batch needs valid operation sequences (E21). -/

namespace SccReach.Appendix

public section

open Classical

namespace BatchDelete

variable {n : Nat}

/-- Delete a set of edges at once. -/
@[expose] def _root_.SccReach.Digraph.delAll (G : Digraph n) (D : Fin n → Fin n → Prop) : Digraph n :=
  fun x => VSet.ofPred fun y => G.Edge x y ∧ ¬ D x y

theorem edge_delAll (G : Digraph n) (D : Fin n → Fin n → Prop) (x y : Fin n) :
    (G.delAll D).Edge x y ↔ G.Edge x y ∧ ¬ D x y := Iff.rfl

theorem delAll_le (G : Digraph n) (D : Fin n → Fin n → Prop) : ∀ x y, (G.delAll D).Edge x y → G.Edge x y :=
  fun _ _ e => e.1

/-! ### Method 1: components without a deleted internal edge -/

theorem untouched_reaches {G : Digraph n} {D : Fin n → Fin n → Prop} {u : Fin n}
    (hD : ∀ x y, D x y → ¬ (G.MutualRefl u x ∧ G.MutualRefl u y)) :
    ∀ v, G.Reaches u v → G.Reaches v u → (G.delAll D).Reaches u v := by
  intro v p
  induction p with
  | edge e =>
    intro hb
    exact Digraph.Reaches.edge ⟨e, fun hd => hD _ _ hd ⟨⟨Digraph.ReachesRefl.refl G _, Digraph.ReachesRefl.refl G _⟩,
      ⟨Or.inr (Digraph.Reaches.edge e), Or.inr hb⟩⟩⟩
  | @tail y z hp e ih =>
    intro hb
    have hyu : G.Reaches y u := (Digraph.Reaches.edge e).trans hb
    exact (ih hyu).tail ⟨e, fun hd => hD _ _ hd ⟨⟨Or.inr hp, Or.inr hyu⟩, ⟨Or.inr (hp.tail e), Or.inr hb⟩⟩⟩

/-- **APB-8.** A component of `G` in which no edge of the batch has both endpoints stays strongly connected after the batch:
in the first method it can remain collapsed. -/
theorem batchDelete_untouched_scc_stays_strong {G : Digraph n} {D : Fin n → Fin n → Prop} {u w : Fin n}
    (hD : ∀ x y, D x y → ¬ (G.SameSCC u x ∧ G.SameSCC u y)) (h : G.SameSCC u w) :
    (G.delAll D).SameSCC u w := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨?_, ?_⟩
    · exact untouched_reaches (fun x y hd ⟨a, b⟩ => hD x y hd
        ⟨(Digraph.sameSCC_iff_mutualRefl G u x).2 a, (Digraph.sameSCC_iff_mutualRefl G u y).2 b⟩) w h1 h2
    · exact untouched_reaches (fun x y hd ⟨a, b⟩ => hD x y hd
        ⟨Digraph.sameSCC_trans (Or.inr ⟨h1, h2⟩) ((Digraph.sameSCC_iff_mutualRefl G w x).2 a),
         Digraph.sameSCC_trans (Or.inr ⟨h1, h2⟩) ((Digraph.sameSCC_iff_mutualRefl G w y).2 b)⟩) u h2 h1

/-- **APB-9.** Locality: two vertices that are in one SCC of `G` and not of `G` minus the batch lie in a component that
contains both endpoints of a deleted edge, so only those components need to be decomposed. -/
theorem batchDelete_local {G : Digraph n} {D : Fin n → Fin n → Prop} {u w : Fin n}
    (h : G.SameSCC u w) (hn : ¬ (G.delAll D).SameSCC u w) : ∃ x y, D x y ∧ G.SameSCC u x ∧ G.SameSCC u y := by
  apply Classical.byContradiction
  intro hc
  exact hn (batchDelete_untouched_scc_stays_strong (fun x y hd hxy => hc ⟨x, y, hd, hxy⟩) h)

/-- **APB-9.** Lost set: whatever `u` reaches in `G` it still reaches after the batch, unless the path uses a deleted edge
`x -> y`, so that `u` reaches `x` and `y` reaches the target in `G`. -/
theorem batchDelete_lost_local {G : Digraph n} {D : Fin n → Fin n → Prop} {u w : Fin n} (p : G.Reaches u w) :
    (G.delAll D).Reaches u w ∨ ∃ x y, D x y ∧ G.Edge x y ∧ G.ReachesRefl u x ∧ G.ReachesRefl y w := by
  induction p with
  | @edge b e =>
    by_cases hd : D u b
    · exact Or.inr ⟨u, b, hd, e, Digraph.ReachesRefl.refl G _, Digraph.ReachesRefl.refl G _⟩
    · exact Or.inl (Digraph.Reaches.edge ⟨e, hd⟩)
  | @tail y z hp e ih =>
    by_cases hd : D y z
    · exact Or.inr ⟨y, z, hd, e, Or.inr hp, Digraph.ReachesRefl.refl G _⟩
    · rcases ih with h | ⟨x, y', hxy, hex, hux, hy'y⟩
      · exact Or.inl (h.tail ⟨e, hd⟩)
      · exact Or.inr ⟨x, y', hxy, hex, hux, Or.inr (hy'y.tail e)⟩

/-! ### Filtering -/

/-- The deletions that remain after filtering: the edges whose source no longer reaches the target in the graph after the
whole batch. -/
@[expose] def keptDel (G : Digraph n) (D : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun x y => D x y ∧ ¬ (G.delAll D).Reaches x y

/-- **APB-4.** Filtering with the check made in the graph after the batch is sound: deleting only the unfiltered edges leaves
exactly the same reachability (hence SCCs). -/
theorem batchDelete_filter_sound_post_batch (G : Digraph n) (D : Fin n → Fin n → Prop) {u w : Fin n} :
    (G.delAll (keptDel G D)).Reaches u w ↔ (G.delAll D).Reaches u w := by
  apply BatchInsert.reaches_iff_of_edges
  · intro x y e
    by_cases hd : D x y
    · have : (G.delAll D).Reaches x y := by
        apply Classical.byContradiction
        intro hr
        exact e.2 ⟨hd, hr⟩
      exact this
    · exact Digraph.Reaches.edge ⟨e.1, hd⟩
  · intro x y e
    exact Digraph.Reaches.edge ⟨e.1, fun h => e.2 h.1⟩

theorem batchDelete_filter_sound_sameSCC (G : Digraph n) (D : Fin n → Fin n → Prop) {u w : Fin n} :
    (G.delAll (keptDel G D)).SameSCC u w ↔ (G.delAll D).SameSCC u w := by
  unfold Digraph.SameSCC
  rw [batchDelete_filter_sound_post_batch, batchDelete_filter_sound_post_batch]

/-- The five edges of the counterexample: `a = 0`, `b = 1`, `c = 2`. -/
@[expose] def gm : Fin 3 → Fin 3 → Bool := fun x y => [(0, 1), (2, 1), (0, 2), (2, 0), (1, 0)].contains (x.val, y.val)

@[expose] def Gx : Digraph 3 := RefuteEx.ofM gm

abbrev D1 : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1
abbrev D2 : Fin 3 → Fin 3 → Prop := fun x y => x = 2 ∧ y = 1
abbrev D12 : Fin 3 → Fin 3 → Prop := fun x y => D1 x y ∨ D2 x y

theorem gx_edge (x y : Fin 3) : Gx.Edge x y ↔ gm x y = true := Iff.rfl

theorem not_reach_b : ¬ (Gx.delAll D12).Reaches 0 1 := by
  have cl : ∀ y z : Fin 3, y ≠ 1 → gm y z = true → ¬ D12 y z → z ≠ 1 := by decide
  have key : ∀ u v, (Gx.delAll D12).Reaches u v → u ≠ 1 → v ≠ 1 := by
    intro u v q
    induction q with
    | edge e => exact fun hu => cl _ _ hu e.1 e.2
    | tail _ e ih => exact fun hu => cl _ _ (ih hu) e.1 e.2
  intro p
  exact key 0 1 p (by decide) rfl

/-- **E20.** Checking each deleted edge in the graph minus *that edge only* filters both edges `a -> b` and `c -> b` (the
source still reaches the target by a longer path), yet deleting both splits the SCC: `a` no longer reaches `b`. -/
theorem batchDelete_perEdge_filter_unsound :
    (Gx.delAll D1).Reaches 0 1 ∧ (Gx.delAll D2).Reaches 2 1 ∧ Gx.SameSCC 0 1 ∧ ¬ (Gx.delAll D12).SameSCC 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (Gx.delAll D1).Edge 0 2 := ⟨(gx_edge 0 2).2 (by decide), by simp [D1]⟩
    have e2 : (Gx.delAll D1).Edge 2 1 := ⟨(gx_edge 2 1).2 (by decide), by simp [D1]⟩
    exact (Digraph.Reaches.edge e1).tail e2
  · have e1 : (Gx.delAll D2).Edge 2 0 := ⟨(gx_edge 2 0).2 (by decide), by simp [D2]⟩
    have e2 : (Gx.delAll D2).Edge 0 1 := ⟨(gx_edge 0 1).2 (by decide), by simp [D2]⟩
    exact (Digraph.Reaches.edge e1).tail e2
  · exact Or.inr ⟨Digraph.Reaches.edge ((gx_edge 0 1).2 (by decide)), Digraph.Reaches.edge ((gx_edge 1 0).2 (by decide))⟩
  · rintro (h | ⟨h, _⟩)
    · exact absurd h (by decide)
    · exact not_reach_b h

/-- **E22.** Self-loop deletions cannot be filtered out of the batch: deleting the loop of the single vertex removes it from its
own reach set. -/
theorem selfloop_deletion_matters :
    let G : Digraph 1 := (Digraph.empty : Digraph 1).addAll (fun _ _ => True)
    G.Reaches 0 0 ∧ ¬ (G.delAll (fun _ _ => True)).Reaches 0 0 ∧
      (G.delAll (fun x y => True ∧ x ≠ y)).Reaches 0 0 := by
  intro G
  refine ⟨Digraph.Reaches.edge (Or.inr trivial), ?_, Digraph.Reaches.edge ⟨Or.inr trivial, fun h => h.2 rfl⟩⟩
  have key : ∀ u v, (G.delAll (fun _ _ => True)).Reaches u v → False := by
    intro u v p
    induction p with
    | edge e => exact e.2 trivial
    | tail _ e _ => exact e.2 trivial
  exact fun p => key _ _ p

/-! ### Intermixed batches: netting (one edge at a time) -/

/-- Replay the operations on one edge: `true` is an addition, `false` a deletion. -/
@[expose] def runEdge : Bool → List Bool → Bool
  | s, [] => s
  | _, o :: os => runEdge o os

/-- Validity: every operation changes the edge set (it adds an absent or deletes a present edge). -/
@[expose] def validRun : Bool → List Bool → Prop
  | _, [] => True
  | s, o :: os => o ≠ s ∧ validRun o os

@[expose] def b2i (b : Bool) : Int := if b then 1 else 0

theorem netting_count : ∀ (ops : List Bool) (s : Bool), validRun s ops →
    b2i (runEdge s ops) = b2i s + ops.count true - ops.count false := by
  intro ops
  induction ops with
  | nil => intro s _; simp [runEdge]
  | cons o os ih =>
    intro s hv
    have h := ih o hv.2
    have hne := hv.1
    simp only [runEdge, List.count_cons]
    rw [h]
    cases s <;> cases o <;> simp_all [b2i] <;> omega

/-- **APB-13.** For a valid operation sequence the final state of an edge depends only on the number of additions minus the
number of deletions, so cancelling an addition against a deletion of the same edge does not change the result. -/
theorem batch_netting_valid {ops ops' : List Bool} {s : Bool} (h : validRun s ops) (h' : validRun s ops')
    (hc : ops.count true + ops'.count false = ops'.count true + ops.count false) :
    runEdge s ops = runEdge s ops' := by
  have a := netting_count ops s h
  have b := netting_count ops' s h'
  have : b2i (runEdge s ops) = b2i (runEdge s ops') := by omega
  revert this
  cases runEdge s ops <;> cases runEdge s ops' <;> simp [b2i]

/-- **E21.** Without validity the netting is wrong: deleting and then adding the absent edge cancels to nothing, but the edge
is present at the end. -/
theorem batch_netting_invalid_counterexample :
    ¬ validRun false [false, true] ∧ runEdge false [false, true] = true ∧ runEdge false [] = false ∧
      [false, true].count true = [false, true].count false :=
  ⟨by simp [validRun], rfl, rfl, by decide⟩

end BatchDelete

end

end SccReach.Appendix
