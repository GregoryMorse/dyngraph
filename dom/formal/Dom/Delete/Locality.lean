module

public import Dom.Basic.Dominance

/-! Deletion locality (round D06, part 1).

Delete the edge `(x, y)` from `G`; `z` dominates `y` (`z ≠ y`, in practice `z = idom y`) and `y` is still
reachable in `G' = G.del x y`.  Then reachability is unchanged, dominance only grows
(`dom_del_mono`), and for every vertex `v` *not strictly dominated by `z`* the dominators are exactly
the old ones (`dom_del_loc`): the effect of the deletion stays inside the subtree of `z`. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z d v : Fin n} {S : Fin n → Prop} {u : Fin n} {k k1 k2 : Nat}

/-- A walk in `G` is a walk of `G.del a b`, or it splits into a `G`-walk ending with the removed edge at `b`
and a `G.del a b`-walk from `b`. -/
theorem PthL.del_walk (a b : Fin n) (p : PthL G S u v k) :
    PthL (G.del a b) S u v k ∨
      ∃ k1 k2, k = k1 + k2 ∧ PthL G S u b k1 ∧ PthL (G.del a b) S b v k2 := by
  induction p with
  | refl s => exact Or.inl (PthL.refl s)
  | step p e s ih =>
    rename_i v0 w0 k0
    by_cases h : v0 = a ∧ w0 = b
    · obtain ⟨_, rfl⟩ := h
      exact Or.inr ⟨k0 + 1, 0, rfl, PthL.step p e s, PthL.refl s⟩
    · have e' : (G.del a b) v0 w0 := (Graph.del_edge G a b v0 w0).mpr ⟨e, h⟩
      rcases ih with ih | ⟨k1, k2, hk, p1, p2⟩
      · exact Or.inl (PthL.step ih e' s)
      · exact Or.inr ⟨k1, k2 + 1, by omega, p1, PthL.step p2 e' s⟩

theorem reach_del (hy : Reach (G.del x y) r y) (h : Reach G r v) : Reach (G.del x y) r v := by
  obtain ⟨k, p⟩ := h
  rcases p.del_walk x y with q | ⟨k1, k2, _, _, q2⟩
  · exact ⟨k, q⟩
  · obtain ⟨k0, p0⟩ := hy
    exact ⟨_, p0.append q2⟩

/-- Deleting an edge only adds dominators (to the vertices that stay reachable). -/
theorem dom_del_mono (h : Dom G r d v) (hr : Reach (G.del x y) r v) : Dom (G.del x y) r d v :=
  ⟨hr, fun ⟨k, p⟩ => h.2 ⟨k, p.graph_mono (fun _ _ e => e.1)⟩⟩

/-- A walk avoiding `d` to `z` can be rerouted to avoid the deleted edge (`z` dominates `y ≠ z`: every
walk through the edge already passed `z` earlier). -/
theorem av_del_z (hz : Dom G r z y) (hne : z ≠ y) :
    ∀ k, PthL G (fun t => t ≠ d) r z k → AvReach (G.del x y) r d z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p
    rcases p.del_walk x y with q | ⟨k1, k2, hk, p1, _⟩
    · exact ⟨k, q⟩
    · rcases p1.avoid_or_split z with q | ⟨j1, j2, hj, q1, q2⟩
      · exact absurd ⟨_, q.mono fun _ h => h.2⟩ hz.2
      · have hj2 : 0 < j2 := by
          rcases Nat.eq_zero_or_pos j2 with h0 | h0
          · subst h0; exact absurd q2.zero hne
          · exact h0
        exact ih j1 (by omega) q1

/-- **Deletion locality.**  For a vertex `v` that is not strictly below `z`, the dominators after the
deletion are exactly the old ones. -/
theorem dom_del_loc (hz : Dom G r z y) (hne : z ≠ y) (hy' : Reach (G.del x y) r y)
    (hv : ¬ (Dom G r z v ∧ v ≠ z)) (hr : Reach G r v) :
    Dom (G.del x y) r d v ↔ Dom G r d v := by
  constructor
  · intro h'
    refine ⟨hr, fun ⟨k, p⟩ => ?_⟩
    by_cases hvz : v = z
    · subst hvz
      exact h'.2 (av_del_z hz hne k p)
    · rcases p.del_walk x y with q | ⟨k1, k2, _, p1, s⟩
      · exact h'.2 ⟨k, q⟩
      · have hdy' : Dom (G.del x y) r d y := by
          refine ⟨hy', fun ⟨j, t⟩ => h'.2 ⟨_, t.append s⟩⟩
        have hzy' : Dom (G.del x y) r z y := dom_del_mono hz hy'
        rcases dom_total hdy' hzy' with hdz | hzd
        · have hdzG : Dom G r d z :=
            ⟨hz.reach_left, fun ⟨j, t⟩ => hdz.2 (av_del_z hz hne j t)⟩
          exact (dom_trans hdzG hz).2 ⟨k1, p1⟩
        · have hnz : ¬ Dom G r z v := fun h => hv ⟨h, hvz⟩
          have av : AvReach G r z v := Classical.byContradiction fun h => hnz ⟨hr, h⟩
          obtain ⟨kq, q⟩ := av
          have q' : PthL (G.del x y) (fun t => t ≠ z) r v kq := by
            rcases q.del_walk x y with q' | ⟨j1, j2, _, q1, _⟩
            · exact q'
            · exact absurd ⟨_, q1⟩ hz.2
          rcases q'.avoid_or_split d with a | ⟨j1, j2, _, c1, _⟩
          · exact h'.2 ⟨_, a.mono fun _ h => h.2⟩
          · exact hzd.2 ⟨_, c1⟩
  · exact fun h => dom_del_mono h (reach_del hy' hr)

end

end Dom
