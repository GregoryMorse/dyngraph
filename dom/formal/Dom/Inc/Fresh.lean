module

public import Dom.Inc.Update

/-! Insertion of an edge into a *fresh* vertex (round D05, part 4): the discovery branch of
`inc_dom_sreedhar_gao_lee`.

When `y` is not yet in the dominator tree, the algorithm discovers every vertex that becomes reachable by
a DFS from `y`: each newly found vertex `v` is added as a tree child of its discoverer `u`, with an empty
`jsucc`, **while all its outgoing edges are withheld**; the withheld edges (those to old vertices or to
vertices already discovered) are inserted afterwards, one by one, with `do_inc_dom_sreedhar_gao_lee`
(both endpoints are then in the tree, so `inc_correct` applies to each).

This file proves the correctness of one discovery step.  `H` is the current graph with `v` unreachable
and without outgoing edges (`hs`); then `H.ins u v` (`u` reachable) has

* the same dominators for every vertex other than `v`,
* `Dom d v ↔ d = v ∨ Dom d u`, i.e. `idom v = u`,
* the same J-edge relation (the new tree edge is not a J-edge).

Together with `inc_correct` (and `inc_dead` for edges out of vertices that stay unreachable) this covers
every operation the incremental algorithm performs. -/

namespace Dom

public section

variable {n : Nat} {H : Graph n} {r u v w d c p : Fin n} {k : Nat} {S : Fin n → Prop}

/-- A sink has no non-trivial walks out of it. -/
theorem walk_sink (hs : ∀ t, ¬ H v t) (q : PthL H S v w k) : w = v := by
  induction q with
  | refl _ => rfl
  | @step a b _ _ e _ ih =>
    subst ih
    exact absurd e (hs b)

theorem walk_fresh (hs : ∀ t, ¬ H v t) (hw : w ≠ v) (q : PthL (H.ins u v) S r w k) :
    ∃ k', PthL H S r w k' := by
  rcases q.ins_walk with h | ⟨_, k2, q2⟩
  · exact h
  · exact absurd (walk_sink hs q2) hw

theorem reach_fresh (hs : ∀ t, ¬ H v t) (hu : Reach H r u) :
    Reach (H.ins u v) r w ↔ (Reach H r w ∨ w = v) := by
  constructor
  · rintro ⟨k, q⟩
    by_cases hw : w = v
    · exact Or.inr hw
    · exact Or.inl (walk_fresh hs hw q)
  · rintro (⟨k, q⟩ | hw)
    · exact ⟨k, q.graph_mono fun _ _ e => Or.inl e⟩
    · subst hw
      obtain ⟨k, q⟩ := hu
      exact ⟨k + 1, PthL.step (q.graph_mono fun _ _ e => Or.inl e) (Or.inr ⟨rfl, rfl⟩) trivial⟩

/-- Dominators of every other vertex are unchanged. -/
theorem dom_fresh_ne (hs : ∀ t, ¬ H v t) (hw : w ≠ v) :
    Dom (H.ins u v) r d w ↔ Dom H r d w := by
  constructor
  · rintro ⟨⟨k, q⟩, hn⟩
    obtain ⟨k', q'⟩ := walk_fresh hs hw q
    exact ⟨⟨k', q'⟩, fun ⟨j, t⟩ => hn ⟨j, t.graph_mono fun _ _ e => Or.inl e⟩⟩
  · rintro ⟨⟨k, q⟩, hn⟩
    exact ⟨⟨k, q.graph_mono fun _ _ e => Or.inl e⟩, fun ⟨j, t⟩ => hn (walk_fresh hs hw t)⟩

/-- The fresh vertex is dominated by itself and by the dominators of its discoverer. -/
theorem dom_fresh_eq (hs : ∀ t, ¬ H v t) (hu : Reach H r u) (hv : ¬ Reach H r v) :
    Dom (H.ins u v) r d v ↔ (d = v ∨ Dom H r d u) := by
  have hrv : Reach (H.ins u v) r v := (reach_fresh hs hu).mpr (Or.inr rfl)
  constructor
  · intro h
    by_cases hd : d = v
    · exact Or.inl hd
    · refine Or.inr ⟨hu, fun hav => h.2 ?_⟩
      obtain ⟨k, q⟩ := hav
      exact ⟨k + 1, PthL.step (q.graph_mono fun _ _ e => Or.inl e) (Or.inr ⟨rfl, rfl⟩)
        (fun h' => hd h'.symm)⟩
  · rintro (hd | hd)
    · subst hd
      exact dom_self hrv
    · refine ⟨hrv, fun ⟨k, q⟩ => ?_⟩
      rcases q.ins_walk with ⟨k', q'⟩ | ⟨⟨k1, q1⟩, _⟩
      · exact hv ⟨k', q'.mono fun _ _ => trivial⟩
      · exact hd.2 ⟨k1, q1⟩

theorem idom_fresh_new (hs : ∀ t, ¬ H v t) (hu : Reach H r u) (hv : ¬ Reach H r v) :
    IDom (H.ins u v) r u v := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  refine ⟨huv, (dom_fresh_eq hs hu hv).mpr (Or.inr (dom_self hu)), fun e he hde => ?_⟩
  rcases (dom_fresh_eq hs hu hv).mp hde with h | h
  · exact absurd h he
  · exact (dom_fresh_ne hs huv).mpr h

theorem idom_fresh (hs : ∀ t, ¬ H v t) (hu : Reach H r u) (hv : ¬ Reach H r v) :
    IDom (H.ins u v) r c w ↔ ((w = v ∧ c = u) ∨ (w ≠ v ∧ IDom H r c w)) := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  by_cases hw : w = v
  · subst hw
    constructor
    · intro h
      exact Or.inl ⟨rfl, idom_unique h (idom_fresh_new hs hu hv)⟩
    · rintro (⟨_, hc⟩ | ⟨hne, _⟩)
      · subst hc; exact idom_fresh_new hs hu hv
      · exact absurd rfl hne
  · constructor
    · intro h
      right
      refine ⟨hw, h.1, (dom_fresh_ne hs hw).mp h.2.1, fun e he hde => ?_⟩
      have hcv : c ≠ v := fun hc => hv (hc ▸ ((dom_fresh_ne hs hw).mp h.2.1).reach_left)
      exact (dom_fresh_ne hs hcv).mp (h.2.2 e he ((dom_fresh_ne hs hw).mpr hde))
    · rintro (⟨hw', _⟩ | ⟨_, h⟩)
      · exact absurd hw' hw
      · have hcv : c ≠ v := fun hc => hv (hc ▸ h.2.1.reach_left)
        refine ⟨h.1, (dom_fresh_ne hs hw).mpr h.2.1, fun e he hde => ?_⟩
        exact (dom_fresh_ne hs hcv).mpr (h.2.2 e he ((dom_fresh_ne hs hw).mp hde))

/-- **A discovery step is correct.**  The tree gains the edge `(u, v)`; the J-edge relation is unchanged. -/
theorem jedge_fresh (hs : ∀ t, ¬ H v t) (hu : Reach H r u) (hv : ¬ Reach H r v) :
    JEdge (H.ins u v) r p w ↔ JEdge H r p w := by
  constructor
  · rintro ⟨e, hp, hn⟩
    rcases e with e | ⟨hpu, hwv⟩
    · rcases (reach_fresh hs hu).mp hp with hp0 | hpv
      · have hwv : w ≠ v := fun h => hv (h ▸ hp0.of_edge e)
        exact ⟨e, hp0, fun hi => hn ((idom_fresh hs hu hv).mpr (Or.inr ⟨hwv, hi⟩))⟩
      · subst hpv
        exact absurd e (hs w)
    · subst hpu; subst hwv
      exact absurd (idom_fresh_new hs hu hv) hn
  · rintro ⟨e, hp, hn⟩
    have hwv : w ≠ v := fun h => hv (h ▸ hp.of_edge e)
    refine ⟨Or.inl e, (reach_fresh hs hu).mpr (Or.inl hp), fun hi => ?_⟩
    rcases (idom_fresh hs hu hv).mp hi with ⟨h, _⟩ | ⟨_, hi'⟩
    · exact hwv h
    · exact hn hi'

end

end Dom
