module

public import Dom.Replay.Calls

/-! The detach replay, assembled (round D06, obligation 2, final part).

* `Detach.idom_cut`, `Detach.jedge_cut` -- after the replay (and for any removed set `Q` that covers the
  targets), the immediate dominators and the J-edges of the replayed graph `G − R × Q` agree, on the vertices
  outside the subtree `R`, with those of the graph after the deletion;
* `replay_total` -- **the detach replay is total and correct**: the calls on all vertices (the targets are among
  them, the others are skipped or harmless extra calls) can be performed, they remove every edge from `R` to a
  non-root vertex outside `R`, and the resulting tree and J-edges on `V ∖ R` are exactly those of `G − (x, y)`.
  Each call is a decremental update (`Dec.Ctx.ofRem`), so the bounds of `SGL-ORIG`, `SGL-MON` and `SGL-TREE-MEET`
  hold per call (`Dec.ctx_orig_dec`, `Dec.ctx_mon_dec`, `Dec.ctx_tree_dec`, `Dec.ctx_orig_cost`, ...). -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y : Fin n}

namespace Detach

variable (D : Detach G r x y)
include D

/-- The immediate dominators outside `R` agree. -/
theorem idom_cut {Q : Fin n → Prop} (hQ : ∀ t, Q t → ¬ Dom G r y t)
    (hcov : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t) {v : Fin n}
    (hv : Reach G r v) (hvR : ¬ Dom G r y v) (q : Fin n) :
    IDom (rmG G (Dom G r y) Q) r q v ↔ IDom (G.del x y) r q v := by
  have hdom := D.final_cut hQ hcov hv hvR
  -- a dominator of `v` after the deletion lies outside `R`
  have hq : ∀ {q : Fin n}, Dom (G.del x y) r q v → Reach G r q ∧ ¬ Dom G r y q := by
    intro q h
    obtain ⟨k, p⟩ := h.reach_left
    have hqG : Reach G r q := ⟨k, p.graph_mono fun _ _ e => e.1⟩
    exact ⟨hqG, (D.reach_g'_iff hqG).mp h.reach_left⟩
  constructor
  · rintro ⟨hne, hd, hall⟩
    have hd' := (hdom q).mp hd
    obtain ⟨hqG, hqR⟩ := hq hd'
    refine ⟨hne, hd', fun e he hev => ?_⟩
    exact (D.final_cut hQ hcov hqG hqR e).mp (hall e he ((hdom e).mpr hev))
  · rintro ⟨hne, hd, hall⟩
    obtain ⟨hqG, hqR⟩ := hq hd
    refine ⟨hne, (hdom q).mpr hd, fun e he hev => ?_⟩
    exact (D.final_cut hQ hcov hqG hqR e).mpr (hall e he ((hdom e).mp hev))

/-- The J-edges into a vertex outside `R` agree. -/
theorem jedge_cut {Q : Fin n → Prop} (hQ : ∀ t, Q t → ¬ Dom G r y t)
    (hcov : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t) {v : Fin n}
    (hv : Reach G r v) (hvR : ¬ Dom G r y v) (hvr : v ≠ r) (p : Fin n) :
    JEdge (rmG G (Dom G r y) Q) r p v ↔ JEdge (G.del x y) r p v := by
  by_cases hpR : Dom G r y p
  · have h1 : ¬ JEdge (rmG G (Dom G r y) Q) r p v := fun h =>
      h.1.2 ⟨hpR, hcov p v h.1.1 hpR hvR hvr⟩
    have h2 : ¬ JEdge (G.del x y) r p v := by
      intro h
      obtain ⟨k, pp⟩ := h.2.1
      have hpG : Reach G r p := ⟨k, pp.graph_mono fun _ _ e => e.1⟩
      exact ((D.reach_g'_iff hpG).mp h.2.1) hpR
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · have hvy : ¬ (p = x ∧ v = y) := fun h => hvR (by rw [h.2]; exact dom_self D.reach_y)
    have hedge : rmG G (Dom G r y) Q p v ↔ (G.del x y) p v :=
      ⟨fun e => ⟨e.1, hvy⟩, fun e => rmG_src e.1 hpR⟩
    unfold JEdge
    rw [hedge, D.idom_cut hQ hcov hv hvR p]
    constructor
    · rintro ⟨e, hr, hni⟩
      refine ⟨e, ?_, hni⟩
      have hrG := (D.reach_rm hQ).mp hr
      exact (D.reach_g'_iff hrG).mpr hpR
    · rintro ⟨e, hr, hni⟩
      obtain ⟨k, pp⟩ := hr
      exact ⟨e, (D.reach_rm hQ).mpr ⟨k, pp.graph_mono fun _ _ e => e.1⟩, hni⟩

end Detach

/-- **The detach replay is total and correct.** -/
theorem replay_total (D : Detach G r x y) :
    ∃ (bs : List (Fin n)) (Q : Fin n → Prop), Replay D (fun _ => False) bs Q ∧
      (∀ t, Q t → ¬ Dom G r y t) ∧
      (∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t) ∧
      ∀ v, Reach G r v → ¬ Dom G r y v →
        (∀ d, Dom (rmG G (Dom G r y) Q) r d v ↔ Dom (G.del x y) r d v) ∧
        (∀ q, IDom (rmG G (Dom G r y) Q) r q v ↔ IDom (G.del x y) r q v) ∧
        (v ≠ r → ∀ p, JEdge (rmG G (Dom G r y) Q) r p v ↔ JEdge (G.del x y) r p v) := by
  obtain ⟨Q, h⟩ := replay_exists D (List.finRange n) (fun _ => False) (fun _ h => h.elim)
  have hQ := h.nR (fun _ h => h.elim)
  have hcov : ∀ s t, G s t → Dom G r y s → ¬ Dom G r y t → t ≠ r → Q t := fun s t e hs ht htr =>
    h.cover.2 t (List.mem_finRange t) (Reach.of_edge hs.reach e) ht htr
  exact ⟨_, Q, h, hQ, hcov, fun v hv hvR =>
    ⟨D.final_cut hQ hcov hv hvR, D.idom_cut hQ hcov hv hvR, fun hvr => D.jedge_cut hQ hcov hv hvR hvr⟩⟩

end

end Dom
