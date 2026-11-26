module

public import Dom.Inc.Idf

/-! The DJ-graph form of the dominance frontier (round D03).

* `JEdge G r p w` -- a reachable edge that is not a tree edge (`jsucc` of the algorithms).
* `Sub (IDom G r) a t` -- `t` is below `a` through immediate-dominator edges (the tree reachability that
  `compute_idf` follows); `sub_iff_dom` shows it is exactly `Dom G r a t`.
* `dfj_iff_dfr` -- `w ∈ DF(a)` iff some J-edge `(t, w)` leaves the subtree of `a` with `level w ≤ level a`.
  This is the test used by `compute_idf`.

`Sub` is defined generically in `PiggyBank`; here we only need it for the dominator tree. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r a w t p d y : Fin n}

/-- Descendant-or-self closure of a child relation. -/
inductive Sub (Ch : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | refl (a : Fin n) : Sub Ch a a
  | step {a b c : Fin n} : Sub Ch a b → Ch b c → Sub Ch a c

/-- A J-edge: a reachable edge that is not an immediate-dominator edge. -/
@[expose] def JEdge (G : Graph n) (r p w : Fin n) : Prop := G p w ∧ Reach G r p ∧ ¬ IDom G r p w

/-- A vertex below `a` through tree edges is dominated by `a` (given `a` reachable). -/
theorem dom_of_sub (hr : Reach G r a) (h : Sub (IDom G r) a t) : Dom G r a t := by
  induction h with
  | refl => exact dom_self hr
  | step _ e ih => exact dom_trans ih e.2.1

/-- Every dominated vertex is below its dominator through tree edges. -/
theorem sub_of_dom (h : Dom G r a t) : Sub (IDom G r) a t := by
  have main : ∀ m, ∀ t, sdomCnt G r t = m → Dom G r a t → Sub (IDom G r) a t := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t hm hat
      by_cases e : a = t
      · subst e; exact Sub.refl _
      · have htr : t ≠ r := by
          intro h0
          subst h0
          exact e (eq_of_dom_root hat)
        obtain ⟨d, hd⟩ := idom_exists hat.reach htr
        have had : Dom G r a d := hd.2.2 a e hat
        have := sdomCnt_idom hd
        exact Sub.step (ih (sdomCnt G r d) (by omega) d rfl had) hd
  exact main _ t rfl h

theorem sub_iff_dom (hr : Reach G r a) : Sub (IDom G r) a t ↔ Dom G r a t :=
  ⟨dom_of_sub hr, sub_of_dom⟩

/-- Algorithmic frontier test: a J-edge into `w` leaves the subtree of `a`, and `w` is not deeper. -/
@[expose] def DFj (G : Graph n) (r a w : Fin n) : Prop :=
  ∃ t, JEdge G r t w ∧ Dom G r a t ∧ sdomCnt G r w ≤ sdomCnt G r a

theorem dfj_iff_dfr : DFj G r a w ↔ DFr G r a w := by
  constructor
  · rintro ⟨t, ⟨e, hr, _⟩, hat, hle⟩
    refine ⟨t, e, hr, hat, fun ⟨h1, h2⟩ => ?_⟩
    have := sdomCnt_lt h1 h2
    omega
  · intro h
    obtain ⟨p, ep, hp, hap, hn⟩ := h
    refine ⟨p, ⟨ep, hp, fun hi => ?_⟩, hap, level_le_df ⟨p, ep, hp, hap, hn⟩⟩
    have haw : Dom G r a w := dom_trans hap hi.2.1
    have : a = w := Classical.byContradiction fun hne => hn ⟨haw, hne⟩
    subst this
    exact hi.1 (dom_antisymm hi.2.1 hap)

end

end Dom
