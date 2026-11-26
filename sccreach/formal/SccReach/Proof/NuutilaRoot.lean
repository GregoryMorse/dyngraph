module

public import SccReach.Proof.NuutilaMerge

/-! X03: when `lowlink[v] == v` at the end of the loop of `v`, the vertices of `s` from the top down to `v` are exactly the
strongly connected component of `v` (Tarjan's root criterion), and the exits of the component lead to finished components. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- Stack vertices from the top down to `v`. -/
@[expose] def InA (st : NSt n) (v x : Fin n) : Prop := x ∈ st.s ∧ st.idx v ≤ st.idx x

/-- Finished vertices only lead to finished vertices. -/
theorem fin_reach {P : Prob n} {st : NSt n} (g : GInv P st) {a b : Fin n} (ha : st.cr a ≠ none)
    (p : P.gr.ReachesRefl a b) : st.cr b ≠ none := by
  rcases p with rfl | p
  · exact ha
  · induction p with
    | edge e => exact g.fin_closed _ _ ha e
    | tail _ e ih => exact g.fin_closed _ _ ih e

section root

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v)

include h hlow

/-- The component has no edge to the stack below `v`. -/
theorem root_closed {x w : Fin n} (hx : InA st v x) (he : P.gr.Edge x w) :
    st.dsc w = true ∧ (st.cr w ≠ none ∨ InA st v w) := by
  have hp : x = v → w ∈ P.adj v := fun e => by rw [← e]; exact he.2.2
  have hd := h.succ_dsc hx.1 hx.2 he hp
  refine ⟨hd, ?_⟩
  cases hc : st.cr w with
  | some y => exact Or.inl (by simp)
  | none =>
    right
    have hws : w ∈ st.s := (h.g.s_mem w).2 ⟨hd, hc⟩
    have hb := h.lowb x hx.1 hx.2 w he hp hws
    rw [hlow] at hb
    exact ⟨hws, hb⟩

theorem root_reach_closed {x z : Fin n} (hx : InA st v x) (p : P.gr.ReachesRefl x z) (hz : st.cr z = none) :
    InA st v z := by
  rcases p with rfl | p
  · exact hx
  · induction p with
    | @edge y e =>
      rcases (root_closed h hlow hx e).2 with h1 | h1
      · exact absurd hz h1
      · exact h1
    | @tail y y' _ e ih =>
      have hy : st.cr y = none := by
        cases hc : st.cr y with
        | none => rfl
        | some a => exact absurd hz (h.g.fin_closed y y' (by rw [hc]; simp) e)
      have hy' := ih hy
      rcases (root_closed h hlow hy' e).2 with h1 | h1
      · exact absurd hz h1
      · exact h1

theorem root_back {x : Fin n} (hx : InA st v x) : P.gr.ReachesRefl x v := by
  have key : ∀ k, ∀ x, InA st v x → st.idx x = k → P.gr.ReachesRefl x v := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro x hx hk
      by_cases e : x = v
      · rw [e]; exact Digraph.ReachesRefl.refl _ _
      · rcases h.nonroot x hx.1 hx.2 with e' | hne
        · exact absurd e' e
        · have hlm := h.g.low_mem x hx.1
          have hli := h.g.low_idx x hx.1
          have hlr := h.g.low_reach x hx.1
          have hxd := ((h.g.s_mem x).1 hx.1).1
          have hld := ((h.g.s_mem _).1 hlm).1
          have hlt : st.idx (st.low x) < st.idx x := by
            rcases Nat.lt_or_eq_of_le hli with h1 | h1
            · exact h1
            · exact absurd (h.g.idx_inj _ _ hld hxd h1) hne
          have hy : InA st v (st.low x) :=
            root_reach_closed h hlow hx hlr (((h.g.s_mem _).1 hlm).2)
          exact Digraph.ReachesRefl.trans hlr (ih _ (hk ▸ hlt) _ hy rfl)
  exact key _ x hx rfl

theorem root_scc {x : Fin n} (hx : InA st v x) : P.gr.SameSCC v x :=
  (Digraph.sameSCC_iff_mutualRefl _ _ _).2 ⟨h.desc x hx.1 hx.2, root_back h hlow hx⟩

theorem root_maximal {y : Fin n} (hs : P.gr.SameSCC v y) : InA st v y := by
  have hm := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 hs
  have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
  have hy : st.cr y = none := by
    cases hc : st.cr y with
    | none => rfl
    | some a =>
      exact absurd hcv (fin_reach h.g (by rw [hc]; simp) hm.2)
  exact root_reach_closed h hlow ⟨h.v_s, Nat.le_refl _⟩ hm.1 hy

theorem root_exit {t : Fin n} (p : P.gr.Reaches v t) (ht : ¬ InA st v t) :
    ∃ x w, InA st v x ∧ ¬ InA st v w ∧ P.gr.Edge x w ∧ P.gr.ReachesRefl w t := by
  induction p with
  | @edge y e => exact ⟨v, y, ⟨h.v_s, Nat.le_refl _⟩, ht, e, Digraph.ReachesRefl.refl _ _⟩
  | @tail y z _ e ih =>
    by_cases hy : InA st v y
    · exact ⟨y, z, hy, ht, e, Digraph.ReachesRefl.refl _ _⟩
    · obtain ⟨x, w, hx, hw, hxw, hr⟩ := ih hy
      exact ⟨x, w, hx, hw, hxw, Digraph.ReachesRefl.trans hr (Or.inr (Digraph.Reaches.edge e))⟩

end root

end Nuutila

end

end SccReach
