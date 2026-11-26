module

public import SccReach.Proof.NuutilaStep

/-! X03: the loop invariant under the skipped successors and under the edges to already indexed successors. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem cov_lowUpd {st : NSt n} {v w : Fin n} {h : Nat} {t : Fin n} :
    cov (lowUpd v w st) h t ↔ cov st h t := by
  simp [cov, Tset, seg]

theorem Tset_push (st : NSt n) (y e t : Fin n) : Tset { st with sc := y :: st.sc } e t ↔ Tset st e t := Iff.rfl

theorem cov_push_mono {st : NSt n} {y : Fin n} {h : Nat} (hh : h ≤ st.sc.length) {t : Fin n}
    (c : cov st h t) : cov { st with sc := y :: st.sc } h t := by
  obtain ⟨e, he, ht⟩ := c
  refine ⟨e, ?_, ht⟩
  show e ∈ seg (y :: st.sc) h
  rw [seg_cons y hh]
  exact List.mem_cons_of_mem _ he

theorem cov_push_new {st : NSt n} {y : Fin n} {h : Nat} (hh : h ≤ st.sc.length) {t : Fin n}
    (ht : Tset st y t) : cov { st with sc := y :: st.sc } h t := by
  refine ⟨y, ?_, ht⟩
  show y ∈ seg (y :: st.sc) h
  rw [seg_cons y hh]
  exact List.mem_cons_self

theorem LInv.ht_le {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) : st.ht v ≤ st.sc.length := by
  obtain ⟨Y, e⟩ := h.ext.sc_ext
  rw [h.ht_v, e, List.length_append]
  omega

theorem LInv.edge_v {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} (hS : P.inS w = true) (hw : w ∈ P.adj v) : P.gr.Edge v w :=
  ⟨h.g.dsc_inS v h.v_dsc, hS, hw⟩

/-- A successor outside `subg` is skipped. -/
theorem LInv.skip {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} (hS : P.inS w = false) : LInv P st0 v (pre ++ [w]) st := by
  have key : ∀ w', P.gr.Edge v w' → w' ∈ pre ++ [w] → w' ∈ pre := by
    intro w' he hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hm
    · have : w' = w := by simpa using hm
      subst this
      rw [he.2.1] at hS
      exact absurd hS (by simp)
  exact
  { g0 := h.g0, g := h.g, ext := h.ext, v_new := h.v_new, v_dsc := h.v_dsc, v_s := h.v_s, idx_v := h.idx_v, ht_v := h.ht_v
    complete := h.complete, desc := h.desc
    lowb := fun x hx hle w' he hp hws => h.lowb x hx hle w' he (fun hxv => by
      subst hxv; exact key w' he (hp rfl)) hws
    nonroot := h.nonroot
    covx := fun x hx hle w' he hp y hy t ht => h.covx x hx hle w' he (fun hxv => by
      subst hxv; exact key w' he (hp rfl)) y hy t ht
    fi := h.fi, snd := h.snd
    pre_dsc := fun w' hw' he => by
      rcases List.mem_append.1 hw' with hm | hm
      · exact h.pre_dsc w' hm he
      · have : w' = w := by simpa using hm
        subst this
        rw [he.2.1] at hS
        exact absurd hS (by simp) }

end Nuutila

end

end SccReach
