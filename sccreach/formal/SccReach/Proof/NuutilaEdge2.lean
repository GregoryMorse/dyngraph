module

public import SccReach.Proof.NuutilaEdge

/-! X03: the loop invariant under the edges to already indexed successors. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

section pushfields

variable (st : NSt n) (y : Fin n)

@[simp] theorem push_cnt : ({ st with sc := y :: st.sc } : NSt n).cnt = st.cnt := rfl
@[simp] theorem push_dsc : ({ st with sc := y :: st.sc } : NSt n).dsc = st.dsc := rfl
@[simp] theorem push_idx : ({ st with sc := y :: st.sc } : NSt n).idx = st.idx := rfl
@[simp] theorem push_low : ({ st with sc := y :: st.sc } : NSt n).low = st.low := rfl
@[simp] theorem push_ht : ({ st with sc := y :: st.sc } : NSt n).ht = st.ht := rfl
@[simp] theorem push_cr : ({ st with sc := y :: st.sc } : NSt n).cr = st.cr := rfl
@[simp] theorem push_s : ({ st with sc := y :: st.sc } : NSt n).s = st.s := rfl
@[simp] theorem push_rt : ({ st with sc := y :: st.sc } : NSt n).rt = st.rt := rfl
@[simp] theorem push_comp : ({ st with sc := y :: st.sc } : NSt n).comp = st.comp := rfl
@[simp] theorem push_rch : ({ st with sc := y :: st.sc } : NSt n).rch = st.rch := rfl
@[simp] theorem push_done : ({ st with sc := y :: st.sc } : NSt n).done = st.done := rfl
@[simp] theorem push_sc : ({ st with sc := y :: st.sc } : NSt n).sc = y :: st.sc := rfl

end pushfields

theorem Tset_lowUpd (st : NSt n) (v w e t : Fin n) : Tset (lowUpd v w st) e t ↔ Tset st e t := by
  simp [Tset]

/-- An edge to a stack vertex: the lowlink update. -/
theorem LInv.edge_none {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} (hS : P.inS w = true) (hw : w ∈ P.adj v) (hws : w ∈ st.s) :
    LInv P st0 v (pre ++ [w]) (lowUpd v w st) := by
  have he := h.edge_v hS hw
  have hlow := lowUpd_low_v v w st
  have hwle := h.g.low_idx w hws
  have hnew : st.idx ((lowUpd v w st).low v) ≤ st.idx w := Nat.le_trans hlow.2.1 hwle
  have hcr : st.cr w = none := ((h.g.s_mem w).1 hws).2
  exact
  { g0 := h.g0, g := h.g.of_lowUpd v w h.v_s hws (Or.inr (Digraph.Reaches.edge he))
    ext := h.ext.lowUpd v w h.v_new
    v_new := h.v_new
    v_dsc := by rw [lowUpd_dsc]; exact h.v_dsc
    v_s := by rw [lowUpd_s]; exact h.v_s
    idx_v := by rw [lowUpd_idx]; exact h.idx_v
    ht_v := by rw [lowUpd_ht]; exact h.ht_v
    complete := fun u hu hlt w' he' => by
      rw [lowUpd_dsc] at hu ⊢
      rw [lowUpd_idx] at hlt
      exact h.complete u hu hlt w' he'
    desc := fun x hx hle => by
      rw [lowUpd_s] at hx
      rw [lowUpd_idx] at hle
      exact h.desc x hx hle
    lowb := fun x hx hle w' he' hp hws' => by
      rw [lowUpd_s] at hx hws'
      rw [lowUpd_idx] at hle ⊢
      by_cases hc : x = v ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hc; exact hnew
      · have hp' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc
        exact Nat.le_trans hlow.1 (h.lowb x hx hle w' he' hp' hws')
    nonroot := fun u hu hle => by
      rw [lowUpd_s] at hu
      rw [lowUpd_idx] at hle
      by_cases hu' : u = v
      · exact Or.inl hu'
      · right
        rw [lowUpd_low_ne v w st hu']
        rcases h.nonroot u hu hle with e | e
        · exact absurd e hu'
        · exact e
    covx := fun x hx hle w' he' hp y hy t ht => by
      rw [lowUpd_s] at hx
      rw [lowUpd_idx] at hle
      rw [lowUpd_cr] at hy
      rw [lowUpd_ht]
      have hp' : x = v → w' ∈ pre := fun hxv => by
        rcases List.mem_append.1 (hp hxv) with hm | hm
        · exact hm
        · have : w' = w := by simpa using hm
          subst this
          rw [hcr] at hy
          exact absurd hy (by simp)
      exact cov_lowUpd.2 (h.covx x hx hle w' he' hp' y hy t ((Tset_lowUpd st v w y t).1 ht))
    fi := fun w' y hcr' hlt t ht => by
      rw [lowUpd_cr] at hcr'
      rw [lowUpd_idx] at hlt
      rw [lowUpd_ht]
      exact cov_lowUpd.2 (h.fi w' y hcr' hlt t ((Tset_lowUpd st v w y t).1 ht))
    snd := fun e he => by
      rw [lowUpd_sc, lowUpd_ht] at he
      exact h.snd e he
    pre_dsc := fun w' hw' he' => by
      rw [lowUpd_dsc]
      rcases List.mem_append.1 hw' with hm | hm
      · exact h.pre_dsc w' hm he'
      · have : w' = w := by simpa using hm
        subst this
        exact ((h.g.s_mem w').1 hws).1 }

/-- An edge to a finished component: forward edges are ignored. -/
theorem LInv.edge_fwd {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w y : Fin n} (hd : st.dsc w = true)
    (hcr : st.cr w = some y) (hfw : st.idx v < st.idx w) : LInv P st0 v (pre ++ [w]) st := by
  have hnot : w ∉ st.s := fun hm => by
    have := ((h.g.s_mem w).1 hm).2
    rw [hcr] at this; exact absurd this (by simp)
  exact
  { g0 := h.g0, g := h.g, ext := h.ext, v_new := h.v_new, v_dsc := h.v_dsc, v_s := h.v_s, idx_v := h.idx_v, ht_v := h.ht_v
    complete := h.complete, desc := h.desc
    lowb := fun x hx hle w' he' hp hws' => by
      by_cases hc : x = v ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hc; exact absurd hws' hnot
      · have hp' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc
        exact h.lowb x hx hle w' he' hp' hws'
    nonroot := h.nonroot
    covx := fun x hx hle w' he' hp y' hy t ht => by
      by_cases hc : x = v ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hc
        rw [hcr] at hy
        have := Option.some.inj hy
        subst this
        exact h.fi w' y hcr hfw t ht
      · have hp' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc
        exact h.covx x hx hle w' he' hp' y' hy t ht
    fi := h.fi, snd := h.snd
    pre_dsc := fun w' hw' he' => by
      rcases List.mem_append.1 hw' with hm | hm
      · exact h.pre_dsc w' hm he'
      · have : w' = w := by simpa using hm
        subst this; exact hd }

/-- An edge to a finished component, not a forward edge: its root is pushed on `sc`. -/
theorem LInv.edge_push {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w y : Fin n} (hS : P.inS w = true) (hw : w ∈ P.adj v) (hd : st.dsc w = true)
    (hcr : st.cr w = some y) :
    LInv P st0 v (pre ++ [w]) ({ st with sc := y :: st.sc } : NSt n) := by
  have he := h.edge_v hS hw
  have hnot : w ∉ st.s := fun hm => by
    have := ((h.g.s_mem w).1 hm).2
    rw [hcr] at this; exact absurd this (by simp)
  have hyr : st.rt y = true := h.g.cr_root w y hcr
  have hle := h.ht_le
  have hscc := (h.g.cr_scc y hyr w).1 hcr
  have hvy : P.gr.ReachesRefl v y :=
    Digraph.ReachesRefl.trans (show P.gr.ReachesRefl v w from Or.inr (Digraph.Reaches.edge he))
      ((Digraph.sameSCC_iff_mutualRefl _ _ _).1 (Digraph.sameSCC_symm hscc.2)).1
  have hTy : ∀ t, Tset st y t → cov ({ st with sc := y :: st.sc } : NSt n) (st.ht v) t :=
    fun t ht => cov_push_new hle ht
  exact
  { g0 := h.g0, g := h.g.of_push y hyr
    ext := h.ext.push y
    v_new := h.v_new, v_dsc := h.v_dsc, v_s := h.v_s, idx_v := h.idx_v, ht_v := h.ht_v
    complete := h.complete, desc := h.desc
    lowb := fun x hx hle' w' he' hp hws' => by
      by_cases hc : x = v ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hc; exact absurd hws' hnot
      · have hp' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc
        exact h.lowb x hx hle' w' he' hp' hws'
    nonroot := h.nonroot
    covx := fun x hx hle' w' he' hp y' hy t ht => by
      by_cases hc : x = v ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hc
        rw [push_cr, hcr] at hy
        have := Option.some.inj hy
        subst this
        exact hTy t ht
      · have hp' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc
        exact cov_push_mono hle (h.covx x hx hle' w' he' hp' y' hy t ht)
    fi := fun w' y' hc hlt t ht => cov_push_mono hle (h.fi w' y' hc hlt t ht)
    snd := fun e he' => by
      show P.gr.ReachesRefl v e
      have : e ∈ seg (y :: st.sc) (st.ht v) := he'
      rw [seg_cons y hle] at this
      rcases List.mem_cons.1 this with rfl | hm
      · exact hvy
      · exact h.snd e hm
    pre_dsc := fun w' hw' he' => by
      rcases List.mem_append.1 hw' with hm | hm
      · exact h.pre_dsc w' hm he'
      · have : w' = w := by simpa using hm
        subst this; exact hd }

end Nuutila

end

end SccReach
