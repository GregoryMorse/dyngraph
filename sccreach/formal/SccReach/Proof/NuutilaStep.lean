module

public import SccReach.Proof.NuutilaExt

/-! X03: `GInv` under `lowUpd` and pushes to `sc`; the loop invariant at the entry of a call. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem GInv.of_lowUpd {P : Prob n} {st : NSt n} (h : GInv P st) (v w : Fin n) (hv : v ∈ st.s) (hw : w ∈ st.s)
    (he : P.gr.ReachesRefl v w) : GInv P (lowUpd v w st) := by
  by_cases c : st.idx (st.low w) < st.idx (st.low v)
  · have hs : lowUpd v w st = { st with low := upd st.low v (st.low w) } := by
      unfold lowUpd; rw [if_pos c]
    rw [hs]
    exact
    { done_false := h.done_false
      dsc_inS := h.dsc_inS
      idx_lt := h.idx_lt
      idx_inj := h.idx_inj
      s_nodup := h.s_nodup
      s_sorted := h.s_sorted
      s_mem := h.s_mem
      low_mem := fun u hu => by
        by_cases e : u = v
        · subst e; show upd st.low u (st.low w) u ∈ st.s
          rw [upd_same]; exact h.low_mem w hw
        · show upd st.low v (st.low w) u ∈ st.s
          rw [upd_ne _ _ e]; exact h.low_mem u hu
      low_idx := fun u hu => by
        by_cases e : u = v
        · subst e; show st.idx (upd st.low u (st.low w) u) ≤ st.idx u
          rw [upd_same]; exact Nat.le_trans (Nat.le_of_lt c) (h.low_idx u hu)
        · show st.idx (upd st.low v (st.low w) u) ≤ st.idx u
          rw [upd_ne _ _ e]; exact h.low_idx u hu
      low_reach := fun u hu => by
        by_cases e : u = v
        · subst e; show P.gr.ReachesRefl u (upd st.low u (st.low w) u)
          rw [upd_same]; exact he.trans (h.low_reach w hw)
        · show P.gr.ReachesRefl u (upd st.low v (st.low w) u)
          rw [upd_ne _ _ e]; exact h.low_reach u hu
      cr_dsc := h.cr_dsc
      cr_root := h.cr_root
      rt_cr := h.rt_cr
      cr_scc := h.cr_scc
      comp_eq := h.comp_eq
      rch_eq := h.rch_eq
      fin_closed := h.fin_closed
      sc_rt := h.sc_rt }
  · have hs : lowUpd v w st = st := by unfold lowUpd; rw [if_neg c]
    rw [hs]; exact h

theorem GInv.of_push {P : Prob n} {st : NSt n} (h : GInv P st) (y : Fin n) (hy : st.rt y = true) :
    GInv P { st with sc := y :: st.sc } :=
  { done_false := h.done_false
    dsc_inS := h.dsc_inS
    idx_lt := h.idx_lt
    idx_inj := h.idx_inj
    s_nodup := h.s_nodup
    s_sorted := h.s_sorted
    s_mem := h.s_mem
    low_mem := h.low_mem
    low_idx := h.low_idx
    low_reach := h.low_reach
    cr_dsc := h.cr_dsc
    cr_root := h.cr_root
    rt_cr := h.rt_cr
    cr_scc := h.cr_scc
    comp_eq := h.comp_eq
    rch_eq := h.rch_eq
    fin_closed := h.fin_closed
    sc_rt := fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact hy
      · exact h.sc_rt e he }

/-- Everything discovered before `v` has a smaller index than `v`'s. -/
theorem discover_idx_le {P : Prob n} {st : NSt n} (h : GInv P st) {v u : Fin n} (hv : st.dsc v = false)
    (hu : (discover v st).dsc u = true) : (discover v st).idx u ≤ st.cnt := by
  by_cases e : u = v
  · subst e; simp
  · simp [upd, e] at hu ⊢
    exact Nat.le_of_lt (h.idx_lt u hu)

/-- The loop invariant holds at the entry of the loop of a freshly discovered vertex. -/
theorem LInv.init {P : Prob n} {st0 : NSt n} (h : GInv P st0) (v : Fin n) (hv : st0.dsc v = false)
    (hS : P.inS v = true) : LInv P st0 v [] (discover v st0) where
  g0 := h
  g := h.discover v hv hS
  ext := Ext.discover v hv
  v_new := hv
  v_dsc := by simp
  v_s := by simp
  idx_v := by simp
  ht_v := by simp
  complete := by
    intro u hu hlt
    have := discover_idx_le h hv hu
    have h2 : (discover v st0).idx v = st0.cnt := by simp
    omega
  desc := by
    intro x hx hle
    have hx' : x = v ∨ x ∈ st0.s := by simpa using hx
    rcases hx' with rfl | hx'
    · exact Digraph.ReachesRefl.refl _ _
    · have hxd := ((h.s_mem x).1 hx').1
      have hne : x ≠ v := fun e => by subst e; rw [hv] at hxd; exact absurd hxd (by simp)
      have := h.idx_lt x hxd
      simp [upd, hne] at hle
      omega
  lowb := by
    intro x hx hle w _ hpre _
    have hx' : x = v ∨ x ∈ st0.s := by simpa using hx
    rcases hx' with rfl | hx'
    · exact absurd (hpre rfl) (by simp)
    · have hxd := ((h.s_mem x).1 hx').1
      have hne : x ≠ v := fun e => by subst e; rw [hv] at hxd; exact absurd hxd (by simp)
      have := h.idx_lt x hxd
      simp [upd, hne] at hle
      omega
  nonroot := by
    intro u hu hle
    have hx' : u = v ∨ u ∈ st0.s := by simpa using hu
    rcases hx' with rfl | hx'
    · exact Or.inl rfl
    · have hxd := ((h.s_mem u).1 hx').1
      have hne : u ≠ v := fun e => by subst e; rw [hv] at hxd; exact absurd hxd (by simp)
      have := h.idx_lt u hxd
      simp [upd, hne] at hle
      omega
  covx := by
    intro x hx hle w _ hpre y _ t _
    have hx' : x = v ∨ x ∈ st0.s := by simpa using hx
    rcases hx' with rfl | hx'
    · exact absurd (hpre rfl) (by simp)
    · have hxd := ((h.s_mem x).1 hx').1
      have hne : x ≠ v := fun e => by subst e; rw [hv] at hxd; exact absurd hxd (by simp)
      have := h.idx_lt x hxd
      simp [upd, hne] at hle
      omega
  fi := by
    intro w y hcr hlt
    have hd0 : st0.dsc w = true := h.cr_dsc w y hcr
    have hd : (discover v st0).dsc w = true := by
      by_cases e : w = v
      · subst e; simp
      · simp [upd, e, hd0]
    have := discover_idx_le h hv hd
    have h2 : (discover v st0).idx v = st0.cnt := by simp
    omega
  snd := by
    intro e he
    have : (discover v st0).ht v = (discover v st0).sc.length := by simp
    rw [this, seg_self] at he
    exact absurd he (by simp)
  pre_dsc := by intro w hw; exact absurd hw (by simp)

end Nuutila

end

end SccReach
