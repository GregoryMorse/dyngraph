module

public import SccReach.Proof.NuutilaApi

/-! X03: `Ext` is a preorder preserved by the steps; the steps preserve `GInv`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem Ext.refl (st : NSt n) : Ext st st where
  cnt_le := Nat.le_refl _
  dsc_mono u hu := ⟨hu, rfl, rfl, rfl⟩
  new_idx u h1 h2 := by rw [h2] at h1; exact absurd h1 (by simp)
  s_ext := ⟨[], by simp, by simp⟩
  sc_ext := ⟨[], by simp⟩
  cr_old _ _ := rfl
  rt_old _ hy := ⟨hy, fun _ => rfl, fun _ => rfl⟩

theorem Ext.trans {a b c : NSt n} (h1 : Ext a b) (h2 : Ext b c) : Ext a c where
  cnt_le := Nat.le_trans h1.cnt_le h2.cnt_le
  dsc_mono u hu := by
    obtain ⟨d1, i1, l1, t1⟩ := h1.dsc_mono u hu
    obtain ⟨d2, i2, l2, t2⟩ := h2.dsc_mono u d1
    exact ⟨d2, i2.trans i1, l2.trans l1, t2.trans t1⟩
  new_idx u hc ha := by
    cases hb : b.dsc u with
    | true =>
      have h3 := h1.new_idx u hb ha
      have h4 := h2.dsc_mono u hb
      rw [h4.2.1]; exact h3
    | false => exact Nat.le_trans h1.cnt_le (h2.new_idx u hc hb)
  s_ext := by
    obtain ⟨X1, e1, p1⟩ := h1.s_ext
    obtain ⟨X2, e2, p2⟩ := h2.s_ext
    refine ⟨X2 ++ X1, ?_, ?_⟩
    · rw [e2, e1, List.append_assoc]
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have hb := p2 x hx
        cases ha : a.dsc x with
        | false => rfl
        | true =>
          have := (h1.dsc_mono x ha).1
          rw [hb] at this
          exact absurd this (by simp)
      · exact p1 x hx
  sc_ext := by
    obtain ⟨Y1, e1⟩ := h1.sc_ext
    obtain ⟨Y2, e2⟩ := h2.sc_ext
    exact ⟨Y2 ++ Y1, by rw [e2, e1, List.append_assoc]⟩
  cr_old u hu := by
    have h3 := h1.cr_old u hu
    rw [h2.cr_old u (by rw [h3]; exact hu), h3]
  rt_old y hy := by
    obtain ⟨r1, c1, d1⟩ := h1.rt_old y hy
    obtain ⟨r2, c2, d2⟩ := h2.rt_old y r1
    exact ⟨r2, fun z => (c2 z).trans (c1 z), fun z => (d2 z).trans (d1 z)⟩

theorem Ext.discover {st : NSt n} (v : Fin n) (hv : st.dsc v = false) : Ext st (discover v st) where
  cnt_le := Nat.le_succ _
  dsc_mono u hu := by
    have hne : u ≠ v := fun h => by subst h; rw [hv] at hu; exact absurd hu (by simp)
    simp [upd, hne, hu]
  new_idx u h1 h2 := by
    by_cases h : u = v
    · subst h; simp
    · simp [upd, h] at h1; rw [h2] at h1; exact absurd h1 (by simp)
  s_ext := ⟨[v], rfl, fun x hx => by
    have : x = v := by simpa using hx
    subst this; exact hv⟩
  sc_ext := ⟨[], by simp⟩
  cr_old _ _ := rfl
  rt_old _ hy := ⟨hy, fun _ => rfl, fun _ => rfl⟩

theorem Ext.lowUpd {st0 st : NSt n} (h : Ext st0 st) (v w : Fin n) (hv : st0.dsc v = false) :
    Ext st0 (lowUpd v w st) where
  cnt_le := by rw [lowUpd_cnt]; exact h.cnt_le
  dsc_mono u hu := by
    have hne : u ≠ v := fun e => by subst e; rw [hv] at hu; exact absurd hu (by simp)
    obtain ⟨d, i, l, t⟩ := h.dsc_mono u hu
    refine ⟨by rw [lowUpd_dsc]; exact d, by rw [lowUpd_idx]; exact i, ?_, by rw [lowUpd_ht]; exact t⟩
    rw [lowUpd_low_ne v w st hne]; exact l
  new_idx u h1 h2 := by
    rw [lowUpd_dsc] at h1; rw [lowUpd_idx]; exact h.new_idx u h1 h2
  s_ext := by rw [lowUpd_s]; exact h.s_ext
  sc_ext := by rw [lowUpd_sc]; exact h.sc_ext
  cr_old u hu := by rw [lowUpd_cr]; exact h.cr_old u hu
  rt_old y hy := by
    obtain ⟨r, c, d⟩ := h.rt_old y hy
    exact ⟨by rw [lowUpd_rt]; exact r, fun z => by rw [lowUpd_comp]; exact c z,
      fun z => by rw [lowUpd_rch]; exact d z⟩

theorem Ext.push {st0 st : NSt n} (h : Ext st0 st) (y : Fin n) : Ext st0 { st with sc := y :: st.sc } where
  cnt_le := h.cnt_le
  dsc_mono := h.dsc_mono
  new_idx := h.new_idx
  s_ext := h.s_ext
  sc_ext := by
    obtain ⟨Y, e⟩ := h.sc_ext
    exact ⟨y :: Y, by simp [e]⟩
  cr_old := h.cr_old
  rt_old := h.rt_old

/-! ### `GInv` is preserved by the steps -/

theorem GInv.discover {P : Prob n} {st : NSt n} (h : GInv P st) (v : Fin n) (hv : st.dsc v = false)
    (hS : P.inS v = true) : GInv P (discover v st) where
  done_false := h.done_false
  dsc_inS u hu := by
    by_cases e : u = v
    · subst e; exact hS
    · simp [upd, e] at hu; exact h.dsc_inS u hu
  idx_lt u hu := by
    by_cases e : u = v
    · subst e; simp
    · simp [upd, e] at hu ⊢; exact Nat.lt_succ_of_lt (h.idx_lt u hu)
  idx_inj a b ha hb hab := by
    by_cases e1 : a = v <;> by_cases e2 : b = v
    · rw [e1, e2]
    · subst e1
      simp [upd, e2] at ha hb hab
      have := h.idx_lt b hb
      omega
    · subst e2
      simp [upd, e1] at ha hb hab
      have := h.idx_lt a ha
      omega
    · simp [upd, e1, e2] at ha hb hab
      exact h.idx_inj a b ha hb hab
  s_nodup := by
    have hnot : v ∉ st.s := fun hm => by
      have := ((h.s_mem v).1 hm).1; rw [hv] at this; exact absurd this (by simp)
    simp only [discover_s]
    exact List.nodup_cons.2 ⟨hnot, h.s_nodup⟩
  s_sorted := by
    simp only [discover_s, discover_idx]
    refine List.pairwise_cons.2 ⟨?_, ?_⟩
    · intro b hb
      have hbd := ((h.s_mem b).1 hb).1
      have hne : b ≠ v := fun e => by subst e; rw [hv] at hbd; exact absurd hbd (by simp)
      simp [upd, hne]
      exact h.idx_lt b hbd
    · refine List.Pairwise.imp_of_mem ?_ h.s_sorted
      intro a b ha hb hab
      have had := ((h.s_mem a).1 ha).1
      have hbd := ((h.s_mem b).1 hb).1
      have hna : a ≠ v := fun e => by subst e; rw [hv] at had; exact absurd had (by simp)
      have hnb : b ≠ v := fun e => by subst e; rw [hv] at hbd; exact absurd hbd (by simp)
      simp [upd, hna, hnb]
      exact hab
  s_mem u := by
    have hcrv : st.cr v = none := by
      cases hc : st.cr v with
      | none => rfl
      | some y => have := h.cr_dsc v y hc; rw [hv] at this; exact absurd this (by simp)
    by_cases e : u = v
    · subst e; simp [upd, hcrv]
    · have := h.s_mem u
      simp [upd, e]
      exact this
  low_mem u hu := by
    simp only [discover_s, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · simp
    · have hud := ((h.s_mem u).1 hu).1
      have hne : u ≠ v := fun e => by subst e; rw [hv] at hud; exact absurd hud (by simp)
      simp [upd, hne]
      exact Or.inr (h.low_mem u hu)
  low_idx u hu := by
    simp only [discover_s, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp
    · have hud := ((h.s_mem u).1 hu).1
      have hne : u ≠ v := fun e => by subst e; rw [hv] at hud; exact absurd hud (by simp)
      have hl := h.low_mem u hu
      have hld := ((h.s_mem _).1 hl).1
      have hne2 : st.low u ≠ v := fun e => by rw [e] at hld; rw [hv] at hld; exact absurd hld (by simp)
      simp [upd, hne, hne2]
      exact h.low_idx u hu
  low_reach u hu := by
    simp only [discover_s, List.mem_cons] at hu
    rcases hu with rfl | hu
    · simp [upd]; exact Digraph.ReachesRefl.refl _ _
    · have hud := ((h.s_mem u).1 hu).1
      have hne : u ≠ v := fun e => by subst e; rw [hv] at hud; exact absurd hud (by simp)
      simp [upd, hne]
      exact h.low_reach u hu
  cr_dsc x y hxy := by
    have := h.cr_dsc x y hxy
    by_cases e : x = v
    · subst e; simp
    · simp [upd, e]; exact this
  cr_root := h.cr_root
  rt_cr := h.rt_cr
  cr_scc := h.cr_scc
  comp_eq := h.comp_eq
  rch_eq := h.rch_eq
  fin_closed := h.fin_closed
  sc_rt := h.sc_rt

end Nuutila

end

end SccReach
