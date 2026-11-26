module

public import SccReach.Proof.NuutilaEdge2

/-! X03: the loop invariant after a callee returned (tree edges). -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem mem_take_mono {α : Type} {a b : Nat} (hab : a ≤ b) :
    ∀ (l : List α) (e : α), e ∈ l.take a → e ∈ l.take b
  | [], e, h => by simp at h
  | x :: l, e, h => by
    cases a with
    | zero => simp at h
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (mem_take_mono (by omega) l e h)

theorem cov_mono_h {st : NSt n} {h h' : Nat} (hh : h ≤ h') {t : Fin n} (c : cov st h' t) : cov st h t := by
  obtain ⟨e, he, ht⟩ := c
  exact ⟨e, mem_take_mono (by omega) _ _ he, ht⟩

theorem Tset_ext {P : Prob n} {st st1 : NSt n} (ext : Ext st st1) {e : Fin n} (he : st.rt e = true)
    (t : Fin n) : Tset st1 e t ↔ Tset st e t := by
  obtain ⟨_, hc, hr⟩ := ext.rt_old e he
  simp only [Tset, hc t, hr t]

theorem cov_ext {P : Prob n} {st st1 : NSt n} (g : GInv P st) (ext : Ext st st1) {h : Nat}
    (hh : h ≤ st.sc.length) {t : Fin n} (c : cov st h t) : cov st1 h t := by
  obtain ⟨e, he, ht⟩ := c
  obtain ⟨Y, hY⟩ := ext.sc_ext
  have he_sc : e ∈ st.sc := List.mem_of_mem_take he
  refine ⟨e, ?_, (Tset_ext (P := P) ext (g.sc_rt e he_sc) t).2 ht⟩
  show e ∈ seg st1.sc h
  rw [hY, seg_append hh]
  exact List.mem_append_right _ he

theorem mem_seg_split {sc sc1 Y : List (Fin n)} {h : Nat} (hY : sc1 = Y ++ sc) (hh : h ≤ sc.length) {e : Fin n}
    (he : e ∈ seg sc1 h) : e ∈ seg sc1 sc.length ∨ e ∈ seg sc h := by
  rw [hY, seg_append hh] at he
  rcases List.mem_append.1 he with h1 | h1
  · left
    rw [hY, seg_append (Nat.le_refl _), seg_self]
    simpa using h1
  · right; exact h1

/-- A processed successor of a vertex of the region of `v` is indexed. -/
theorem LInv.succ_dsc {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {x w' : Fin n} (hx : x ∈ st.s) (hle : st.idx v ≤ st.idx x)
    (he : P.gr.Edge x w') (hp : x = v → w' ∈ pre) : st.dsc w' = true := by
  by_cases e : x = v
  · subst e; exact h.pre_dsc w' (hp rfl) he
  · have hxd := ((h.g.s_mem x).1 hx).1
    have hne : st.idx v ≠ st.idx x := fun e' => e (h.g.idx_inj x v hxd h.v_dsc e'.symm)
    exact h.complete x hxd (by omega) w' he

/-- A finished old vertex stays finished. -/
theorem old_fin {P : Prob n} {st st1 : NSt n} (g : GInv P st) (g1 : GInv P st1) (ext : Ext st st1)
    {u y : Fin n} (hd : st.dsc u = true) (hcr : st1.cr u = some y) : st.cr u = some y := by
  cases hc : st.cr u with
  | none =>
    have hs : u ∈ st.s := (g.s_mem u).2 ⟨hd, hc⟩
    obtain ⟨X, hX, _⟩ := ext.s_ext
    have hs1 : u ∈ st1.s := by rw [hX]; exact List.mem_append_right _ hs
    have := ((g1.s_mem u).1 hs1).2
    rw [hcr] at this
    exact absurd this (by simp)
  | some y' =>
    have := ext.cr_old u (by rw [hc]; simp)
    rw [hc, hcr] at this
    exact this.symm

/-- The callee `w` stayed on the stack (it is not a component root): the lowlink of `v` is updated. -/
theorem LInv.tree_open {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} {st1 : NSt n} (hS : P.inS w = true) (hw : w ∈ P.adj v)
    (hp : Post P st w st1) (hc : st1.cr w = none) :
    LInv P st0 v (pre ++ [w]) (lowUpd v w st1) := by
  have he : P.gr.Edge v w := h.edge_v hS hw
  have hvw' : P.gr.ReachesRefl v w := Or.inr (Digraph.Reaches.edge he)
  obtain ⟨hws, hdesc, hlowb, hnr, hlw, hcovx, hsnd⟩ := hp.open_case hc
  have hext01 := h.ext.trans hp.ext
  obtain ⟨X, hX, hXn⟩ := hp.ext.s_ext
  obtain ⟨Y, hY⟩ := hp.ext.sc_ext
  have hv1 := hp.ext.dsc_mono v h.v_dsc
  have hvs1 : v ∈ st1.s := by rw [hX]; exact List.mem_append_right _ h.v_s
  have hlow := lowUpd_low_v v w st1
  have hs1 : ∀ x, x ∈ st1.s → x ∈ st.s ∨ st.dsc x = false := by
    intro x hx
    rw [hX] at hx
    rcases List.mem_append.1 hx with h1 | h1
    · exact Or.inr (hXn x h1)
    · exact Or.inl h1
  have hnewidx : ∀ x, st.dsc x = false → st1.dsc x = true → st1.idx w ≤ st1.idx x := by
    intro x hxn hx1
    rw [hp.c_idx]
    exact hp.ext.new_idx x hx1 hxn
  have hvlt : st.idx v < st.cnt := h.g.idx_lt v h.v_dsc
  have hvw : st.idx v < st1.idx w := by rw [hp.c_idx]; exact hvlt
  have hlowv_old : st1.idx (st.low v) = st.idx (st.low v) :=
    (hp.ext.dsc_mono _ ((h.g.s_mem _).1 (h.g.low_mem v h.v_s)).1).2.1
  have hht : st1.ht v = st.ht v := hv1.2.2.2
  have hlowd : ∀ x, st.dsc x = false → st1.dsc x = true → ¬ (st.dsc x = true) := by
    intro x hx _ hh; rw [hx] at hh; exact absurd hh (by simp)
  exact
  { g0 := h.g0, g := hp.g.of_lowUpd v w hvs1 hws hvw'
    ext := hext01.lowUpd v w h.v_new
    v_new := h.v_new
    v_dsc := by rw [lowUpd_dsc]; exact hv1.1
    v_s := by rw [lowUpd_s]; exact hvs1
    idx_v := by rw [lowUpd_idx, hv1.2.1]; exact h.idx_v
    ht_v := by rw [lowUpd_ht, hht]; exact h.ht_v
    complete := fun u hu hlt w' he' => by
      rw [lowUpd_dsc] at hu ⊢
      rw [lowUpd_idx] at hlt
      by_cases hud : st.dsc u = true
      · rw [hv1.2.1, (hp.ext.dsc_mono u hud).2.1] at hlt
        exact (hp.ext.dsc_mono w' (h.complete u hud hlt w' he')).1
      · have hun : st.dsc u = false := by
          cases hh : st.dsc u
          · rfl
          · exact absurd hh hud
        exact hp.complete u hu (hnewidx u hun hu) w' he'
    desc := fun x hx hle => by
      rw [lowUpd_s] at hx
      rw [lowUpd_idx] at hle
      rcases hs1 x hx with hxo | hxn
      · have hxd := ((h.g.s_mem x).1 hxo).1
        rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
        exact h.desc x hxo hle
      · have hx1 := ((hp.g.s_mem x).1 hx).1
        exact Digraph.ReachesRefl.trans hvw' (hdesc x hx (hnewidx x hxn hx1))
    lowb := fun x hx hle w' he' hp' hws' => by
      rw [lowUpd_s] at hx hws'
      rw [lowUpd_idx] at hle ⊢
      rcases hs1 x hx with hxo | hxn
      · by_cases hc2 : x = v ∧ w' = w
        · rw [hc2.2]
          exact Nat.le_trans hlow.2.1 (hp.g.low_idx w hws)
        · have hp'' : x = v → w' ∈ pre := fun hxv => by
            rcases List.mem_append.1 (hp' hxv) with hm | hm
            · exact hm
            · have : w' = w := by simpa using hm
              exact absurd ⟨hxv, this⟩ hc2
          have hxd := ((h.g.s_mem x).1 hxo).1
          rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
          have hd' := h.succ_dsc hxo hle he' hp''
          have hw's : w' ∈ st.s := by
            rcases hs1 w' hws' with h1 | h1
            · exact h1
            · rw [hd'] at h1; exact absurd h1 (by simp)
          have hb := h.lowb x hxo hle w' he' hp'' hw's
          have e1 := (hp.ext.dsc_mono w' hd').2.1
          rw [← e1, ← hlowv_old] at hb
          rw [hv1.2.2.1] at hlow
          exact Nat.le_trans hlow.1 hb
      · have hx1 := ((hp.g.s_mem x).1 hx).1
        exact Nat.le_trans hlow.2.1 (hlowb x hx (hnewidx x hxn hx1) w' he' (fun _ => trivial) hws')
    nonroot := fun u hu hle => by
      rw [lowUpd_s] at hu
      rw [lowUpd_idx] at hle
      by_cases hu' : u = v
      · exact Or.inl hu'
      · right
        rw [lowUpd_low_ne v w st1 hu']
        rcases hs1 u hu with huo | hun
        · have hud := ((h.g.s_mem u).1 huo).1
          have hd := hp.ext.dsc_mono u hud
          rw [hv1.2.1, hd.2.1] at hle
          rw [hd.2.2.1]
          rcases h.nonroot u huo hle with e | e
          · exact absurd e hu'
          · exact e
        · have hu1 := ((hp.g.s_mem u).1 hu).1
          rcases hnr u hu (hnewidx u hun hu1) with e | e
          · rw [e]; exact hlw
          · exact e
    covx := fun x hx hle w' he' hp' y hy t ht => by
      rw [lowUpd_s] at hx
      rw [lowUpd_idx] at hle
      rw [lowUpd_cr] at hy
      rw [lowUpd_ht, cov_lowUpd]
      have ht1 : Tset st1 y t := (Tset_lowUpd st1 v w y t).1 ht
      rcases hs1 x hx with hxo | hxn
      · by_cases hc2 : x = v ∧ w' = w
        · rw [hc2.2, hc] at hy
          exact absurd hy (by simp)
        · have hp'' : x = v → w' ∈ pre := fun hxv => by
            rcases List.mem_append.1 (hp' hxv) with hm | hm
            · exact hm
            · have : w' = w := by simpa using hm
              exact absurd ⟨hxv, this⟩ hc2
          have hxd := ((h.g.s_mem x).1 hxo).1
          rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
          have hd' := h.succ_dsc hxo hle he' hp''
          have hy0 := old_fin h.g hp.g hp.ext hd' hy
          have hyr : st.rt y = true := h.g.cr_root w' y hy0
          have ht0 : Tset st y t := (Tset_ext (P := P) hp.ext hyr t).1 ht1
          have := cov_ext (P := P) h.g hp.ext h.ht_le (h.covx x hxo hle w' he' hp'' y hy0 t ht0)
          rw [hht]; exact this
      · have hx1 := ((hp.g.s_mem x).1 hx).1
        have := hcovx x hx (hnewidx x hxn hx1) w' he' (fun _ => trivial) y hy t ht1
        rw [hht]
        exact cov_mono_h h.ht_le this
    fi := fun w' y hcr' hlt t ht => by
      rw [lowUpd_cr] at hcr'
      rw [lowUpd_idx] at hlt
      rw [lowUpd_ht, cov_lowUpd]
      have ht1 : Tset st1 y t := (Tset_lowUpd st1 v w y t).1 ht
      by_cases hwo : st.dsc w' = true
      · rw [hv1.2.1, (hp.ext.dsc_mono w' hwo).2.1] at hlt
        have hy0 := old_fin h.g hp.g hp.ext hwo hcr'
        have hyr : st.rt y = true := h.g.cr_root w' y hy0
        have ht0 : Tset st y t := (Tset_ext (P := P) hp.ext hyr t).1 ht1
        have := cov_ext (P := P) h.g hp.ext h.ht_le (h.fi w' y hy0 hlt t ht0)
        rw [hht]; exact this
      · have hun : st.dsc w' = false := by
          cases hh : st.dsc w'
          · rfl
          · exact absurd hh hwo
        have hd1 : st1.dsc w' = true := hp.g.cr_dsc w' y hcr'
        rcases hp.fi_new w' y hcr' (hp.ext.new_idx w' hd1 hun) t ht1 with c' | ⟨hh, _⟩
        · rw [hht]; exact cov_mono_h h.ht_le c'
        · rw [hc] at hh; exact absurd hh (by simp)
    snd := fun e he' => by
      rw [lowUpd_sc, lowUpd_ht, hht] at he'
      rcases mem_seg_split hY h.ht_le he' with h1 | h1
      · exact Digraph.ReachesRefl.trans hvw' (hsnd e h1)
      · exact h.snd e h1
    pre_dsc := fun w' hw' he' => by
      rw [lowUpd_dsc]
      rcases List.mem_append.1 hw' with hm | hm
      · exact (hp.ext.dsc_mono w' (h.pre_dsc w' hm he')).1
      · have : w' = w := by simpa using hm
        rw [this]; exact hp.c_dsc }

end Nuutila

end

end SccReach
