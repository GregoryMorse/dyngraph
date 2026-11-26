module

public import SccReach.Proof.NuutilaTree

/-! X03: the loop invariant after a callee returned that closed its component. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- The callee `w` was a component root: its root is pushed on `sc`. -/
theorem LInv.tree_root {P : Prob n} {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} {st1 : NSt n} (hS : P.inS w = true) (hw : w ∈ P.adj v)
    (hp : Post P st w st1) (hc : st1.cr w = some w) :
    LInv P st0 v (pre ++ [w]) ({ st1 with sc := w :: st1.sc } : NSt n) := by
  have he : P.gr.Edge v w := h.edge_v hS hw
  have hvw' : P.gr.ReachesRefl v w := Or.inr (Digraph.Reaches.edge he)
  obtain ⟨hss, hsc⟩ := hp.root_case hc
  have hyr : st1.rt w = true := hp.g.cr_root w w hc
  have hext01 := h.ext.trans hp.ext
  have hv1 := hp.ext.dsc_mono v h.v_dsc
  have hht : st1.ht v = st.ht v := hv1.2.2.2
  have hle1 : st1.ht v ≤ st1.sc.length := by rw [hht, hsc]; exact h.ht_le
  have hnotw : w ∉ st1.s := fun hm => by
    have := ((hp.g.s_mem w).1 hm).2
    rw [hc] at this; exact absurd this (by simp)
  have hvlt : st.idx v < st.cnt := h.g.idx_lt v h.v_dsc
  have hlowv_old : st1.idx (st.low v) = st.idx (st.low v) :=
    (hp.ext.dsc_mono _ ((h.g.s_mem _).1 (h.g.low_mem v h.v_s)).1).2.1
  have hnewidx : ∀ x, st.dsc x = false → st1.dsc x = true → st1.idx w ≤ st1.idx x := by
    intro x hxn hx1
    rw [hp.c_idx]
    exact hp.ext.new_idx x hx1 hxn
  exact
  { g0 := h.g0, g := hp.g.of_push w hyr
    ext := hext01.push w
    v_new := h.v_new
    v_dsc := show st1.dsc v = true from hv1.1
    v_s := show v ∈ st1.s by rw [hss]; exact h.v_s
    idx_v := show st1.idx v = st0.cnt by rw [hv1.2.1]; exact h.idx_v
    ht_v := show st1.ht v = st0.sc.length by rw [hht]; exact h.ht_v
    complete := fun u hu hlt w' he' => by
      have hu : st1.dsc u = true := hu
      have hlt : st1.idx v < st1.idx u := hlt
      show st1.dsc w' = true
      by_cases hud : st.dsc u = true
      · rw [hv1.2.1, (hp.ext.dsc_mono u hud).2.1] at hlt
        exact (hp.ext.dsc_mono w' (h.complete u hud hlt w' he')).1
      · have hun : st.dsc u = false := by
          cases hh : st.dsc u
          · rfl
          · exact absurd hh hud
        exact hp.complete u hu (hnewidx u hun hu) w' he'
    desc := fun x hx hle => by
      have hx : x ∈ st.s := by rw [← hss]; exact hx
      have hle : st1.idx v ≤ st1.idx x := hle
      have hxd := ((h.g.s_mem x).1 hx).1
      rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
      exact h.desc x hx hle
    lowb := fun x hx hle w' he' hp' hws' => by
      have hx : x ∈ st.s := by rw [← hss]; exact hx
      have hws' : w' ∈ st.s := by rw [← hss]; exact hws'
      have hle : st1.idx v ≤ st1.idx x := hle
      show st1.idx (st1.low v) ≤ st1.idx w'
      have hxd := ((h.g.s_mem x).1 hx).1
      rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
      have hp'' : x = v → w' ∈ pre := fun hxv => by
        rcases List.mem_append.1 (hp' hxv) with hm | hm
        · exact hm
        · have : w' = w := by simpa using hm
          rw [this] at hws'
          exact absurd (by rw [hss]; exact hws') hnotw
      have hb := h.lowb x hx hle w' he' hp'' hws'
      have hd' := ((h.g.s_mem w').1 hws').1
      have e1 := (hp.ext.dsc_mono w' hd').2.1
      rw [← e1, ← hlowv_old] at hb
      rw [hv1.2.2.1]
      exact hb
    nonroot := fun u hu hle => by
      have hu : u ∈ st.s := by rw [← hss]; exact hu
      have hle : st1.idx v ≤ st1.idx u := hle
      have hud := ((h.g.s_mem u).1 hu).1
      have hd := hp.ext.dsc_mono u hud
      rw [hv1.2.1, hd.2.1] at hle
      show u = v ∨ st1.low u ≠ u
      rw [hd.2.2.1]
      exact h.nonroot u hu hle
    covx := fun x hx hle w' he' hp' y hy t ht => by
      have hx : x ∈ st.s := by rw [← hss]; exact hx
      have hle : st1.idx v ≤ st1.idx x := hle
      have hy : st1.cr w' = some y := hy
      have ht1 : Tset st1 y t := ht
      show cov ({ st1 with sc := w :: st1.sc } : NSt n) (st1.ht v) t
      by_cases hc2 : x = v ∧ w' = w
      · rw [hc2.2, hc] at hy
        have := Option.some.inj hy
        subst this
        exact cov_push_new hle1 ht1
      · have hp'' : x = v → w' ∈ pre := fun hxv => by
          rcases List.mem_append.1 (hp' hxv) with hm | hm
          · exact hm
          · have : w' = w := by simpa using hm
            exact absurd ⟨hxv, this⟩ hc2
        have hxd := ((h.g.s_mem x).1 hx).1
        rw [hv1.2.1, (hp.ext.dsc_mono x hxd).2.1] at hle
        have hd' := h.succ_dsc hx hle he' hp''
        have hy0 := old_fin h.g hp.g hp.ext hd' hy
        have hyr' : st.rt y = true := h.g.cr_root w' y hy0
        have ht0 : Tset st y t := (Tset_ext (P := P) hp.ext hyr' t).1 ht1
        have := cov_ext (P := P) h.g hp.ext h.ht_le (h.covx x hx hle w' he' hp'' y hy0 t ht0)
        rw [hht] at *
        exact cov_push_mono hle1 (by rw [hht]; exact this)
    fi := fun w' y hcr' hlt t ht => by
      have hcr' : st1.cr w' = some y := hcr'
      have hlt : st1.idx v < st1.idx w' := hlt
      have ht1 : Tset st1 y t := ht
      show cov ({ st1 with sc := w :: st1.sc } : NSt n) (st1.ht v) t
      by_cases hwo : st.dsc w' = true
      · rw [hv1.2.1, (hp.ext.dsc_mono w' hwo).2.1] at hlt
        have hy0 := old_fin h.g hp.g hp.ext hwo hcr'
        have hyr' : st.rt y = true := h.g.cr_root w' y hy0
        have ht0 : Tset st y t := (Tset_ext (P := P) hp.ext hyr' t).1 ht1
        have := cov_ext (P := P) h.g hp.ext h.ht_le (h.fi w' y hy0 hlt t ht0)
        exact cov_push_mono hle1 (by rw [hht]; exact this)
      · have hun : st.dsc w' = false := by
          cases hh : st.dsc w'
          · rfl
          · exact absurd hh hwo
        have hd1 : st1.dsc w' = true := hp.g.cr_dsc w' y hcr'
        rcases hp.fi_new w' y hcr' (hp.ext.new_idx w' hd1 hun) t ht1 with c' | ⟨_, hw1⟩
        · exact cov_push_mono hle1 (by rw [hht]; exact cov_mono_h h.ht_le c')
        · exact cov_push_new hle1 hw1
    snd := fun e he' => by
      have he'' : e ∈ seg (w :: st1.sc) (st1.ht v) := he'
      rw [seg_cons w hle1] at he''
      rcases List.mem_cons.1 he'' with rfl | hm
      · exact hvw'
      · rw [hht, hsc] at hm
        exact h.snd e hm
    pre_dsc := fun w' hw' he' => by
      show st1.dsc w' = true
      rcases List.mem_append.1 hw' with hm | hm
      · exact (hp.ext.dsc_mono w' (h.pre_dsc w' hm he')).1
      · have : w' = w := by simpa using hm
        rw [this]; exact hp.c_dsc }

end Nuutila

end

end SccReach
