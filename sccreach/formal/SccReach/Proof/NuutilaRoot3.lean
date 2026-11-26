module

public import SccReach.Proof.NuutilaRoot2

/-! X03: the postcondition of a call that closed a component (not the early exit). -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

section spec

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n} {A' rest : List (Fin n)} {st3 : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v) (hs : RootSpec P st0 v st A' rest st3)

include h hlow hs

theorem RootSpec.rest_eq : rest = st0.s := by
  obtain ⟨hA', hrest, hv'⟩ := decomp_facts h.g hs.hdec
  obtain ⟨X, hX, hXn⟩ := h.ext.s_ext
  have hsplit : X ++ st0.s = (A' ++ [v]) ++ rest := by
    rw [← hX, hs.hdec]; simp
  have := split_unique (fun x => st0.cnt ≤ st.idx x) X st0.s (A' ++ [v]) rest hsplit
    (fun x hx => by
      have hxs : x ∈ st.s := by rw [hX]; exact List.mem_append_left _ hx
      have hd := ((h.g.s_mem x).1 hxs).1
      exact h.ext.new_idx x hd (hXn x hx))
    (fun x hx hp => by
      have hd0 := ((h.g0.s_mem x).1 hx).1
      have hlt := h.g0.idx_lt x hd0
      have := (h.ext.dsc_mono x hd0).2.1
      omega)
    (fun x hx => by
      have hA := (hs.mem_A h hlow).1 hx
      have := hA.2
      rw [h.idx_v] at this
      exact this)
    (fun x hx hp => by
      have := hrest x hx
      rw [h.idx_v] at *
      have h2 : st.idx v = st0.cnt := h.idx_v
      omega)
  exact this.2.symm

theorem RootSpec.ext_st3 : Ext st0 st3 where
  cnt_le := by rw [hs.cnt]; exact h.ext.cnt_le
  dsc_mono u hu := by
    obtain ⟨d, i, l, t⟩ := h.ext.dsc_mono u hu
    exact ⟨by rw [hs.dsc]; exact d, by rw [hs.idx]; exact i, by rw [hs.low]; exact l, by rw [hs.ht]; exact t⟩
  new_idx u h1 h2 := by
    rw [hs.dsc] at h1
    rw [hs.idx]
    exact h.ext.new_idx u h1 h2
  s_ext := ⟨[], by rw [hs.s, hs.rest_eq h hlow]; exact (List.nil_append _).symm, fun x hx => by simp at hx⟩
  sc_ext := ⟨[], by rw [hs.sc]; simp⟩
  cr_old u hu := by
    have h1 := h.ext.cr_old u hu
    rw [hs.cr_nA h hlow (hs.fin_not_A h hlow (by rw [h1]; exact hu)), h1]
  rt_old y hy := by
    obtain ⟨r, c, d⟩ := h.ext.rt_old y hy
    have hne : y ≠ v := fun e => by
      have := RootSpec.not_rt_v h hlow hs
      rw [e] at r; rw [this] at r; exact absurd r (by simp)
    refine ⟨by rw [hs.rt_ne h hlow hne]; exact r, fun z => ?_, fun z => ?_⟩
    · rw [hs.comp_ne h hlow hne]; exact c z
    · rw [hs.rch_ne y hne]; exact d z

/-- A pushed entry reaches what it records. -/
theorem entry_reach {e t : Fin n} (he : e ∈ seg st.sc (st.ht v)) (ht : Tset st e t) : P.gr.Reaches v t := by
  have hsc : e ∈ st.sc := List.mem_of_mem_take he
  have hr := h.g.sc_rt e hsc
  have hve := h.snd e he
  have het := Tset_reach h.g hr ht
  have hne : v ≠ e := fun eq => by
    have := RootSpec.not_rt_v h hlow hs
    rw [eq] at this; rw [this] at hr; exact absurd hr (by simp)
  rcases hve with e' | hve
  · exact absurd e' hne
  · exact Digraph.Reaches.trans_refl hve het

theorem RootSpec.post : Post P st0 v st3 := by
  have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
  have hInv : InA st v v := ⟨h.v_s, Nat.le_refl _⟩
  have hcr3v : st3.cr v = some v := hs.cr_A h hlow hInv
  exact
  { g := hs.ginv h hlow
    ext := hs.ext_st3 h hlow
    c_new := h.v_new
    c_dsc := by rw [hs.dsc]; exact h.v_dsc
    c_idx := by rw [hs.idx]; exact h.idx_v
    c_ht := by rw [hs.ht]; exact h.ht_v
    complete := fun u hu hle w he => by
      rw [hs.dsc] at hu ⊢
      rw [hs.idx] at hle
      exact h.complete_all u hu hle w he
    fi_new := fun w y hcr hnew t ht => by
      right
      refine ⟨hcr3v, ?_⟩
      by_cases hA : InA st v w
      · rw [hs.cr_A h hlow hA] at hcr
        have : v = y := Option.some.inj hcr
        rw [← this] at ht
        exact ht
      · rw [hs.cr_nA h hlow hA] at hcr
        have hwd := h.g.cr_dsc w y hcr
        have hne : w ≠ v := fun e => by rw [e, hcv] at hcr; exact absurd hcr (by simp)
        have hnew' : st.idx v ≤ st.idx w := by rw [h.idx_v, ← hs.idx]; exact hnew
        have hlt : st.idx v < st.idx w := by
          have h2 : st.idx v ≠ st.idx w := fun e' => hne (h.g.idx_inj w v hwd h.v_dsc e'.symm)
          omega
        have hyr : st.rt y = true := h.g.cr_root w y hcr
        have hyv : y ≠ v := fun e => by
          have := RootSpec.not_rt_v h hlow hs
          rw [e] at hyr; rw [this] at hyr; exact absurd hyr (by simp)
        have ht' : Tset st y t := by
          rcases ht with h1 | h1
          · left; rw [hs.comp_ne h hlow hyv] at h1; exact h1
          · right; rw [hs.rch_ne y hyv] at h1; exact h1
        obtain ⟨e, he, hTe⟩ := h.fi w y hcr hlt t ht'
        exact Or.inr ((hs.rch_v t).2 (entry_reach h hlow hs he hTe))
    c_cases := Or.inr hcr3v
    root_case := fun _ => ⟨by rw [hs.s, hs.rest_eq h hlow], hs.sc⟩
    open_case := fun hc => by rw [hcr3v] at hc; exact absurd hc (by simp) }

end spec

end Nuutila

end

end SccReach
