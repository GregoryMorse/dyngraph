module

public import SccReach.Proof.NuutilaRoot3

/-! X03: the root branch of `finalize`: the merging loop computes the exact `reach[v]`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

theorem reaches_inS {P : Prob n} {a b : Fin n} (p : P.gr.Reaches a b) : P.inS b = true := by
  induction p with
  | edge e => exact e.2.1
  | tail _ e _ => exact e.2.1

theorem tset_of_reach {P : Prob n} {st : NSt n} (g : GInv P st) {w y t : Fin n} (hcr : st.cr w = some y)
    (hr : P.gr.ReachesRefl w t) (hS : P.inS t = true) : Tset st y t := by
  have hyr := g.cr_root w y hcr
  have hscc := ((g.cr_scc y hyr w).1 hcr).2
  have hm := (Digraph.sameSCC_iff_mutualRefl _ _ _).1 hscc
  have hyt : P.gr.ReachesRefl y t := Digraph.ReachesRefl.trans hm.1 hr
  by_cases hsame : P.gr.SameSCC y t
  · left
    exact (g.comp_eq y hyr t).2 ((g.cr_scc y hyr t).2 ⟨hS, hsame⟩)
  · right
    rcases hyt with rfl | hyt
    · exact absurd (Digraph.sameSCC_refl _ _) hsame
    · exact (g.rch_eq y hyr t).2 hyt

/-- The state before the merging loop. -/
@[expose] def rootState (adj : Fin n → List (Fin n)) (v : Fin n) (st : NSt n) (A' rest : List (Fin n)) : NSt n :=
  { st with cr := fun x => if x ∈ A' ++ [v] then some v else st.cr x, s := rest, rt := upd st.rt v true,
            comp := upd st.comp v (fun x => decide (x ∈ A' ++ [v])),
            rch := upd st.rch v (fun x => selflOf adj v st && decide (x ∈ A' ++ [v])) }

theorem decomp_memA {P : Prob n} {st : NSt n} (g : GInv P st) {v : Fin n} {A' rest : List (Fin n)}
    (hdec : st.s = A' ++ v :: rest) {x : Fin n} : x ∈ A' ++ [v] ↔ InA st v x := by
  obtain ⟨hA', hrest, hv'⟩ := decomp_facts g hdec
  constructor
  · intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨by rw [hdec]; exact List.mem_append_left _ hx, Nat.le_of_lt (hA' x hx)⟩
    · have : x = v := by simpa using hx
      rw [this]
      exact ⟨by rw [hdec]; simp, Nat.le_refl _⟩
  · rintro ⟨hx, hle⟩
    rw [hdec] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · rcases List.mem_cons.1 hx with e | hx
      · rw [e]; simp
      · have := hrest x hx
        omega

section spec

variable {P : Prob n} {st0 : NSt n} {v : Fin n} {st : NSt n}
variable (h : LInv P st0 v (P.adj v) st) (hlow : st.low v = v)

include h hlow

theorem LInv.not_rt_v : st.rt v = false := by
  cases hh : st.rt v with
  | false => rfl
  | true =>
    have := h.g.rt_cr v hh
    have hcv : st.cr v = none := ((h.g.s_mem v).1 h.v_s).2
    rw [hcv] at this; exact absurd this (by simp)

theorem LInv.entry_reach' {e t : Fin n} (he : e ∈ seg st.sc (st.ht v)) (ht : Tset st e t) :
    P.gr.Reaches v t := by
  have hsc : e ∈ st.sc := List.mem_of_mem_take he
  have hr := h.g.sc_rt e hsc
  have hve := h.snd e he
  have het := Tset_reach h.g hr ht
  have hne : v ≠ e := fun eq => by
    have := LInv.not_rt_v h hlow
    rw [eq] at this; rw [this] at hr; exact absurd hr (by simp)
  rcases hve with e' | hve
  · exact absurd e' hne
  · exact Digraph.Reaches.trans_refl hve het

theorem LInv.seg_eq {Y : List (Fin n)} (hY : st.sc = Y ++ st0.sc) : seg st.sc (st.ht v) = Y := by
  rw [h.ht_v, hY, seg_append (Nat.le_refl _), seg_self]
  simp

/-- When the component is not the whole of `subg`, the released code produces a `RootSpec` state. -/
theorem LInv.finalize_spec {A' rest : List (Fin n)} (hdec : st.s = A' ++ v :: rest)
    (h1 : (popUntil v st.s).1 = A' ++ [v]) (h2 : (popUntil v st.s).2 = rest)
    (hlen : (A' ++ [v]).length ≠ P.slen) :
    RootSpec P st0 v st A' rest (finalize P.adj P.slen v st) := by
  have hfin : finalize P.adj P.slen v st = mergeFix v (st.sc.length - st.ht v) (rootState P.adj v st A' rest) := by
    unfold finalize
    rw [if_pos hlow]
    simp only [h1, h2, if_neg hlen]
    rfl
  obtain ⟨Y, hY⟩ := h.ext.sc_ext
  have hk : st.sc.length - st.ht v = Y.length := by
    rw [h.ht_v, hY, List.length_append]; omega
  have hnrt := LInv.not_rt_v h hlow
  have hYrt : ∀ e ∈ Y, st.rt e = true := fun e he =>
    h.g.sc_rt e (by rw [hY]; exact List.mem_append_left _ he)
  have hYne : ∀ e ∈ Y, e ≠ v := fun e he eq => by
    have := hYrt e he; rw [eq, hnrt] at this; exact absurd this (by simp)
  have hTs : ∀ e, e ≠ v → ∀ x, Tset (rootState P.adj v st A' rest) e x ↔ Tset st e x := by
    intro e he x
    simp [Tset, rootState, upd, he]
  obtain ⟨R, hmerge, fR, hMR⟩ := mergeFix_spec (st2 := rootState P.adj v st A' rest) (v := v)
    (rv0 := fun t => (rootState P.adj v st A' rest).rch v t = true) (E := fun e => e ∈ Y)
    hYne
    (fun e he e' he' h1 t h2 => by
      rw [hTs e (hYne e he)] at h1 ⊢
      rw [hTs e' (hYne e' he')] at h2
      exact h.g.Tset_trans (hYrt e he) (hYrt e' he') h1 h2)
    (fun e he hr => by
      have hr' : (selflOf P.adj v st && decide (e ∈ A' ++ [v])) = true := by
        simpa [rootState, upd] using hr
      have hmem : e ∈ A' ++ [v] := by
        have := (Bool.and_eq_true_iff.1 hr').2
        simpa using this
      have hA := (decomp_memA h.g hdec).1 hmem
      have hcr := ((h.g.s_mem e).1 hA.1).2
      have := h.g.rt_cr e (hYrt e he)
      rw [hcr] at this; exact absurd this (by simp))
    Y st0.sc (rootState P.adj v st A' rest) (by rw [show (rootState P.adj v st A' rest).sc = st.sc from rfl, hY])
    (fun e he => he)
    ⟨fun e _ => ⟨rfl, rfl⟩, fun e he => by simp at he, fun t ht => Or.inl ht, fun t ht => ht⟩
  rw [hfin, hk, hmerge]
  refine
  { hdec := hdec
    cnt := rfl
    dsc := rfl
    idx := rfl
    low := rfl
    ht := rfl
    done := h.g.done_false
    s := rfl
    sc := rfl
    cr := fun x => rfl
    rt := fun y => rfl
    comp := fun y z => by
      by_cases e : y = v <;> simp [rootState, upd, e]
    rch_ne := fun u hu => by
      show R u = st.rch u
      rw [fR u hu]
      simp [rootState, upd, hu]
    rch_v := fun t => ?_ }
  constructor
  · intro ht
    rcases hMR.b t ht with h0 | ⟨e, hLe, hT⟩
    · have hr' : (selflOf P.adj v st && decide (t ∈ A' ++ [v])) = true := by
        simpa [rootState, upd] using h0
      have hsl := (Bool.and_eq_true_iff.1 hr').1
      have hmem : t ∈ A' ++ [v] := by
        have := (Bool.and_eq_true_iff.1 hr').2
        simpa using this
      have hA := (decomp_memA h.g hdec).1 hmem
      have hvv := (selfl_iff h hlow).1 hsl
      exact Digraph.Reaches.trans_refl hvv (Digraph.ReachesRefl.trans (Digraph.ReachesRefl.refl _ _) (h.desc t hA.1 hA.2))
    · have hYe : e ∈ Y := by
        rcases hLe with he | he
        · exact he
        · simp at he
      have hTe : Tset st e t := (hTs e (hYne e hYe) t).1 hT
      exact LInv.entry_reach' h hlow (by rw [LInv.seg_eq h hlow hY]; exact hYe) hTe
  · intro hr
    by_cases hA : InA st v t
    · have hvv : P.gr.Reaches v v := by
        have hb := root_back h hlow hA
        exact Digraph.Reaches.trans_refl hr hb
      have hsl := (selfl_iff h hlow).2 hvv
      apply hMR.mono
      have hm : t ∈ A' ∨ t = v := by simpa using (decomp_memA h.g hdec).2 hA
      simp [rootState, upd, hsl]
      exact hm
    · obtain ⟨x, w, hx, hw, hxw, hwt⟩ := root_exit h hlow hr hA
      have hwc : st.cr w ≠ none := by
        rcases (root_closed h hlow hx hxw).2 with h1 | h1
        · exact h1
        · exact absurd h1 hw
      cases hcw : st.cr w with
      | none => exact absurd hcw hwc
      | some y =>
        have hS : P.inS t = true := by
          rcases hwt with rfl | hwt
          · exact hxw.2.1
          · exact reaches_inS hwt
        have hT := tset_of_reach h.g hcw hwt hS
        have hcov := h.covx x hx.1 hx.2 w hxw (fun e => by rw [e] at hxw; exact hxw.2.2) y hcw t hT
        obtain ⟨e, he, hTe⟩ := hcov
        rw [LInv.seg_eq h hlow hY] at he
        exact hMR.a e (Or.inl he) t ((hTs e (hYne e he) t).2 hTe)

end spec

end Nuutila

end

end SccReach
