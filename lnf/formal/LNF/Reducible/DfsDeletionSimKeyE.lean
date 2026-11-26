module

public import LNF.Reducible.DfsDeletionSimKeyD
public import LNF.Reducible.DfsDeletionSimCS
public import LNF.Reducible.DfsDeletionSimKeyB
public import LNF.Reducible.DfsDeletionSimKeyC

public section

/-! KEY Steps 5-6 (`DFS_DELETION_PROOF.md` 5.6): the context from `KeyHyp`, the anchor `v = rev(ev - 1)`
    (the last earlier listed kid of `q*`, or `q*` itself when there is none), and the new list of `q*`:
    exactly the GI5 filter with the new trigger `t*`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

section
variable (T : Tgt c I)

/-- KEY's context: the W-top is `x` at the window start, and the block root's parent after a block -/
theorem kctx_of (s : DS W) (hk : KeyHyp T s) :
    ∃ π, KCtx T s π ∧ ((s.trig = none ∧ s.ts = I.a c.y ∧ π = c.x) ∨
      (∃ tp, s.trig = some tp ∧ s.ts = T.q tp + 1 ∧ π = T.par tp ∧ inCW I tp = true)) := by
  obtain ⟨H, hvc, hci, hnp, hcase⟩ := hk
  rcases hcase with ⟨ht, hts⟩ | ⟨tp, ht, hts⟩
  · have hpy := (T.C_win c.y T.y_C).1
    have hθ : levTgt c s = I.a c.y := by
      unfold levTgt; rw [ht]; simp only; rw [H.pre c.y, ite_eq_right (by omega)]
    refine ⟨c.x, ⟨H, hvc, hci, hnp, hts ▸ T.BB_init, hts ▸ T.top_init, T.x_P, lev_aI T s H ht hts,
      by omega, by omega⟩, Or.inl ⟨ht, hts, rfl⟩⟩
  · obtain ⟨htC, hpP⟩ := H.trig tp ht
    have hpw := (T.C_win tp htC).1
    have := T.p_lt_q tp
    have hθ : levTgt c s = T.p tp := by
      unfold levTgt; rw [ht]; simp only; rw [H.pre tp, ite_eq_left (by omega)]
    refine ⟨T.par tp, ⟨H, hvc, hci, hnp, hts ▸ T.BB_afterBR tp htC hpP, hts ▸ T.top_afterBR tp htC, hpP,
      lev_aR T s H tp ht hts hnp, by omega, by omega⟩, Or.inr ⟨tp, ht, hts, rfl, htC⟩⟩

/-- the anchor read by `rev(ev - 1)` -/
theorem anchor_ok (s : DS W) (π : W) (K : KCtx T s π)
    (hcase : (s.trig = none ∧ s.ts = I.a c.y ∧ π = c.x) ∨
      (∃ tp, s.trig = some tp ∧ s.ts = T.q tp + 1 ∧ π = T.par tp ∧ inCW I tp = true))
    (ts' q' : W) (hq' : T.par ts' = q') (htv : ts' ∈ s.vc) (hqP : inCW I q' = false)
    (hcls : (T.g q' ≤ s.ts ∧ q' = π ∧ T.p ts' = s.ts) ∨ (s.ts < T.g q' ∧ T.g q' = T.p ts')) :
    (s.rev (lev c s q' - 1) = q' ∧ ∀ w ∈ kidsOf c s.tr q', T.p ts' < T.p w) ∨
    (s.rev (lev c s q' - 1) ≠ q' ∧ s.rev (lev c s q' - 1) ∈ kidsOf c s.tr q' ∧
      T.p (s.rev (lev c s q' - 1)) < T.p ts' ∧
      ∀ w ∈ kidsOf c s.tr q', T.p w < T.p ts' → T.p w ≤ T.p (s.rev (lev c s q' - 1))) := by
  have H := K.H
  have htC := ((H.vc ts').mp htv).1
  have hge := ((H.vc ts').mp htv).2
  have hr := T.C_ne_root ts' htC
  have hk : ts' ∈ T.kids q' := hq' ▸ T.kid_par ts' hr
  have hmemA : ∀ w, w ∈ kidsOf c s.tr q' ↔ w ∈ T.kids q' ∧ plFilt T s w = true := fun w => tree_mem T q' hqP s H w
  -- `t*` is not listed, and every listed vertex differs from it
  have hnA : ∀ w ∈ kidsOf c s.tr q', w ≠ ts' := by
    intro w hw e
    rw [e] at hw
    have := plist_C_late T s H K.np q' hqP ts' hw htC
    omega
  rcases hcls with ⟨hg, hqπ, hpt⟩ | ⟨hg, hgp⟩
  · -- class (a): `q* = π`, entered at `ts`
    have hev : lev c s q' = s.ts := by rw [hqπ]; exact K.levπ
    rcases hcase with ⟨_, hts, hπ⟩ | ⟨tp, htr, hts, hπ, htpC⟩
    · -- at the window start: `x`'s anchor
      have hqx : q' = c.x := hqπ.trans hπ
      have hgx := T.g_x
      rcases T.g_anchor c.x T.x_P with ⟨h1, hnb⟩ | ⟨c', hc', hcP, hca, hcg, hlast⟩
      · left
        have hv : s.rev (lev c s q' - 1) = q' := by
          rw [hev, hqx, hts, ← hgx, h1, Nat.add_sub_cancel]
          exact H.revP c.x (by rw [hts, ← hgx, h1]; omega)
        refine ⟨hv, fun w hw => ?_⟩
        obtain ⟨hwK, _⟩ := (hmemA w).mp hw
        rw [hqx] at hwK
        have hwP : inCW I w = false := by
          cases hC : inCW I w with
          | false => rfl
          | true =>
            have := plist_C_late T s H K.np q' hqP w hw hC
            have := (T.C_win w hC).1; omega
        have := hnb w hwK hwP
        have hne : T.p w ≠ T.p ts' := fun e => hnA w hw (T.p_inj _ _ e)
        by_cases h : T.p w < I.a c.y
        · have := T.p_early w h; omega
        · omega
      · right
        rw [hgx] at hcg
        have hpc := T.early_p c' hca
        have hv : s.rev (lev c s q' - 1) = c' := by
          rw [hev, hts, hcg, Nat.add_sub_cancel]
          exact H.revQ c' (by rw [hts, hcg]; omega)
        rw [hv]
        have hc'K : c' ∈ T.kids q' := by rw [hqx]; exact hc'
        refine ⟨fun e => by have := (T.kid_in _ _ hc'K).1; rw [e] at this; exact Nat.lt_irrefl _ this,
          (hmemA c').mpr ⟨hc'K, by unfold plFilt; simp [hcP]⟩, by have := T.p_lt_q c'; omega, ?_⟩
        intro w hw hwt
        obtain ⟨hwK, _⟩ := (hmemA w).mp hw
        have hwP : inCW I w = false := by
          cases hC : inCW I w with
          | false => rfl
          | true => have := (T.C_win w hC).1; omega
        have hpa := T.p_early w (by omega)
        rw [hqx] at hwK
        have := hlast w hwK hwP (by omega)
        omega
    · -- right after the block of `tp`: the anchor is `tp`
      right
      have hqtp : q' = T.par tp := hqπ.trans hπ
      have hv : s.rev (lev c s q' - 1) = tp := by
        rw [hev, hts, Nat.add_sub_cancel]
        exact H.revQ tp (by omega)
      rw [hv]
      have htpK : tp ∈ T.kids q' := by rw [hqtp]; exact T.kid_par tp (T.C_ne_root tp htpC)
      have := T.p_lt_q tp
      refine ⟨fun e => by have := (T.kid_in _ _ htpK).1; rw [e] at this; exact Nat.lt_irrefl _ this,
        (hmemA tp).mpr ⟨htpK, by unfold plFilt; simp [show T.p tp < s.ts by omega]⟩, by omega, ?_⟩
      intro w hw hwt
      obtain ⟨hwK, _⟩ := (hmemA w).mp hw
      by_cases h : T.p tp < T.p w
      · have := T.sib q' tp w htpK hwK h; omega
      · omega
  · -- classes (b)/(c): read the anchor event off `anchor_bc`
    have he : s.ts < T.e q' := by
      have := (T.root_rng _ ts' hqP hk htC).2; have := T.p_lt_q ts'; omega
    obtain ⟨e, heP, heW, heJ, het, hef⟩ := anchor_bc T s H K.np K.θ1 K.θ2 q' hqP hg he
    rcases T.g_anchor q' hqP with ⟨h1, hnb⟩ | ⟨c', hc', hcP, hca, hcg, hlast⟩
    · -- class (c): `rev(a q*) = q*`, so `t*` goes first
      left
      have h0 : timeOf T.p T.q (q', false) = T.p q' := rfl
      have he' : e = (q', false) := T.timeOf_inj _ _ (by omega)
      rw [he'] at heJ
      change lev c s q' = I.a q' + 1 at heJ
      have hv : s.rev (lev c s q' - 1) = q' := by
        rw [heJ, Nat.add_sub_cancel]
        exact H.revA q' (by have := T.p_le_a q' hqP; omega)
      refine ⟨hv, fun w hw => ?_⟩
      obtain ⟨hwK, _⟩ := (hmemA w).mp hw
      have := (T.kid_in q' w hwK).1
      have hne : T.p w ≠ T.p ts' := fun e => hnA w hw (T.p_inj _ _ e)
      omega
    · -- class (b): `rev(b c') = c'`, so `t*` goes right behind `c'`
      right
      have h0 : timeOf T.p T.q (c', true) = T.q c' := rfl
      have he' : e = (c', true) := T.timeOf_inj _ _ (by omega)
      rw [he'] at heJ
      change lev c s q' = I.b c' + 1 at heJ
      have hpc := T.early_p c' hca
      have hqb := T.q_le_b c' hcP
      have hv : s.rev (lev c s q' - 1) = c' := by
        rw [heJ, Nat.add_sub_cancel]
        exact H.revB c' (by omega)
      rw [hv]
      have := T.p_lt_q c'
      refine ⟨fun e => by have := (T.kid_in _ _ hc').1; rw [e] at this; exact Nat.lt_irrefl _ this,
        (hmemA c').mpr ⟨hc', by unfold plFilt; simp [hcP]⟩, by omega, ?_⟩
      intro w hw hwt
      obtain ⟨hwK, _⟩ := (hmemA w).mp hw
      have hwP := plist_P T s H K.np q' hqP hg w hw
      by_cases ha : I.a w < I.a c.y
      · have := T.early_p w ha
        have := hlast w hwK hwP ha
        omega
      · have := T.after_late q' w hqP hwK hwP (by omega)
        have := (T.root_rng _ ts' hqP hk htC).2
        have := T.p_lt_q ts'
        omega

/-- the new trigger joins the `P`-list filter -/
theorem plFilt_ln (s : DS W) (hnp : ∀ t, s.trig = some t → t ∉ s.vc) (ev : Nat) (p t : W)
    (htv : t ∈ s.vc) (w : W) : plFilt T (lnState c s ev p t) w = (plFilt T s w || decide (w = t)) := by
  show (!inCW I w || decide (T.p w < s.ts) || (decide (some t = some w) && decide (w ∈ s.vc))) =
    ((!inCW I w || decide (T.p w < s.ts) || (decide (s.trig = some w) && decide (w ∈ s.vc))) || decide (w = t))
  have h3 : (decide (s.trig = some w) && decide (w ∈ s.vc)) = false := by
    by_cases ht : s.trig = some w
    · simp [ht, hnp w ht]
    · simp [ht]
  rw [h3]
  by_cases e : w = t
  · subst e; simp [htv]
  · have : (some t = some w) = False := by simp; exact fun h => e h.symm
    simp [this, e]

/-- the new list of `q*` is the GI5 filter with the new trigger -/
theorem plist_ln (s : DS W) (π : W) (K : KCtx T s π)
    (hcase : (s.trig = none ∧ s.ts = I.a c.y ∧ π = c.x) ∨
      (∃ tp, s.trig = some tp ∧ s.ts = T.q tp + 1 ∧ π = T.par tp ∧ inCW I tp = true))
    (ts' : W) (htv : ts' ∈ s.vc) (hqP : inCW I (T.par ts') = false)
    (hcls : (T.g (T.par ts') ≤ s.ts ∧ T.par ts' = π ∧ T.p ts' = s.ts) ∨
       (s.ts < T.g (T.par ts') ∧ T.g (T.par ts') = T.p ts')) :
    kidsOf c (lnTree c s (lev c s (T.par ts')) (T.par ts') ts') (T.par ts') =
      (T.kids (T.par ts')).filter (plFilt T (lnState c s (lev c s (T.par ts')) (T.par ts') ts')) := by
  have H := K.H
  have htC := ((H.vc ts').mp htv).1
  have hk := T.kid_par ts' (T.C_ne_root ts' htC)
  have hnot : ts' ∉ kidsOf c s.tr (T.par ts') := by
    intro m
    have := plist_C_late T s H K.np _ hqP ts' m htC
    have := ((H.vc ts').mp htv).2
    omega
  have hft : plFilt T s ts' = false := by
    cases h : plFilt T s ts' with
    | false => rfl
    | true => exact absurd ((tree_mem T _ hqP s H ts').mpr ⟨hk, h⟩) hnot
  have hfilt : (T.kids (T.par ts')).filter (plFilt T (lnState c s (lev c s (T.par ts')) (T.par ts') ts')) =
      (T.kids (T.par ts')).filter (fun w => plFilt T s w || decide (w = ts')) :=
    List.filter_congr (fun w _ => plFilt_ln T s K.np _ _ ts' htv w)
  rw [hfilt, kidsOf_lnTree_p, kidsOf_relocBase c s.tr ts' _ hnot]
  have hA := H.plist _ hqP
  rcases anchor_ok T s π K hcase ts' (T.par ts') rfl htv hqP hcls with ⟨hv, hfront⟩ | ⟨hv, hvA, hvt, hlast⟩
  · rw [ite_eq_left hv, hA]
    rw [hA] at hfront
    exact (insert_front T.p (plFilt T s) ts' _ (T.kids_sorted _) hk hft hfront).symm
  · rw [ite_eq_right hv, hA]
    rw [hA] at hvA hlast
    exact (insert_after T.p (plFilt T s) ts' _ _ (T.kids_sorted _) (fun w _ e => T.p_inj _ _ e) hk hft hvA hvt
      hlast).symm

end

end LNF.Reducible.DfsDel
