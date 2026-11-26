module

public import Dom.Decremental.TreeList

/-! `SGL-TREE-MEET`: the initial state, progress, and the terminal state (round D09, part 6).

* `tinv_init` -- the initial state satisfies the invariant;
* `tprogress` -- a nonempty worklist always has a next pop (the deepest common ancestors exist because the
  live forest is rooted);
* `trun_inv` -- the invariant holds along every run;
* `tree_final` -- **partial correctness**: in a state with an empty worklist every affected vertex is resolved,
  its chain is exactly its set of true post-deletion dominators, and its parent is its immediate dominator
  `IDom G' r (par c) c`.

The terminal argument needs only `sat` (the equation holds as `Le (val c) (Fo val c)`) and `above` (soundness):
the classical `fixed_eq_tgt` also assumed `red`, which fails for tree-iterative states, where a vertex may sit
*above* the deepest common ancestor of its images.  `fixed_eq_tgt'` removes it. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

variable {C : Ctx n}

/-- At a post-fixed point the value of a resolved vertex satisfies its equation (no `red` needed). -/
theorem fp_c' {val : Fin n → Option (Fin n → Prop)} {c : Fin n} (sat : Le (val c) (C.Fo val c)) :
    ∀ d, toSet (val c) d → d = c ∨ ∀ q, C.Pred c q → C.Res val q → C.Ext val q d := by
  by_cases hex : ∃ q, C.Pred c q ∧ C.Res val q
  · obtain ⟨q, hq, hr⟩ := hex
    have hFo := Fo_of_pred hq hr
    cases hv : val c with
    | none =>
      exfalso
      rw [hv, hFo] at sat
      exact (sat : False)
    | some s =>
      intro d hd
      rw [hv, hFo] at sat
      exact sat d hd
  · intro d _
    exact Or.inr fun q hq hr => absurd ⟨q, hq, hr⟩ hex

/-- `final_le` for a post-fixed point (`sat` and `above` only). -/
theorem final_le' {val : Fin n → Option (Fin n → Prop)}
    (sat : ∀ c, C.Aff c → Le (val c) (C.Fo val c))
    (above : ∀ c, C.Aff c → Le (C.Tgt c) (val c)) :
    ∀ w, C.Aff w → ∃ s, val w = some s ∧ ∀ d, s d → Dom C.G' C.r d w := by
  have hroot : ∀ d, C.Vs val C.r d → d = C.r := by
    intro d h
    unfold Ctx.Vs at h
    rw [top_root] at h
    exact dom_root_eq h
  have hstep : ∀ v, v ≠ C.r → Reach C.G' C.r v → ∀ d, C.Vs val v d →
      d = v ∨ ∀ p, C.G' p v → Reach C.G' C.r p → C.Vs val p d := by
    intro v hvr hrv d hVs
    unfold Ctx.Vs at hVs
    cases hvt : C.top v with
    | none =>
      rw [hvt] at hVs
      rcases (dom_eq hvr hrv).mp hVs with h | h
      · exact Or.inl h
      · exact Or.inr fun p e hp => vs_of_dom above hp (h p e hp)
    | some c =>
      rw [hvt] at hVs
      dsimp only at hVs
      obtain ⟨hAc, hcv⟩ := (C.top_spec v c).mp hvt
      by_cases hvc : v = c
      · subst hvc
        rcases hVs with ⟨h1, h2⟩ | h
        · exact Or.inl (dom_antisymm h2 h1)
        · rcases fp_c' (sat v hAc) d h with hd | hall
          · exact Or.inl hd
          · exact Or.inr fun p e hp => vs_of_ext hp (hall p ⟨e, hp⟩)
      · have hpt : ∀ p, C.G' p v → Reach C.G' C.r p → C.top p = some c := by
          intro p e hp
          exact (C.top_spec p c).mpr ⟨hAc, entry hcv hvc (C.hsub _ _ e) (reachG_of_G' hp)⟩
        rcases hVs with ⟨h1, h2⟩ | h
        · have hrvG : Reach C.G C.r v := reachG_of_G' hrv
          rcases (dom_eq hvr hrvG).mp h2 with h | h
          · exact Or.inl h
          · refine Or.inr fun p e hp => ?_
            unfold Ctx.Vs
            rw [hpt p e hp]
            exact Or.inl ⟨h1, h p (C.hsub _ _ e) (reachG_of_G' hp)⟩
        · refine Or.inr fun p e hp => ?_
          unfold Ctx.Vs
          rw [hpt p e hp]
          exact Or.inr h
  intro w hw
  have hk := C.hAff w hw
  have hrw : Reach C.G' C.r w := reachG'_of_G hk.2.1.reach
  have hres := resolved sat hrw
  have hwt : C.top w = some w := (C.top_spec w w).mpr ⟨hw, dom_self hk.2.1.reach⟩
  unfold Ctx.Res at hres
  rw [hwt] at hres
  cases hv : val w with
  | none => exact absurd hv hres
  | some s =>
    refine ⟨s, rfl, fun d hd => ?_⟩
    refine val_le_dom (C.Vs val) hroot hstep hrw ?_
    unfold Ctx.Vs
    rw [hwt]
    exact Or.inr (by rw [hv]; exact hd)

/-- **`val = Tgt` for a post-fixed point above the true solution.** -/
theorem fixed_eq_tgt' {val : Fin n → Option (Fin n → Prop)}
    (sat : ∀ c, C.Aff c → Le (val c) (C.Fo val c))
    (above : ∀ c, C.Aff c → Le (C.Tgt c) (val c)) {w : Fin n} (hw : C.Aff w) :
    ∃ s, val w = some s ∧ ∀ d, s d ↔ Dom C.G' C.r d w := by
  obtain ⟨s, hs, hle⟩ := final_le' sat above w hw
  refine ⟨s, hs, fun d => ⟨hle d, fun hd => ?_⟩⟩
  have := above w hw
  rw [hs] at this
  exact this d hd

/-! ### The initial state -/

theorem top_z : C.top C.z = none := by
  cases h : C.top C.z with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨hc, hcz⟩ := (C.top_spec _ c).mp h
    have hk := C.hAff c hc
    exact hk.1 (dom_antisymm hk.2.1 hcz)

theorem z_reach : Reach C.G C.r C.z := C.hz

theorem tinit_z_anc {d : Fin n} : C.lAnc (tinit C) C.z d ↔ Dom C.G C.r d C.z :=
  static_top (tinit C) _ C.z rfl top_z z_reach d

theorem tinit_ok : Rooted (C.lp (tinit C)) C.r where
  fix := by rw [lp_na _ not_aff_root]; exact opar_root
  reach v := by
    by_cases hv : Reach C.G C.r v
    · cases ht : C.top v with
      | none => exact (static_top (tinit C) _ v rfl ht hv C.r).mpr (dom_root hv)
      | some c =>
        have hc := ((C.top_spec v c).mp ht).1
        refine (static_block (tinit C) _ v c rfl ht C.r).mpr (Or.inr ?_)
        exact lAnc_trans (lAnc_par (tinit C) hc) (tinit_z_anc.mpr (dom_root z_reach))
    · have hna : ¬ C.Aff v := fun h => hv (aff_reach h)
      exact Anc.of_step (by
        have : C.lp (tinit C) v = C.r := by rw [lp_na _ hna]; exact opar_unreach hv
        rw [this]
        exact Anc.refl _ _)

theorem tinit_unres : ∀ a, C.Aff a → ¬ (tinit C).chg a →
    (tinit C).par a = C.z ∧ ∀ v, C.lAnc (tinit C) v a → Dom C.G C.r a v := by
  intro a hA _
  refine ⟨rfl, fun v hv => ?_⟩
  by_cases hr : Reach C.G C.r v
  · cases ht : C.top v with
    | none => exact (static_top (tinit C) _ v rfl ht hr a).mp hv
    | some c =>
      obtain ⟨hc, hcv⟩ := (C.top_spec v c).mp ht
      rcases (static_block (tinit C) _ v c rfl ht a).mp hv with ⟨_, h2⟩ | h
      · exact h2
      · rcases lAnc_aff_cases hc h with e | h'
        · rw [e]; exact hcv
        · exfalso
          have h3 : Dom C.G C.r a C.z := tinit_z_anc.mp h'
          have hk := C.hAff a hA
          exact hk.1 (dom_antisymm hk.2.1 h3)
  · exfalso
    have hna : ¬ C.Aff v := fun h => hr (aff_reach h)
    rcases (lAnc_iff (C := C) (tinit C)).mp hv with e | h'
    · exact hr (e ▸ aff_reach hA)
    · rw [lp_na _ hna, opar_unreach hr] at h'
      have := (anc_fix (f := C.lp (tinit C)) (v := C.r) (d := a) (by rw [lp_na _ not_aff_root]; exact opar_root)).mp h'
      exact aff_ne_root hA this

/-- **The initial state satisfies the invariant.** -/
theorem tinv_init : TInv C (tinit C) where
  ok := tinit_ok
  vr := fun a ha => ha.elim
  unres := tinit_unres
  k3 := fun c _ hc => hc.elim
  ds := fun _ _ _ _ _ hc => hc.elim
  listu := fun a hA _ _ => hA
  listp := fun a _ hc => hc.elim
  wla := fun a ha => ha

/-! ### Progress -/

theorem exists_cand {s : TS n} (hI : TInv C s) {w : Fin n} (himg : ∃ q, C.Img s w q) :
    ∃ t, C.Cand s w t := by
  obtain ⟨t, h1, h2⟩ := hI.ok.exists_deepest (fun q => C.Img s w q) himg
  exact ⟨t, himg, h1, h2⟩

/-- **Progress.**  A listed vertex can always be popped. -/
theorem tprogress {s : TS n} (hI : TInv C s) {w : Fin n} (hw : s.wl w) :
    ∃ s' b, TStep C s s' b := by
  by_cases himg : ∃ q, C.Img s w q
  · obtain ⟨t, hc⟩ := exists_cand hI himg
    by_cases hch : s.chg w
    · obtain ⟨u, hu⟩ := hI.ok.exists_meet t (s.par w)
      have hm : C.MCand s w u := ⟨t, hc, fun _ => hu, fun h' => absurd hch h'⟩
      by_cases he : u = s.par w
      · exact ⟨_, _, TStep.same s w u hw hm hch he⟩
      · exact ⟨_, _, TStep.act s w u hw hm (Or.inr he)⟩
    · have hm : C.MCand s w t := ⟨t, hc, fun h' => absurd h' hch, fun _ => rfl⟩
      exact ⟨_, _, TStep.act s w t hw hm (Or.inl hch)⟩
  · exact ⟨_, _, TStep.skip s w hw (fun q hq => himg ⟨q, hq⟩)⟩

/-- **The invariant holds along every run.** -/
theorem trun_inv {s s' : TS n} {p a : Nat} (hI : TInv C s) (r : TRun C s p a s') : TInv C s' := by
  induction r with
  | nil => exact hI
  | snoc _ st ih => exact tinv_step ih st

/-! ### The terminal state -/

/-- **Partial correctness.**  When the worklist is empty every affected vertex is resolved, its chain is its
set of true dominators, and its live parent is its immediate dominator. -/
theorem tree_final {s : TS n} (hI : TInv C s) (he : ∀ i, ¬ s.wl i) :
    (∀ c, C.Aff c → s.chg c) ∧ (∀ c, C.Aff c → ∀ d, C.lAnc s c d ↔ Dom C.G' C.r d c) ∧
      ∀ c, C.Aff c → IDom C.G' C.r (s.par c) c := by
  have hpost : ∀ a, C.Aff a → s.chg a → C.Post s a := fun a hA hc =>
    Classical.byContradiction fun hn => he a (hI.listp a hA hc hn)
  have hFo_none : ∀ c, ¬ (∃ q, C.Pred c q ∧ C.Res (C.tval s) q) → C.Fo (C.tval s) c = none := by
    intro c hex
    unfold Ctx.Fo
    simp only [hex, ↓reduceIte]
  have hsat : ∀ c, C.Aff c → Le (C.tval s c) (C.Fo (C.tval s) c) := by
    intro c hA
    by_cases hch : s.chg c
    · rw [tval_chg s hch]
      by_cases hex : ∃ q, C.Pred c q ∧ C.Res (C.tval s) q
      · obtain ⟨q0, hq0, hr0⟩ := hex
        rw [Fo_of_pred hq0 hr0]
        intro d hd
        rcases lAnc_aff_cases hA hd with rfl | hd'
        · exact Or.inl rfl
        · refine Or.inr fun q hq hr => ?_
          exact (ext_tval s (reachG_of_G' hq.2) hr).mpr
            (lAnc_trans (hpost c hA hch q ⟨hq, hr⟩) hd')
      · rw [hFo_none c hex]
        exact Le.none_right _
    · rw [tval_nchg s hch]
      have hex : ¬ ∃ q, C.Pred c q ∧ C.Res (C.tval s) q := fun hex =>
        he c (hI.listu c hA hch (by obtain ⟨q, hq, hr⟩ := hex; exact ⟨q, hq, hr⟩))
      rw [hFo_none c hex]
      exact Le.refl _
  have hres : ∀ q, Reach C.G' C.r q → C.Res (C.tval s) q := fun q hq => resolved hsat hq
  have hchg : ∀ c, C.Aff c → s.chg c := by
    intro c hA
    exact (res_iff s).mp (hres c (aff_reach' hA)) c (top_aff hA)
  have hanc : ∀ c, C.Aff c → ∀ d, C.lAnc s c d ↔ Dom C.G' C.r d c := by
    intro c hA d
    have habove : ∀ c, C.Aff c → Le (C.Tgt c) (C.tval s c) := by
      intro c hc
      rw [tval_chg s (hchg c hc)]
      exact fun d hd => hI.k3 c hc (hchg c hc) d hd
    obtain ⟨S, hS, hSd⟩ := fixed_eq_tgt' hsat habove hA
    rw [tval_chg s (hchg c hA)] at hS
    have := Option.some.inj hS
    subst this
    exact hSd d
  refine ⟨hchg, hanc, fun c hc => ?_⟩
  have hpc : s.par c ≠ c := fun e =>
    aff_ne_root hc (hI.ok.self_of_fix (by rw [lp_aff s hc]; exact e))
  have hdpc : Dom C.G' C.r (s.par c) c := (hanc c hc _).mp (lAnc_par s hc)
  refine ⟨hpc, hdpc, fun e hec hde => ?_⟩
  have hce : C.lAnc s c e := (hanc c hc e).mpr hde
  have hpe : C.lAnc s (s.par c) e := (lAnc_aff_cases hc hce).resolve_left hec
  have hrp : Reach C.G' C.r (s.par c) := hdpc.reach_left
  have hext : C.Ext (C.tval s) (s.par c) e :=
    (ext_tval s (reachG_of_G' hrp) (hres _ hrp)).mpr hpe
  have hle : ∀ c', C.Aff c' → Le (C.tval s c') (C.Tgt c') := by
    intro c' h'
    rw [tval_chg s (hchg c' h')]
    exact fun d hd => (hanc c' h' d).mp hd
  exact (ext_tgt hrp).mp (ext_mono hle (res_tgt _) hext)

end Ctx

end

end Dec

end Dom
