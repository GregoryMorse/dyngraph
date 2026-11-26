module

public import Dom.Decremental.TreeModel

/-! `SGL-TREE-MEET`: the lower-bound invariants and one act (round D09, part 4).

`TInv C s` collects what every reachable state satisfies:

* `ok` -- the live parent function is a rooted forest (acyclic);
* `vr` -- a resolved vertex has a fully resolved chain;
* `unres` -- an unresolved `a` still hangs under `z`, and only vertices of its old block are below it;
* `k3` -- *soundness*: the true post-deletion dominators of a resolved affected vertex are on its chain;
* `ds` -- *dominator-subset*: a true dominator `d` of `v`, `v` below a resolved `w'`, that is not itself
  on the path from `v` up to `w'`, dominates `w'`;
* `listu`, `listp`, `wla` -- the worklist invariants (the next file).

This file proves that **an act preserves** `ok`, `vr`, `unres`, `k3` and `ds` (`ActOK.*'`), with the
rehang lemma of `Anc.lean` and the static chain lemmas of `TreeModel.lean`.  The target `u` of an act is the
meet target of the repaired rule, which is what makes the act acyclic (`ActOK.acyc`) without any ordering
argument. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

/-- The loop invariant. -/
structure TInv (C : Ctx n) (s : TS n) : Prop where
  ok : Rooted (C.lp s) C.r
  vr : C.VR s
  unres : ∀ a, C.Aff a → ¬ s.chg a → s.par a = C.z ∧ ∀ v, C.lAnc s v a → Dom C.G C.r a v
  k3 : C.K3 s
  ds : ∀ w' v, C.Aff w' → C.Aff v → s.chg w' → s.chg v → C.lAnc s v w' →
    ∀ d, Dom C.G' C.r d v → ¬ C.lAnc s d w' → Dom C.G' C.r d w'
  listu : ∀ a, C.Aff a → ¬ s.chg a → (∃ q, C.Img s a q) → s.wl a
  listp : ∀ a, C.Aff a → s.chg a → ¬ C.Post s a → s.wl a
  wla : ∀ a, s.wl a → C.Aff a

namespace Ctx

/-- The hypotheses of an act of the popped `w` with target `u`. -/
structure ActOK (C : Ctx n) (s : TS n) (w u : Fin n) : Prop where
  inv : TInv C s
  wl : s.wl w
  m : C.MCand s w u
  ne : ¬ s.chg w ∨ u ≠ s.par w

variable {C : Ctx n} {s : TS n} {w u v d : Fin n}

theorem chg_hang {a : Fin n} : (hangSt s w u).chg a ↔ s.chg a ∨ a = w := Iff.rfl

theorem par_hang_w : (hangSt s w u).par w = u := by simp [hangSt]

theorem par_hang_ne {a : Fin n} (h : a ≠ w) : (hangSt s w u).par a = s.par a := by simp [hangSt, h]

theorem lp_hang (s : TS n) (hw : C.Aff w) (u : Fin n) : C.lp (hangSt s w u) = hang (C.lp s) w u := by
  funext v
  by_cases hv : v = w
  · subst hv
    rw [lp_aff _ hw, hang_w]
    exact par_hang_w
  · rw [hang_ne u hv]
    by_cases hA : C.Aff v
    · rw [lp_aff _ hA, lp_aff _ hA]
      exact par_hang_ne hv
    · rw [lp_na _ hA, lp_na _ hA]

theorem lAnc_hang_off (hw : C.Aff w) (h : ¬ C.lAnc s v w) :
    C.lAnc (hangSt s w u) v d ↔ C.lAnc s v d := by
  unfold lAnc
  rw [lp_hang s hw u]
  exact anc_hang_off h

theorem lAnc_hang_w (hw : C.Aff w) (hu : ¬ C.lAnc s u w) :
    C.lAnc (hangSt s w u) w d ↔ d = w ∨ C.lAnc s u d := by
  unfold lAnc
  rw [lp_hang s hw u]
  exact anc_hang_w hu

theorem lAnc_hang_on (R : Rooted (C.lp s) C.r) (hw : C.Aff w) (hu : ¬ C.lAnc s u w)
    (hv : C.lAnc s v w) :
    C.lAnc (hangSt s w u) v d ↔ (C.lAnc s v d ∧ C.lAnc s d w) ∨ C.lAnc s u d := by
  unfold lAnc
  rw [lp_hang s hw u]
  exact anc_hang_on R hu v hv d

namespace ActOK

variable (h : ActOK C s w u)
include h

theorem aff : C.Aff w := h.inv.wla w h.wl

theorem u_img {q : Fin n} (hq : C.Img s w q) : C.lAnc s q u := by
  obtain ⟨t, hc, h1, h2⟩ := h.m
  by_cases hch : s.chg w
  · exact lAnc_trans (hc.2.1 q hq) (h1 hch).1
  · rw [h2 hch]
    exact hc.2.1 q hq

theorem u_valid {b : Fin n} (hb : C.Aff b) (hub : C.lAnc s u b) : s.chg b := by
  obtain ⟨t, hc, _⟩ := h.m
  obtain ⟨q, hq⟩ := hc.1
  exact valid_of_res h.inv.vr (reachG_of_G' hq.1.2) hq.2 hb (lAnc_trans (h.u_img hq) hub)

theorem first_X (hn : ¬ s.chg w) {v : Fin n} (hv : C.lAnc s v w) : Dom C.G C.r w v :=
  ((h.inv.unres w h.aff hn).2 v hv)

theorem first_aff (hn : ¬ s.chg w) {v : Fin n} (hv : C.lAnc s v w) (hA : C.Aff v) : v = w :=
  (aff_dom_eq h.aff hA (h.first_X hn hv)).symm

theorem first_top (hn : ¬ s.chg w) {q : Fin n} (hq : C.lAnc s q w) : C.top q = some w :=
  (C.top_spec q w).mpr ⟨h.aff, h.first_X hn hq⟩

/-- **Acyclicity of an act** (the repaired rule never closes a cycle). -/
theorem acyc : ¬ C.lAnc s u w := by
  intro hu
  have hA := h.aff
  by_cases hch : s.chg w
  · obtain ⟨t, hc, h1, h2⟩ := h.m
    have hmeet := h1 hch
    have hne : u ≠ s.par w := h.ne.resolve_left (fun hn => hn hch)
    have a1 : C.lAnc s (s.par w) u := hmeet.2.1
    have a2 : C.lAnc s w (s.par w) := lAnc_par s hA
    have hpw : s.par w = w := h.inv.ok.antisymm (lAnc_trans a1 hu) a2
    rw [hpw] at a1 hne
    exact hne (h.inv.ok.antisymm hu a1)
  · obtain ⟨t, hc, h1, h2⟩ := h.m
    obtain ⟨q, hq⟩ := hc.1
    have hqw : C.lAnc s q w := lAnc_trans (h.u_img hq) hu
    have hdom := (h.inv.unres w hA hch).2 q hqw
    have htop : C.top q = some w := (C.top_spec q w).mpr ⟨hA, hdom⟩
    exact hch ((res_iff s).mp hq.2 w htop)

theorem star_t {t : Fin n} (hc : C.Cand s w t) (hd : Dom C.G' C.r d w) (hdw : d ≠ w) : C.lAnc s t d := by
  refine hc.2.2 d fun q hq => ?_
  have hall := ((dom_eq (aff_ne_root h.aff) (aff_reach' h.aff)).mp hd).resolve_left hdw
  exact k3_static h.inv.k3 hq.1.2 hq.2 (hall q hq.1.1 hq.1.2)

/-- **The key fact `(*)`:** a true dominator of `w` other than `w` is on the chain of the target. -/
theorem star_u (hd : Dom C.G' C.r d w) (hdw : d ≠ w) : C.lAnc s u d := by
  obtain ⟨t, hc, h1, h2⟩ := h.m
  have ht := h.star_t hc hd hdw
  by_cases hch : s.chg w
  · have hmeet := h1 hch
    have hw := h.inv.k3 w h.aff hch d hd
    have hp : C.lAnc s (s.par w) d := (lAnc_aff_cases h.aff hw).resolve_left hdw
    exact hmeet.2.2 d ht hp
  · rw [h2 hch]
    exact ht

/-! ### Preservation by an act -/

theorem ok' : Rooted (C.lp (hangSt s w u)) C.r := by
  rw [lp_hang s h.aff u]
  exact h.inv.ok.hang (aff_ne_root h.aff) h.acyc

theorem vr' : C.VR (hangSt s w u) := by
  intro a ha b hb hab
  rw [chg_hang] at ha ⊢
  by_cases haw : C.lAnc s a w
  · rcases (lAnc_hang_on h.inv.ok h.aff h.acyc haw).mp hab with ⟨h1, h2⟩ | h1
    · by_cases hch : s.chg w
      · have ha' : s.chg a := ha.elim id (fun e => by rw [e]; exact hch)
        exact Or.inl (h.inv.vr a ha' b hb h1)
      · exact Or.inr (h.first_aff hch h2 hb)
    · exact Or.inl (h.u_valid hb h1)
  · have haw' : a ≠ w := fun e => haw (by rw [e]; exact lAnc_refl s w)
    exact Or.inl (h.inv.vr a (ha.resolve_right haw') b hb ((lAnc_hang_off h.aff haw).mp hab))

theorem unres' : ∀ a, C.Aff a → ¬ (hangSt s w u).chg a →
    (hangSt s w u).par a = C.z ∧ ∀ v, C.lAnc (hangSt s w u) v a → Dom C.G C.r a v := by
  intro a hA hn
  rw [chg_hang] at hn
  have hn1 : ¬ s.chg a := fun e => hn (Or.inl e)
  have hn2 : a ≠ w := fun e => hn (Or.inr e)
  obtain ⟨hz, hX⟩ := h.inv.unres a hA hn1
  refine ⟨by rw [par_hang_ne hn2]; exact hz, fun v hv => ?_⟩
  by_cases hvw : C.lAnc s v w
  · rcases (lAnc_hang_on h.inv.ok h.aff h.acyc hvw).mp hv with ⟨h1, _⟩ | h1
    · exact hX v h1
    · exact absurd (h.u_valid hA h1) hn1
  · exact hX v ((lAnc_hang_off h.aff hvw).mp hv)

theorem k3' : C.K3 (hangSt s w u) := by
  intro c hc hch d hd
  rw [chg_hang] at hch
  by_cases hcw : c = w
  · subst hcw
    rw [lAnc_hang_w h.aff h.acyc]
    by_cases hdc : d = c
    · exact Or.inl hdc
    · exact Or.inr (h.star_u hd hdc)
  · by_cases hX : C.lAnc s c w
    · have hchc : s.chg c := hch.resolve_right hcw
      have hchw : s.chg w := by
        by_cases hchw : s.chg w
        · exact hchw
        · exact absurd (h.first_aff hchw hX hc) hcw
      rw [lAnc_hang_on h.inv.ok h.aff h.acyc hX]
      have hk := h.inv.k3 c hc hchc d hd
      by_cases hdw : C.lAnc s d w
      · exact Or.inl ⟨hk, hdw⟩
      · have hdw' : Dom C.G' C.r d w := h.inv.ds w c h.aff hc hchw hchc hX d hd hdw
        have hdne : d ≠ w := fun e => hdw (by rw [e]; exact lAnc_refl s w)
        exact Or.inr (h.star_u hdw' hdne)
    · rw [lAnc_hang_off h.aff hX]
      exact h.inv.k3 c hc (hch.resolve_right hcw) d hd

end ActOK

/-- A resolved affected vertex `w'` dominates what any resolved image below it dominates and that is not
below `w'`. -/
theorem ds_static {s : TS n} (hI : TInv C s) {w' q d : Fin n} (hw' : C.Aff w') (hch : s.chg w')
    (hq : Reach C.G' C.r q) (hr : C.Res (C.tval s) q) (hqw : C.lAnc s q w')
    (hd : Dom C.G' C.r d q) (hnd : ¬ C.lAnc s d w') : Dom C.G' C.r d w' := by
  cases ht : C.top q with
  | none =>
    have h1 := (static_top s _ q rfl ht (reachG_of_G' hq) w').mp hqw
    have h2 := (C.top_spec q w').mpr ⟨hw', h1⟩
    rw [ht] at h2
    cases h2
  | some c =>
    have hchc : s.chg c := (res_iff s).mp hr c ht
    obtain ⟨hc, hcq⟩ := (C.top_spec q c).mp ht
    have hlcw : C.lAnc s c w' := by
      rcases (static_block s _ q c rfl ht w').mp hqw with ⟨hd1, _⟩ | hlc
      · rw [aff_dom_eq hc hw' hd1]; exact lAnc_refl s w'
      · exact hlc
    have hsub := C.hblock c q d (C.hAff c hc) hcq hq
    rcases hsub.mp hd with h1 | ⟨h2, h3⟩
    · by_cases hcw' : c = w'
      · rw [← hcw']; exact h1
      · exact hI.ds w' c hw' hc hch hchc hlcw d h1 hnd
    · exfalso
      apply hnd
      have htd : C.top d = some c := (C.top_spec d c).mpr ⟨hc, h2⟩
      have hdc : C.lAnc s d c := (static_block s _ d c rfl htd c).mpr (Or.inr (lAnc_refl s c))
      exact lAnc_trans hdc hlcw

namespace ActOK

variable (h : ActOK C s w u)
include h

theorem ds' : ∀ w' v, C.Aff w' → C.Aff v → (hangSt s w u).chg w' → (hangSt s w u).chg v →
    C.lAnc (hangSt s w u) v w' → ∀ d, Dom C.G' C.r d v → ¬ C.lAnc (hangSt s w u) d w' →
    Dom C.G' C.r d w' := by
  intro w' v hw' hv hcw' hcv hvw' d hd hnd
  rw [chg_hang] at hcw' hcv
  by_cases hX : C.lAnc s v w
  · by_cases hX' : C.lAnc s w' w
    · by_cases hch : s.chg w
      · have hcv0 : s.chg v := hcv.elim id (fun e => by rw [e]; exact hch)
        have hcw0 : s.chg w' := hcw'.elim id (fun e => by rw [e]; exact hch)
        have h1 := (lAnc_hang_on h.inv.ok h.aff h.acyc hX).mp hvw'
        have hvw0 : C.lAnc s v w' :=
          h1.elim (fun p => p.1) (fun p => absurd (lAnc_trans p hX') h.acyc)
        have hnd0 : ¬ C.lAnc s d w' := fun hdw0 =>
          hnd ((lAnc_hang_on h.inv.ok h.aff h.acyc (lAnc_trans hdw0 hX')).mpr (Or.inl ⟨hdw0, hX'⟩))
        exact h.inv.ds w' v hw' hv hcw0 hcv0 hvw0 d hd hnd0
      · have hvw : v = w := h.first_aff hch hX hv
        have hww : w' = w := h.first_aff hch hX' hw'
        rw [hww]
        rw [hvw] at hd
        exact hd
    · have h1 := (lAnc_hang_on h.inv.ok h.aff h.acyc hX).mp hvw'
      have hu_w' : C.lAnc s u w' := h1.elim (fun p => absurd p.2 hX') id
      have hdX : ¬ C.lAnc s d w := fun hdw =>
        hnd ((lAnc_hang_on h.inv.ok h.aff h.acyc hdw).mpr (Or.inr hu_w'))
      have hdw' : ¬ C.lAnc s d w' := fun hh => hnd ((lAnc_hang_off h.aff hdX).mpr hh)
      have hdne : d ≠ w := fun e => hdX (by rw [e]; exact lAnc_refl s w)
      have hdw : Dom C.G' C.r d w := by
        by_cases hvw : v = w
        · rw [← hvw]; exact hd
        · have hchw : s.chg w := by
            by_cases hchw : s.chg w
            · exact hchw
            · exact absurd (h.first_aff hchw hX hv) hvw
          exact h.inv.ds w v h.aff hv hchw (hcv.resolve_right hvw) hX d hd hdX
      obtain ⟨t, hc, _⟩ := h.m
      obtain ⟨q, hq⟩ := hc.1
      have hdq : Dom C.G' C.r d q :=
        ((dom_eq (aff_ne_root h.aff) (aff_reach' h.aff)).mp hdw).resolve_left hdne q hq.1.1 hq.1.2
      have hqw' : C.lAnc s q w' := lAnc_trans (h.u_img hq) hu_w'
      have hw'w : w' ≠ w := fun e => hX' (by rw [e]; exact lAnc_refl s w)
      exact ds_static h.inv hw' (hcw'.resolve_right hw'w) hq.1.2 hq.2 hqw' hdq hdw'
  · have hvw : v ≠ w := fun e => hX (by rw [e]; exact lAnc_refl s w)
    have hchv : s.chg v := hcv.resolve_right hvw
    have hvw' : C.lAnc s v w' := (lAnc_hang_off h.aff hX).mp hvw'
    have hX' : ¬ C.lAnc s w' w := fun hh => hX (lAnc_trans hvw' hh)
    have hw'w : w' ≠ w := fun e => hX' (by rw [e]; exact lAnc_refl s w)
    have hdX : ¬ C.lAnc s d w := fun hdw => hX (lAnc_trans (h.inv.k3 v hv hchv d hd) hdw)
    have hnd0 : ¬ C.lAnc s d w' := fun hh => hnd ((lAnc_hang_off h.aff hdX).mpr hh)
    exact h.inv.ds w' v hw' hv (hcw'.resolve_right hw'w) hchv hvw' d hd hnd0

end ActOK

end Ctx

end

end Dec

end Dom
