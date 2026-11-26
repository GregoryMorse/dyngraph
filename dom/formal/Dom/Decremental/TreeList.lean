module

public import Dom.Decremental.TreeInv

/-! `SGL-TREE-MEET`: the worklist invariants and the whole loop (round D09, part 5).

* `listu` -- an unresolved affected vertex with an image is listed;
* `listp` -- a resolved affected vertex whose equation fails (`¬ Post`, some image lacks `par a` as an
  ancestor) is listed;
* `wla` -- only affected vertices are listed.

`ActOK.listu'`, `ActOK.listp'` prove them preserved by an act: the monitor re-add of lines 238-247 is exactly
what makes a vertex whose image moved (or became resolved) listed again.  Together with `TreeInv.lean` this
gives `tinv_step` (every pop preserves `TInv`), `tinv_init` (the initial state satisfies it), `tprogress` (a
nonempty worklist always has a next pop). -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

variable {C : Ctx n} {s : TS n} {w u : Fin n}

theorem res_new {s : TS n} {q : Fin n} (hq : C.Res (C.tval (hangSt s w u)) q)
    (hn : ¬ C.Res (C.tval s) q) : C.top q = some w ∧ ¬ s.chg w := by
  have h1 := (res_iff (C := C) (hangSt s w u)).mp hq
  by_cases hall : ∀ c, C.top q = some c → s.chg c
  · exact absurd ((res_iff s).mpr hall) hn
  · have : ∃ c, C.top q = some c ∧ ¬ s.chg c :=
      Classical.byContradiction fun hc =>
        hall fun c hcc => Classical.byContradiction fun hnc => hc ⟨c, hcc, hnc⟩
    obtain ⟨c, hc, hnc⟩ := this
    have := h1 c hc
    rcases this with h | h
    · exact absurd h hnc
    · subst h
      exact ⟨hc, hnc⟩

theorem img_old {s : TS n} {a q : Fin n} (hq : C.Img s a q) : C.Img (hangSt s w u) a q := by
  refine ⟨hq.1, ?_⟩
  rw [res_iff]
  intro c hc
  exact Or.inl ((res_iff s).mp hq.2 c hc)

theorem top_X {s : TS n} {q : Fin n} (hq : Reach C.G C.r q) (hX : C.lAnc s q w) (hw : C.Aff w) :
    ∃ zz, C.top q = some zz ∧ C.Aff zz ∧ (zz = w ∨ C.lAnc s zz w) := by
  cases ht : C.top q with
  | none =>
    have h1 := (static_top s _ q rfl ht hq w).mp hX
    have h2 := (C.top_spec q w).mpr ⟨hw, h1⟩
    rw [ht] at h2
    cases h2
  | some zz =>
    have hzz := ((C.top_spec q zz).mp ht).1
    refine ⟨zz, rfl, hzz, ?_⟩
    rcases (static_block s _ q zz rfl ht w).mp hX with ⟨h1, _⟩ | h1
    · exact Or.inl (aff_dom_eq hzz hw h1)
    · exact Or.inr h1

namespace ActOK

variable (h : ActOK C s w u)
include h

theorem listu' : ∀ a, C.Aff a → ¬ (C.actSt s w u).chg a → (∃ q, C.Img (C.actSt s w u) a q) →
    (C.actSt s w u).wl a := by
  intro a hA hn ⟨q, hq⟩
  have hn' : ¬ (s.chg a ∨ a = w) := hn
  have hn1 : ¬ s.chg a := fun e => hn' (Or.inl e)
  have hn2 : a ≠ w := fun e => hn' (Or.inr e)
  by_cases hres : C.Res (C.tval s) q
  · exact Or.inl ⟨h.inv.listu a hA hn1 ⟨q, hq.1, hres⟩, hn2⟩
  · obtain ⟨htop, hnw⟩ := res_new (u := u) hq.2 hres
    exact Or.inr ⟨w, fun _ => h.aff, fun _ => rfl, lAnc_refl _ _, ⟨hn2, hA, q, hq.1, htop⟩, Or.inl hn⟩

theorem listp' : ∀ a, C.Aff a → (C.actSt s w u).chg a → ¬ C.Post (C.actSt s w u) a →
    (C.actSt s w u).wl a := by
  intro a hA hca hnp
  have hca' : s.chg a ∨ a = w := hca
  by_cases haw : a = w
  · exfalso
    apply hnp
    subst haw
    intro q hq
    have hq' : C.Img (hangSt s a u) a q := hq
    show C.lAnc (hangSt s a u) q ((hangSt s a u).par a)
    rw [par_hang_w]
    have hau : C.lAnc (hangSt s a u) a u :=
      (lAnc_hang_w h.aff h.acyc).mpr (Or.inr (lAnc_refl s u))
    by_cases hqX : C.lAnc s q a
    · have h1 := (lAnc_hang_on h.inv.ok h.aff h.acyc hqX).mpr (Or.inl ⟨hqX, lAnc_refl s a⟩)
      exact lAnc_trans h1 hau
    · have hres : C.Res (C.tval s) q := by
        by_cases hr : C.Res (C.tval s) q
        · exact hr
        · obtain ⟨ht, _⟩ := res_new (u := u) hq'.2 hr
          exact absurd ((static_block s _ q a rfl ht a).mpr (Or.inr (lAnc_refl s a))) hqX
      exact (lAnc_hang_off h.aff hqX).mpr (h.u_img ⟨hq'.1, hres⟩)
  · have hcha : s.chg a := hca'.resolve_right haw
    by_cases hwa : s.wl a
    · exact Or.inl ⟨hwa, haw⟩
    · have hpost : C.Post s a := Classical.byContradiction fun hn => hwa (h.inv.listp a hA hcha hn)
      obtain ⟨q', hq', hnq'⟩ : ∃ q', C.Img (hangSt s w u) a q' ∧
          ¬ C.lAnc (hangSt s w u) q' ((hangSt s w u).par a) :=
        Classical.byContradiction fun hc =>
          hnp fun q hq => Classical.byContradiction fun hn => hc ⟨q, hq, hn⟩
      have hpar : (hangSt s w u).par a = s.par a := par_hang_ne haw
      rw [hpar] at hnq'
      by_cases hres : C.Res (C.tval s) q'
      · have hpq := hpost q' ⟨hq'.1, hres⟩
        have hqX : C.lAnc s q' w := by
          by_cases hqX : C.lAnc s q' w
          · exact hqX
          · exact absurd ((lAnc_hang_off h.aff hqX).mpr hpq) hnq'
        have hon := lAnc_hang_on h.inv.ok h.aff h.acyc hqX (d := s.par a)
        have hn1 : ¬ C.lAnc s (s.par a) w := fun hh => hnq' (hon.mpr (Or.inl ⟨hpq, hh⟩))
        have hn2 : ¬ C.lAnc s u (s.par a) := fun hh => hnq' (hon.mpr (Or.inr hh))
        obtain ⟨zz, htz, hzzA, hzz⟩ := top_X (reachG_of_G' hq'.1.2) hqX h.aff
        have hzzX : C.lAnc s zz w := hzz.elim (fun e => by rw [e]; exact lAnc_refl s w) id
        have hzza : zz ≠ a := by
          intro e
          rw [e] at hzz
          rcases hzz with e' | h'
          · exact haw e'
          · exact hn1 ((lAnc_aff_cases hA h').resolve_left (fun e'' => haw e''.symm))
        refine Or.inr ⟨zz, fun _ => hzzA, ?_, ?_, ⟨Ne.symm hzza, hA, q', hq'.1, htz⟩, Or.inr ⟨?_, ?_⟩⟩
        · intro hnm
          by_cases hch : s.chg w
          · exact absurd (h.ne.resolve_left (fun hn => hn hch)) hnm
          · have := h.first_top hch hqX
            rw [htz] at this
            exact Option.some.inj this
        · exact (lAnc_hang_on h.inv.ok h.aff h.acyc hzzX).mpr (Or.inl ⟨hzzX, lAnc_refl s w⟩)
        · intro hh
          rw [hpar] at hh
          have h1 : C.lAnc s (s.par a) zz := (lAnc_hang_off h.aff hn1).mp hh
          exact hn1 (lAnc_trans h1 hzzX)
        · intro hh
          rw [hpar] at hh
          rcases (lAnc_hang_on h.inv.ok h.aff h.acyc hzzX).mp hh with ⟨_, h2⟩ | h2
          · exact hn1 h2
          · exact hn2 h2
      · obtain ⟨htop, hnw⟩ := res_new (u := u) hq'.2 hres
        have hqX : C.lAnc s q' w :=
          (static_block s _ q' w rfl htop w).mpr (Or.inr (lAnc_refl s w))
        refine Or.inr ⟨w, fun _ => h.aff, fun _ => rfl, lAnc_refl _ _,
          ⟨haw, hA, q', hq'.1, htop⟩, Or.inr ⟨?_, ?_⟩⟩
        · intro hh
          rw [hpar] at hh
          by_cases hpX : C.lAnc s (s.par a) w
          · exact hnw (h.inv.vr a hcha w h.aff (lAnc_trans (lAnc_par s hA) hpX))
          · exact hpX ((lAnc_hang_off h.aff hpX).mp hh)
        · intro hh
          rw [hpar] at hh
          have h1 : C.lAnc (hangSt s w u) q' w :=
            (lAnc_hang_on h.inv.ok h.aff h.acyc hqX).mpr (Or.inl ⟨hqX, lAnc_refl s w⟩)
          exact hnq' (lAnc_trans h1 hh)

theorem wla' : ∀ a, (C.actSt s w u).wl a → C.Aff a := by
  intro a ha
  rcases ha with ⟨h1, _⟩ | ⟨zz, _, _, _, hm, _⟩
  · exact h.inv.wla a h1
  · exact hm.2.1

/-- **An act preserves the invariant.** -/
theorem inv' : TInv C (C.actSt s w u) where
  ok := h.ok'
  vr := h.vr'
  unres := h.unres'
  k3 := h.k3'
  ds := h.ds'
  listu := h.listu'
  listp := h.listp'
  wla := h.wla'

end ActOK

/-- A pop that only removes `w` from the worklist preserves the invariant. -/
theorem inv_idle {s : TS n} (hI : TInv C s) {w : Fin n} (hpost : C.Post s w)
    (hu : s.chg w ∨ ∀ q, ¬ C.Img s w q) : TInv C { s with wl := fun i => s.wl i ∧ i ≠ w } where
  ok := hI.ok
  vr := hI.vr
  unres := hI.unres
  k3 := hI.k3
  ds := hI.ds
  listu := by
    intro a hA hn hq
    have hI' := hI.listu a hA hn
    by_cases haw : a = w
    · subst haw
      rcases hu with h1 | h1
      · exact absurd h1 hn
      · obtain ⟨q, hq⟩ := hq
        exact absurd hq (h1 q)
    · exact ⟨hI' hq, haw⟩
  listp := by
    intro a hA hc hnp
    by_cases haw : a = w
    · subst haw
      exact absurd hpost hnp
    · exact ⟨hI.listp a hA hc hnp, haw⟩
  wla := fun a ha => hI.wla a ha.1

theorem post_of_meet {s : TS n} {w t u : Fin n} (hc : C.Cand s w t) (hm : Meet (C.lp s) t (s.par w) u)
    (he : u = s.par w) : C.Post s w := by
  intro q hq
  rw [← he]
  exact lAnc_trans (hc.2.1 q hq) hm.1

/-- **Every pop preserves the invariant.** -/
theorem tinv_step {s s' : TS n} {b : Bool} (hI : TInv C s) (st : TStep C s s' b) : TInv C s' := by
  cases st with
  | skip w hw hno =>
    exact inv_idle hI (fun q hq => absurd hq (hno q)) (Or.inr hno)
  | same w u hw hm hch he =>
    obtain ⟨t, hc, h1, h2⟩ := hm
    exact inv_idle hI (post_of_meet hc (h1 hch) he) (Or.inl hch)
  | act w u hw hm hne =>
    exact (ActOK.mk hI hw hm hne).inv'

end Ctx

end

end Dec

end Dom
