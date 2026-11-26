module

public import Dom.Decremental.Orig

/-! `SGL-MON`: monitor-narrowed re-adds (round D08).

`METHOD_SGL` differs from `METHOD_SGL_ORIGINAL` only in what is pushed after a change of `w`: instead of every
other affected node, only the registered *monitor dependents* `u` of `w` (those with a reachable predecessor
below `w`), and only when the new value of `w` no longer contains the value of `u` (`val u` unresolved, or it
holds an element other than `u` outside the new value of `w`).

* `mon_sys` -- the monitor policy is *sound*: it is an instance of the generic worklist theory, so it has the
  same invariants, correctness (`mon_correct`, the true dominators), termination and pop bound as `SGL-ORIG`;
* `mon_sim` -- every `SGL-MON` run is simulated by an `SGL-ORIG` run with the same values, the same number
  of pops and moves: the monitor optimisation never needs more steps (`mon_pops_le_orig`). -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

/-- `u` is a registered monitor dependent of `w`: some reachable predecessor of `u` lies below `w`. -/
@[expose] def Mon (C : Ctx n) (w u : Fin n) : Prop :=
  u ≠ w ∧ C.Aff u ∧ ∃ p, C.Pred u p ∧ C.top p = some w

/-- The re-add policy of `SGL-MON`. -/
@[expose] def monRd (C : Ctx n) (idx : List (Fin n)) :
    (Fin n → Option (Fin n → Prop)) → Fin n → Fin n → Prop :=
  fun val w u => u ∈ idx ∧ C.Mon w u ∧
    (val u = none ∨ ∃ s, val u = some s ∧ ∃ d, d ≠ u ∧ s d ∧ ¬ toSet (val w) d)

variable {C : Ctx n}

theorem res_upd_ne {val : Fin n → Option (Fin n → Prop)} {w : Fin n} {v : Option (Fin n → Prop)}
    {q : Fin n} (h : C.top q ≠ some w) : C.Res (WL.upd val w v) q ↔ C.Res val q := by
  unfold Ctx.Res
  cases hq : C.top q with
  | none => exact Iff.rfl
  | some c =>
    have hcw : c ≠ w := fun hh => h (by rw [hq, hh])
    dsimp only
    rw [WL.upd_ne _ hcw]

theorem ext_upd_ne {val : Fin n → Option (Fin n → Prop)} {w : Fin n} {v : Option (Fin n → Prop)}
    {q d : Fin n} (h : C.top q ≠ some w) : C.Ext (WL.upd val w v) q d ↔ C.Ext val q d := by
  unfold Ctx.Ext
  cases hq : C.top q with
  | none => exact Iff.rfl
  | some c =>
    have hcw : c ≠ w := fun hh => h (by rw [hq, hh])
    dsimp only
    rw [WL.upd_ne _ hcw]

/-- A node none of whose predecessors lies below `w` does not see a change of `w`. -/
theorem Fo_indep {val : Fin n → Option (Fin n → Prop)} {w u : Fin n} {v : Option (Fin n → Prop)}
    (h : ∀ p, C.Pred u p → C.top p ≠ some w) : C.Fo (WL.upd val w v) u = C.Fo val u := by
  have hR : (∃ q, C.Pred u q ∧ C.Res (WL.upd val w v) q) ↔ (∃ q, C.Pred u q ∧ C.Res val q) :=
    ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (res_upd_ne (h q hq)).mp hr⟩,
     fun ⟨q, hq, hr⟩ => ⟨q, hq, (res_upd_ne (h q hq)).mpr hr⟩⟩
  unfold Ctx.Fo
  by_cases hex : ∃ q, C.Pred u q ∧ C.Res val q
  · have hex' := hR.mpr hex
    simp only [hex, hex', ↓reduceIte]
    congr 1
    funext d
    apply propext
    constructor
    · rintro (hd | hd)
      · exact Or.inl hd
      · exact Or.inr fun q hq hr => (ext_upd_ne (h q hq)).mp (hd q hq ((res_upd_ne (h q hq)).mpr hr))
    · rintro (hd | hd)
      · exact Or.inl hd
      · exact Or.inr fun q hq hr => (ext_upd_ne (h q hq)).mpr (hd q hq ((res_upd_ne (h q hq)).mp hr))
  · have hex' : ¬ ∃ q, C.Pred u q ∧ C.Res (WL.upd val w v) q := fun hh => hex (hR.mp hh)
    simp only [hex, hex', ↓reduceIte]

end Ctx

/-- **The monitor policy is sound**: `SGL-MON` is an instance of the generic worklist theory. -/
theorem mon_sys (C : Ctx n) (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    WL.Sys Le C.Fo idx (C.monRd idx) rk idx.length where
  refl := Le.refl
  trans := fun _ _ _ => Le.trans
  mono := fun _ _ h i _ => Ctx.Fo_mono (fun c hc => h c ((hidx c).mpr hc)) i
  self := fun val w _ hmove => Ctx.Fo_self val w hmove
  rdIdx := fun _ _ _ h => h.1
  rdCount := fun _ _ => WL.cntP_le _ _
  rank := fun _ _ h h' => rk_lt h h'
  nodup := hnd
  rdSound := by
    intro val w u hu huw red hmove satu hn
    have indep : ¬ C.Mon w u → Le (val u) (C.Fo (WL.upd val w (C.Fo val w)) u) := by
      intro hmon
      have hind : ∀ p, C.Pred u p → C.top p ≠ some w := fun p hp htop =>
        hmon ⟨huw, (hidx u).mp hu, p, hp, htop⟩
      rw [Ctx.Fo_indep hind]
      exact satu
    refine (Classical.em (C.Mon w u)).elim (fun hmon => ?_) indep
    obtain ⟨V', hV'⟩ : ∃ V', C.Fo val w = some V' := by
      cases h : C.Fo val w with
      | none => exact (hmove (by rw [h]; exact Le.none_right _)).elim
      | some V' => exact ⟨V', rfl⟩
    rw [hV'] at hn ⊢
    have hvu : WL.upd val w (some V') u = val u := WL.upd_ne _ huw
    have hvw : WL.upd val w (some V') w = some V' := WL.upd_same _ _ _
    have hfilt : ¬ (val u = none ∨ ∃ s, val u = some s ∧ ∃ d, d ≠ u ∧ s d ∧ ¬ toSet (some V') d) :=
      fun h => hn ⟨hu, hmon, by rw [hvu, hvw]; exact h⟩
    cases hvu' : val u with
    | none => exact absurd (Or.inl hvu') hfilt
    | some s =>
      have redu := red u hu
      rw [hvu'] at redu satu hfilt
      have hfilt' : ∀ d, d ≠ u → s d → V' d := by
        intro d hdu hsd
        apply Classical.byContradiction
        intro hv
        exact hfilt (Or.inr ⟨s, rfl, d, hdu, hsd, hv⟩)
      obtain ⟨S, hS, _⟩ := Le.some_right redu
      rw [hS] at satu
      have hmem : ∀ d, s d → d = u ∨ ∀ q, C.Pred u q → C.Res val q → C.Ext val q d := by
        intro d hsd
        have := satu d hsd
        rw [Ctx.Fo_eq_some hS] at this
        exact this
      by_cases hex' : ∃ q, C.Pred u q ∧ C.Res (WL.upd val w (some V')) q
      · obtain ⟨q0, hq0, hr0⟩ := hex'
        rw [Ctx.Fo_of_pred hq0 hr0]
        intro d hsd
        rcases hmem d hsd with hd | hall
        · exact Or.inl hd
        · by_cases hdu : d = u
          · exact Or.inl hdu
          · refine Or.inr fun q hq hrq => ?_
            by_cases hqw : C.top q = some w
            · unfold Ctx.Ext
              rw [hqw]
              dsimp only
              exact Or.inr ⟨V', by rw [hvw], hfilt' d hdu hsd⟩
            · have hr : C.Res val q := (Ctx.res_upd_ne hqw).mp hrq
              exact (Ctx.ext_upd_ne hqw).mpr (hall q hq hr)
      · unfold Ctx.Fo
        simp only [hex', ↓reduceIte]
        exact Le.none_right _

namespace Ctx

variable (C : Ctx n)

/-- **`SGL-MON` correctness.**  Every run that empties the worklist computes the true dominators. -/
theorem mon_correct (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (C.monRd idx) (initSt idx) p c s') (he : ∀ i, ¬ s'.wl i) :
    ∀ w, C.Aff w → ∃ S, s'.val w = some S ∧ ∀ d, S d ↔ Dom C.G' C.r d w := by
  have S := mon_sys C idx hidx hnd
  have good := WL.good_run S (init_good C idx) r
  have hT : ∀ i ∈ idx, Le (C.Tgt i) (C.Fo C.Tgt i) := by
    intro i hi
    rw [Ctx.fo_tgt ((hidx i).mp hi)]
    exact Le.refl _
  have above := WL.above_run S C.Tgt hT (fun _ _ => Le.none_right _) r
  have fp := WL.fixed_of_empty good he
  intro w hw
  exact Ctx.fixed_eq_tgt (fun c hc => fp.1 c ((hidx c).mpr hc)) (fun c hc => fp.2 c ((hidx c).mpr hc))
    (fun c hc => above c ((hidx c).mpr hc)) hw

/-- **`SGL-MON` terminates for every pop order.** -/
theorem mon_total (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup) :
    ∃ p c s', WL.Run Le C.Fo idx (C.monRd idx) (initSt idx) p c s' ∧ ∀ i, ¬ s'.wl i :=
  WL.exists_terminal (mon_sys C idx hidx hnd) _ (initSt idx) (init_good C idx) rfl

/-- **`SGL-MON` cost: the same pop bound as `SGL-ORIG`.** -/
theorem mon_pops_le (idx : List (Fin n)) (hidx : ∀ c, c ∈ idx ↔ C.Aff c) (hnd : idx.Nodup)
    {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (C.monRd idx) (initSt idx) p c s') :
    p ≤ idx.length * (n + 1) * (idx.length + 1) + idx.length := by
  have := WL.run_bound (mon_sys C idx hidx hnd) (init_good C idx) r
  rwa [pot_init] at this

/-- **`SGL-MON` never needs more steps than `SGL-ORIG`.**  Every `SGL-MON` run is matched by an
`SGL-ORIG` run with the same values and the same number of pops and moves. -/
theorem mon_sim (idx : List (Fin n)) {p c : Nat} {s' : WL.St (Fin n) (Option (Fin n → Prop))}
    (r : WL.Run Le C.Fo idx (C.monRd idx) (initSt idx) p c s') :
    ∃ t', WL.Run Le C.Fo idx (origRd idx) (initSt idx) p c t' ∧ t'.val = s'.val ∧
      ∀ i, s'.wl i → t'.wl i :=
  WL.run_sim (fun _ _ _ h => ⟨h.1, h.2.1.1⟩) r (initSt idx) rfl (fun _ h => h)

end Ctx

end

end Dec

end Dom
