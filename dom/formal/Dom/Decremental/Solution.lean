module

public import Dom.Decremental.Target

/-! Every fixed point above `Tgt` is `Tgt` (round D07, part 5).

Let `val` be a fixed point of the equation operator (`Fo val ≤ val` and `val ≤ Fo val` on the affected
children) that lies above the true solution (`Tgt ≤ val`).  Reading `val` on the affected region and the true
dominators elsewhere gives an assignment `Vs` on all vertices that is *consistent* with the dominator
dataflow equations of the graph after the deletion; by `val_le_dom` (the dominators are the greatest fixed
point) it is below the true dominators.  So `val = Tgt`; in particular nothing stays unresolved. -/

namespace Dom

namespace Dec

public section

variable {n : Nat}

namespace Ctx

variable {C : Ctx n}

/-- The global assignment read off `val`. -/
@[expose] def Vs (C : Ctx n) (val : Fin n → Option (Fin n → Prop)) (q d : Fin n) : Prop :=
  match C.top q with
  | none => Dom C.G' C.r d q
  | some c => (Dom C.G C.r c d ∧ Dom C.G C.r d q) ∨ toSet (val c) d

theorem Fo_eq_some {val : Fin n → Option (Fin n → Prop)} {w : Fin n} {S : Fin n → Prop}
    (h : C.Fo val w = some S) :
    S = fun d => d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d := by
  unfold Ctx.Fo at h
  by_cases hex : ∃ q, C.Pred w q ∧ C.Res val q
  · simp only [hex, ↓reduceIte] at h
    exact (Option.some.inj h).symm
  · simp only [hex, ↓reduceIte] at h
    cases h

theorem Fo_of_pred {val : Fin n → Option (Fin n → Prop)} {w q : Fin n} (hq : C.Pred w q)
    (hr : C.Res val q) :
    C.Fo val w = some (fun d => d = w ∨ ∀ q, C.Pred w q → C.Res val q → C.Ext val q d) := by
  have hex : ∃ q, C.Pred w q ∧ C.Res val q := ⟨q, hq, hr⟩
  unfold Ctx.Fo
  simp only [hex, ↓reduceIte]

theorem vs_of_dom {val : Fin n → Option (Fin n → Prop)} {q d : Fin n}
    (above : ∀ c, C.Aff c → Le (C.Tgt c) (val c)) (hq : Reach C.G' C.r q) (h : Dom C.G' C.r d q) :
    C.Vs val q d := by
  unfold Ctx.Vs
  cases hqt : C.top q with
  | none => exact h
  | some c =>
    obtain ⟨hAc, hcq⟩ := (C.top_spec q c).mp hqt
    have hs := C.hblock c q d (C.hAff c hAc) hcq hq
    dsimp only
    rcases hs.mp h with h1 | h1
    · refine Or.inr ?_
      cases hv : val c with
      | none => trivial
      | some s =>
        have := above c hAc
        rw [hv] at this
        exact this d h1
    · exact Or.inl h1

theorem vs_of_ext {val : Fin n → Option (Fin n → Prop)} {q d : Fin n} (hq : Reach C.G' C.r q)
    (h : C.Res val q → C.Ext val q d) : C.Vs val q d := by
  unfold Ctx.Vs
  cases hqt : C.top q with
  | none =>
    have hr : C.Res val q := by unfold Ctx.Res; rw [hqt]; trivial
    have := h hr
    unfold Ctx.Ext at this
    rw [hqt] at this
    exact ⟨hq, fun ⟨k, p⟩ => this.2 ⟨k, p.graph_mono (fun _ _ e => C.hsub _ _ e)⟩⟩
  | some c =>
    dsimp only
    by_cases hv : val c = none
    · exact Or.inr (by rw [hv]; trivial)
    · have hr : C.Res val q := by unfold Ctx.Res; rw [hqt]; exact hv
      have := h hr
      unfold Ctx.Ext at this
      rw [hqt] at this
      dsimp only at this
      rcases this with h1 | ⟨s, hs, hsd⟩
      · exact Or.inl h1
      · exact Or.inr (by rw [hs]; exact hsd)

/-- At a fixed point, the (resolved) value of an affected child satisfies its equation. -/
theorem fp_c {val : Fin n → Option (Fin n → Prop)} {c : Fin n}
    (red : Le (C.Fo val c) (val c)) (sat : Le (val c) (C.Fo val c)) :
    ∀ d, toSet (val c) d → d = c ∨ ∀ q, C.Pred c q → C.Res val q → C.Ext val q d := by
  cases hv : val c with
  | none =>
    intro d _
    refine Or.inr fun q hq hres => ?_
    exfalso
    have := Fo_of_pred hq hres
    rw [hv, this] at sat
    exact (sat : False)
  | some s =>
    intro d hsd
    rw [hv] at red sat
    obtain ⟨S, hS, _⟩ := Le.some_right red
    rw [hS] at sat
    have hSd : S d := sat d hsd
    rw [Fo_eq_some hS] at hSd
    exact hSd

/-- **Resolution.**  At a fixed point every reachable vertex has a resolved term. -/
theorem resolved {val : Fin n → Option (Fin n → Prop)}
    (sat : ∀ c, C.Aff c → Le (val c) (C.Fo val c)) {q : Fin n} (hq : Reach C.G' C.r q) :
    C.Res val q := by
  obtain ⟨k, p⟩ := hq
  induction p with
  | refl _ => unfold Ctx.Res; rw [top_root]; trivial
  | step p' e s ih =>
    rename_i q0 w0 k0
    unfold Ctx.Res
    cases hwt : C.top w0 with
    | none => trivial
    | some c =>
      obtain ⟨hAc, hcw⟩ := (C.top_spec w0 c).mp hwt
      have hq0 : Reach C.G' C.r q0 := ⟨k0, p'.mono fun _ _ => trivial⟩
      dsimp only
      by_cases hwc : w0 = c
      · subst hwc
        intro hv
        have := Fo_of_pred (C := C) (val := val) (w := w0) ⟨e, hq0⟩ ih
        have hs := sat w0 hAc
        rw [hv, this] at hs
        exact (hs : False)
      · have hq0G : Reach C.G C.r q0 := reachG_of_G' hq0
        have hcq0 : Dom C.G C.r c q0 := entry hcw hwc (C.hsub _ _ e) hq0G
        have hqt0 : C.top q0 = some c := (C.top_spec q0 c).mpr ⟨hAc, hcq0⟩
        unfold Ctx.Res at ih
        rw [hqt0] at ih
        exact ih

/-- **A fixed point above the true solution is read as a consistent assignment.** -/
theorem final_le {val : Fin n → Option (Fin n → Prop)}
    (red : ∀ c, C.Aff c → Le (C.Fo val c) (val c)) (sat : ∀ c, C.Aff c → Le (val c) (C.Fo val c))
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
        · rcases fp_c (red v hAc) (sat v hAc) d h with hd | hall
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

/-- **`val = Tgt`.**  A fixed point above the true solution equals it. -/
theorem fixed_eq_tgt {val : Fin n → Option (Fin n → Prop)}
    (red : ∀ c, C.Aff c → Le (C.Fo val c) (val c)) (sat : ∀ c, C.Aff c → Le (val c) (C.Fo val c))
    (above : ∀ c, C.Aff c → Le (C.Tgt c) (val c)) {w : Fin n} (hw : C.Aff w) :
    ∃ s, val w = some s ∧ ∀ d, s d ↔ Dom C.G' C.r d w := by
  obtain ⟨s, hs, hle⟩ := final_le red sat above w hw
  refine ⟨s, hs, fun d => ⟨hle d, fun hd => ?_⟩⟩
  have := above w hw
  rw [hs] at this
  exact this d hd

end Ctx

end

end Dec

end Dom
