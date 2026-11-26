module

public import LNF.Irreducible.RescanDispatchCalls
public import LNF.Irreducible.UpdateCasesTree

public section

/-! L06 fourth pass: the real dispatch on the family, part 3 -- the calls of stage `0` and their
effect on the dispatch state.  See `RescanDispatchCalls`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem propagate_ent_frame (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (h0 : hdr 0 = none)
    (v w fuel : Nat) (ms : MState) (u e f : Nat) (hu : u ≠ 0) :
    (propagate anc hdr v w (fuel + 1) (some 0) ms).2.ent u e f ↔ ms.ent u e f := by
  unfold propagate
  by_cases a : anc 0 w = true
  · simp [a]
  · by_cases b : ms.ent 0 v w
    · simp [a, b, markIrr]
    · rw [if_neg a, if_neg b, h0]
      cases fuel <;> simp [propagate, addRecs, markIrr, hu]

theorem runCalls_agree (anc : Nat → Nat → Bool) (K : CState) (hK : K.hdr 0 = none) (fuel : Nat)
    (ms0 : MState) (L : List (Nat × Nat)) :
    ∀ m : MState, (∀ u e f, u ≠ 0 → (m.ent u e f ↔ ms0.ent u e f)) →
      ∀ u e f, u ≠ 0 → ((runCalls anc K 0 fuel L m).ent u e f ↔ ms0.ent u e f) := by
  unfold runCalls
  induction L with
  | nil => intro m inv; exact inv
  | cons c L ih =>
    intro m inv
    simp only [List.foldl_cons]
    apply ih
    intro u e f hu
    exact (propagate_ent_frame anc K.hdr hK c.1 c.2 fuel m u e f hu).trans (inv u e f hu)

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
theorem edge_src_T0 (f v : Nat) (h : rE P Q true f v) (hv : v ≠ 1) : f ≤ 3 + Q := by
  simp only [rE, true_and] at h
  omega

include hP hQ in
/-- **The claim of vertex `1` at stage `0` issues exactly the `p` calls of the family.** -/
theorem calls_one (n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms0 m : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k)
    (inv : RInv ms0 m) :
    callsOf (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 1 m) 0 1 =
      rfCalls P Q hP hQ := by
  classical
  have ok := envReal_ok (rfInsSet P Q hP hQ) n hn
  have key : ∀ f ∈ rverts P Q,
      ((envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 1 m).anc 0
        ((envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 1 m).flhp f
          (some 0)) ↔ (rJungle P Q hP hQ).Anc 0 f) := fun f hf =>
    (ok.anc 0 1 m _ _).trans (ok.flhp 0 1 m f hf)
  rw [callsOf_split, callsB_nil, List.append_nil, callsA_eq]
  · unfold rfCalls
    have hp : (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 1 m).pred 1 =
        (rverts P Q).filter (fun w => decide (rE P Q true w 1)) := rfl
    rw [hp, List.filter_filter]
    refine congrArg (List.map _) (List.filter_congr ?_)
    intro f hf
    have k := key f hf
    simp only [Bool.decide_and]
    rw [Bool.and_comm]
    exact congrArg (fun b => decide (rE P Q true f 1) && b) (decide_eq_decide.mpr (not_congr k))
  · intro f hf hna
    have fe := (ok.pred 0 1 m f 1).mp hf
    have fv : f ∈ rverts P Q := (rf_edgeIn P Q hP hQ true f 1 fe).1
    have k := key f fv
    have na : ¬ (rJungle P Q hP hQ).Anc 0 f := fun a => hna (k.mpr a)
    have big : 3 + Q < f := Nat.lt_of_not_le (fun h => na ((rf_anc0 P Q hP hQ f).mpr h))
    refine ⟨by omega, fun hb => ?_, fun e => ?_⟩
    · have := (rf_anc_char P Q hP hQ 1 f).mp (ok.back 0 1 m _ _ hb)
      omega
    · apply hna
      rw [e]
      exact (ok.anc 0 1 m _ _).mpr ((rf_anc0 P Q hP hQ 0).mpr (by omega))
  · intro z Z hz f hf
    have := ok.recs 0 1 m z f ⟨Z, hz, hf⟩
    obtain ⟨_, f2, _, _⟩ := rec_pre P Q hP hQ ms0 m hent inv 1 (by simp [rverts]; omega) (by omega) z f this
    have fv : f ∈ rverts P Q := by subst f2; simp [rverts]; omega
    exact (ok.anc 0 1 m _ _).mpr ((ok.flhp 0 1 m f fv).mpr ((rf_anc0 P Q hP hQ f).mpr (by omega)))

include hP hQ in
/-- **Every other claimed vertex issues no calls.** -/
theorem calls_other (n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms0 m : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k)
    (inv : RInv ms0 m) (v : Nat) (hv : v ∈ rverts P Q) (v0 : v ≠ 0) (v1 : v ≠ 1) :
    callsOf (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m) 0 v =
      [] := by
  classical
  have ok := envReal_ok (rfInsSet P Q hP hQ) n hn
  have inT : ∀ f ∈ (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).pred v,
      (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).anc 0
        ((envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).flhp f
          (some 0)) := by
    intro f hf
    have fe := (ok.pred 0 v m f v).mp hf
    have fv : f ∈ rverts P Q := (rf_edgeIn P Q hP hQ true f v fe).1
    have le := edge_src_T0 P Q hP hQ f v fe v1
    exact (ok.anc 0 v m _ _).mpr ((ok.flhp 0 v m f fv).mpr ((rf_anc0 P Q hP hQ f).mpr le))
  rw [callsOf_split, callsB_nil, List.append_nil, callsA_eq]
  · have : ((envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).pred v).filter
        (fun f => decide (¬ (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).anc 0
          ((envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 v m).flhp f (some 0)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro f hf
      simp [inT f hf]
    rw [this]; rfl
  · intro f hf hna
    exact absurd (inT f hf) hna
  · intro z Z hz f hf
    have := ok.recs 0 v m z f ⟨Z, hz, hf⟩
    obtain ⟨e1, _⟩ := rec_pre P Q hP hQ ms0 m hent inv v hv v0 z f this
    exact absurd e1 v1

end

end LNF.Irreducible
