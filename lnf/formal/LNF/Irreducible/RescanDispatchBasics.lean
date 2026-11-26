module

public import LNF.Irreducible.RescanPopFamily
import LNF.Irreducible.CostSplit
import LNF.Irreducible.NonTreeInsertReal
import LNF.Irreducible.UpdateCasesTree
import LNF.Irreducible.LocalizationStatements

public section

/-! L06 fourth pass (paper claims `prop:rescan`, `rescan_family`): the real dispatch on the family,
part 1 -- the setting.

The family's insertion of `x = 3 → y = 0` is a same-jungle back insertion (`rfInsSet`); the only
affected stage is `0` (`rf_aff`: a stage is affected when it holds both `x` and `y`, and only `0`
holds `y = 0`); the post-state header of vertex `1` is `0` (`rf_hdr1_post`, by `hdr_innermost` and the
walk `1 → 2 → 3 → 0`) and was not `0` before (`rf_hdr1_pre`: no edge enters `0` before the
insertion). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
theorem rf_hdr_top_ins (ins : Bool) :
    (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).hdr 0 = none := by
  apply Classical.byContradiction
  intro c
  cases hk : (KK (rConf P Q hP hQ ins) (rverts P Q) (rO P Q)).hdr 0 with
  | none => exact c hk
  | some p =>
    have lam := (laminarity (rConf P Q hP hQ ins) (rverts P Q) (rf_edgeIn P Q hP hQ ins)
      (rf_parentIn P Q hP hQ ins) (rf_memO P Q) (rf_sort P Q hP hQ ins)).1 0 p hk
    have := (rf_anc_char P Q hP hQ p 0).mp lam.1
    have := lam.2.1
    omega

include hP hQ in
/-- The insertion of the back edge `3 → 0` as a same-jungle `InsSet`. -/
theorem rfInsSet :
    InsSet (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 where
  jungle := rfl
  edge' := by
    intro a b
    show rE P Q true a b ↔ (rE P Q false a b ∨ (a = 3 ∧ b = 0))
    unfold rE
    constructor
    · rintro (h | h | h | h | h | h | h | ⟨_, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr ⟨h1, h2⟩
    · rintro ((h | h | h | h | h | h | h | ⟨h, _⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact absurd h (by simp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))))))
  edgeIn := rf_edgeIn P Q hP hQ false
  xv := by simp [rverts]; omega
  yv := by simp [rverts]; omega
  parentIn := rf_parentIn P Q hP hQ false
  memO := rf_memO P Q
  sort := rf_sort P Q hP hQ false
  notAnc := by
    intro h
    have := (rf_anc_char P Q hP hQ 3 0).mp h
    omega

include hP hQ in
/-- Only stage `0` holds `y = 0`, so it is the only affected stage. -/
theorem rf_aff (g : Nat) :
    Aff (rConf P Q hP hQ false) 3 0 g ↔ g = 0 := by
  constructor
  · rintro ⟨_, lb⟩
    have := (rf_anc_char P Q hP hQ g 0).mp lb.1
    omega
  · rintro rfl
    refine ⟨(rf_anc_char P Q hP hQ 0 3).mpr (Or.inl ⟨rfl, by omega⟩), ?_⟩
    exact ⟨(rf_anc_char P Q hP hQ 0 0).mpr (Or.inl ⟨rfl, by omega⟩), Reach.refl⟩

include hP hQ in
theorem rf_hdr1_post : (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).hdr 1 = some 0 := by
  have inn := hdr_innermost (rConf P Q hP hQ true) (rverts P Q) (rf_edgeIn P Q hP hQ true)
    (rf_parentIn P Q hP hQ true) (rf_memO P Q) (rf_sort P Q hP hQ true)
    (show 1 ∈ rO P Q from (rf_memO P Q 1).mpr (by simp [rverts]; omega))
  have a0 : ∀ k, k ≤ 3 → (rJungle P Q hP hQ).Anc 0 k := fun k hk =>
    (rf_anc_char P Q hP hQ 0 k).mpr (Or.inl ⟨rfl, by omega⟩)
  have lb : LocalBody (rConf P Q hP hQ true).edge ((rConf P Q hP hQ true).jungle.Anc 0) 0 1 := by
    refine ⟨a0 1 (by omega), ?_⟩
    have e12 : inside (rConf P Q hP hQ true).edge ((rConf P Q hP hQ true).jungle.Anc 0) 1 2 :=
      ⟨a0 1 (by omega), a0 2 (by omega), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have e23 : inside (rConf P Q hP hQ true).edge ((rConf P Q hP hQ true).jungle.Anc 0) 2 3 :=
      ⟨a0 2 (by omega), a0 3 (by omega), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have e30 : inside (rConf P Q hP hQ true).edge ((rConf P Q hP hQ true).jungle.Anc 0) 3 0 :=
      ⟨a0 3 (by omega), a0 0 (by omega), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨rfl, rfl, rfl⟩))))))⟩
    exact Reach.tail (Reach.tail (Reach.tail Reach.refl e12) e23) e30
  cases hk : (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)).hdr 1 with
  | none =>
    have := inn.1.mp hk 0 ((rf_memO P Q 0).mpr (by simp [rverts]; omega))
    exact absurd ⟨by omega, lb⟩ this
  | some p =>
    obtain ⟨_, lbp, _⟩ := inn.2 p hk
    have := (rf_anc_char P Q hP hQ p 1).mp lbp.1
    have : p = 0 := by omega
    rw [this]

include hP hQ in
theorem rf_hdr1_pre : (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 1 ≠ some 0 := by
  intro hk
  have inn := hdr_innermost (rConf P Q hP hQ false) (rverts P Q) (rf_edgeIn P Q hP hQ false)
    (rf_parentIn P Q hP hQ false) (rf_memO P Q) (rf_sort P Q hP hQ false)
    (show 1 ∈ rO P Q from (rf_memO P Q 1).mpr (by simp [rverts]; omega))
  obtain ⟨_, lbp, _⟩ := inn.2 0 hk
  obtain ⟨c, e⟩ := reach_last_pred lbp.2 (by omega)
  have e' := e.2.2
  show False
  change rE P Q false c 0 at e'
  simp only [rE, Bool.false_eq_true, false_and, or_false] at e'
  omega

end

end LNF.Irreducible
