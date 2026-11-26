module

public import LNF.Reducible.DfsDeletionVP

public section

/-! EXO: every exited vertex is outside `vc` and does not overlap the window `[ci0, ci1]`
    (oracle: `witnesses/dfs_deletion/ov_probe.py`).  Preservation through the exit step; the
    unstamped branch takes the window-emptiness fact WE as an explicit premise. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

def EXO (s : DS W) : Prop := ∀ w, w ∈ s.done → w ∉ s.vc ∧ overlap s w = false

theorem dExit_exo (k0 : Nat) (u : W) (s : DS W) (h : EXO s) (hB : B0 k0 s) (hu : u ∈ s.vis)
    (hwe : leB (s.post u) s.ci1 = false → overlap s u = false) : EXO (dExit u s) := by
  have hnv : u ∉ s.vc := fun m => hB.vcvis u m hu
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true
  · rw [if_pos hh]
    intro w hw
    have hwd : w = u ∨ w ∈ s.done := by simpa using hw
    have hvc : w ∉ s.vc := by
      rcases hwd with e | e
      · exact e ▸ hnv
      · exact (h w e).1
    refine ⟨hvc, ?_⟩
    rcases hwd with e | e
    · subst e
      simp [overlap, upd]
    · by_cases e2 : w = u
      · subst e2; simp [overlap, upd]
      · have ho := (h w e).2
        have hc := hB.ci0le
        simp only [overlap, upd, if_neg e2] at ho ⊢
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at ho ⊢
        rcases ho with ho | ho
        · exact Or.inl ho
        · exact Or.inr (fun hh2 => ho (by omega))
  · rw [if_neg hh]
    have hf : leB (s.post u) s.ci1 = false := by simpa using hh
    have hou := hwe hf
    intro w hw
    have hwd : w = u ∨ w ∈ s.done := by simpa using hw
    rcases hwd with e | e
    · subst e; exact ⟨hnv, hou⟩
    · exact h w e

theorem dEnter_exo (c : Cfg W) (u : W) (s : DS W) (h : EXO s) (hd : u ∉ s.done) :
    EXO (dEnter c u s).2 := by
  have hdone := dEnter_done c u s
  have hvc := dEnter_vc c u s
  intro w hw
  rw [hdone] at hw
  have hwu : w ≠ u := fun e => hd (e ▸ hw)
  obtain ⟨h1, h2⟩ := h w hw
  refine ⟨fun m => h1 (((hvc w).mp m).1), ?_⟩
  have hpre : (dEnter c u s).2.pre w = s.pre w := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4, upd, hwu]
  have hpost : (dEnter c u s).2.post w = s.post w := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4]
  have hc0 := dEnter_ci0 c u s
  have hc1 : (dEnter c u s).2.ci1 = s.ci1 := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4]
  simp only [overlap, hpre, hpost, hc0, hc1] at h2 ⊢
  exact h2

theorem childPre_fields (c : Cfg W) (g : Bool) (u v : W) (s : DS W) :
    (childPre c g u v s).pre = s.pre ∧ (childPre c g u v s).post = s.post ∧
    (childPre c g u v s).ci1 = s.ci1 := by
  unfold childPre
  cases g with
  | false => simp
  | true => simp only [if_true]; unfold pullD; cases s.tr.pred v <;> exact ⟨rfl, rfl, rfl⟩

theorem childPre_exo (c : Cfg W) (g : Bool) (u v : W) (s : DS W) (h : EXO s) :
    EXO (childPre c g u v s) := by
  have e := childPre_same c g u v s
  obtain ⟨f1, f2, f3⟩ := childPre_fields c g u v s
  intro w hw
  rw [e.done] at hw
  obtain ⟨h1, h2⟩ := h w hw
  refine ⟨by rw [e.vc]; exact h1, ?_⟩
  simp only [overlap, f1, f2, f3, e.ci0] at h2 ⊢
  exact h2

theorem locateNext_fields (c : Cfg W) (s : DS W) :
    (locateNext c s).pre = s.pre ∧ (locateNext c s).post = s.post ∧
    (locateNext c s).ci0 = s.ci0 ∧ (locateNext c s).ci1 = s.ci1 ∧ (locateNext c s).vc = s.vc := by
  unfold locateNext
  cases minCand c (cand c s) with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some m => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem dCheck_exo (c : Cfg W) (v : W) (s : DS W) (h : EXO s)
    (hci : ∀ b, s.ci1 = some b → s.ts - 1 ≤ b) : EXO (dCheck c v s) := by
  have e := dCheck_same c v s
  intro w hw
  rw [e.done] at hw
  obtain ⟨h1, h2⟩ := h w hw
  refine ⟨by rw [e.vc]; exact h1, ?_⟩
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp only [ht, hv, if_true]
      simp only [overlap, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2 ⊢
      rcases h2 with h2 | h2
      · left
        cases hc : s.ci1 with
        | none => rw [hc] at h2; simp [leB] at h2
        | some b0 =>
          have := hci b0 hc
          rw [hc] at h2
          simp [leB] at h2 ⊢; omega
      · exact Or.inr h2
    · simp only [ht, hv, if_true, if_false]
      obtain ⟨l1, l2, l3, l4, l5⟩ := locateNext_fields c s
      simp only [overlap, l1, l2, l3, l4] at h2 ⊢
      exact h2
  · simp only [ht, if_false]
    exact h2

end LNF.Reducible.DfsDel
