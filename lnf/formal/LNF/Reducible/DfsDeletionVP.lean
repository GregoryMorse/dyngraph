module

import LNF.Reducible.DfsDeletionPredStable
public import LNF.Reducible.DfsDeletionBook
import LNF.Reducible.DfsDeletionStack

public section

/-! The visited-parent invariant VP (oracle-validated, `witnesses/dfs_deletion/vp_probe.py`):
    every visited, non-exempt (pass root) vertex has the virtual root or a visited vertex as its
    tree parent.  Preservation through the entry step. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

def VPok (c : Cfg W) (s : DS W) (ex : W → Prop) : Prop :=
  ∀ w, w ∈ s.vis → ¬ ex w → ∀ p, s.tr.pred w = some p → p = c.root ∨ p ∈ s.vis

theorem dEnter_vp (c : Cfg W) (u : W) (s : DS W) (ex : W → Prop) (h : VPok c s ex)
    (hu : ¬ ex u → ∀ p, s.tr.pred u = some p → p = c.root ∨ p ∈ s.vis) : VPok c (dEnter c u s).2 ex := by
  intro w hw hex p hp
  have hvis : ∀ z, z ∈ (dEnter c u s).2.vis ↔ z = u ∨ z ∈ s.vis := by
    intro z; unfold dEnter
    by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]
  have hpred : ∀ w, (dEnter c u s).2.tr.pred w = s.tr.pred w ∨
      (dEnter c u s).2.tr.pred w = some c.root := by
    intro w; unfold dEnter
    by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]
    · exact clearLoop_pred_cases c u _ 0 s.tr w
    · exact clearLoop_pred_cases c u _ 0 s.tr w
  have hsub : ∀ z, z ∈ s.vis → z ∈ (dEnter c u s).2.vis := fun z hz => (hvis z).mpr (Or.inr hz)
  rcases hpred w with e | e
  · rw [e] at hp
    by_cases hwu : w = u
    · subst hwu
      rcases hu hex p hp with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (hsub _ h3)
    · have hw' : w ∈ s.vis := by
        rcases (hvis w).mp hw with h3 | h3
        · exact absurd h3 hwu
        · exact h3
      rcases h w hw' hex p hp with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (hsub _ h3)
  · rw [e] at hp
    exact Or.inl (Option.some.inj hp).symm

theorem dExit_vp (c : Cfg W) (u : W) (s : DS W) (ex : W → Prop) (h : VPok c s ex) :
    VPok c (dExit u s) ex := by
  unfold dExit
  by_cases h1 : leB (s.post u) s.ci1 = true <;> simp [h1] <;> exact h

theorem dCheck_vp (c : Cfg W) (v : W) (s : DS W) (ex : W → Prop) (h : VPok c s ex)
    (hv : ∀ w ∈ s.vc, w ∉ s.vis) : VPok c (dCheck c v s) ex := by
  unfold dCheck
  by_cases h1 : s.trig = some v
  · by_cases h2 : s.vc = []
    · simp [h1, h2]; exact h
    · simp only [h1, h2, if_true, if_false]
      obtain ⟨e1, e2, e3⟩ := locateNext_pred_vc c s
      intro w hw hex p hp
      rw [e1] at hw ⊢
      have hwv : w ∉ s.vc := fun m => hv w m hw
      rw [e3 w hwv] at hp
      exact h w hw hex p hp
  · simp [h1]; exact h

theorem childPre_vp (c : Cfg W) (g : Bool) (u v : W) (s : DS W) (ex : W → Prop) (h : VPok c s ex)
    (hv : g = true → v ∉ s.vis) : VPok c (childPre c g u v s) ex := by
  unfold childPre
  cases g with
  | false => simpa using h
  | true =>
    simp only [if_true]
    have hnv := hv rfl
    intro w hw hex p hp
    have hs : (pullD c u v s).vis = s.vis := by
      unfold pullD; cases s.tr.pred v <;> rfl
    rw [hs] at hw ⊢
    have hwv : w ≠ v := fun e => hnv (e ▸ hw)
    rw [pullD_pred_other c u v w s hwv] at hp
    exact h w hw hex p hp

/-- the bundled traversal invariant -/
def Good (c : Cfg W) (k0 : Nat) (ex : W → Prop) (s : DS W) : Prop :=
  TInv c s ∧ B0 k0 s ∧ VPok c s ex

/-- the entry precondition for `v`: its parent is the root or visited (or `v` is exempt) -/
def PreV (c : Cfg W) (ex : W → Prop) (s : DS W) (v : W) : Prop :=
  ¬ ex v → ∀ p, s.tr.pred v = some p → p = c.root ∨ p ∈ s.vis

theorem pullD_pred_self (c : Cfg W) (u v : W) (s : DS W) (hu : u ≠ c.root) :
    (pullD c u v s).tr.pred v = some u := by
  unfold pullD
  cases s.tr.pred v <;> simp [pred_addEdge, pred_removeEdge, hu]

theorem pullD_vis (c : Cfg W) (u v : W) (s : DS W) : (pullD c u v s).vis = s.vis := by
  unfold pullD; cases s.tr.pred v <;> rfl

theorem childOK_notvis (s : DS W) (g : Bool) (v : W) (h : childOK s g v = true) :
    g = true → v ∉ s.vis := by
  intro hg
  subst hg
  unfold childOK at h
  simp only [ite_true] at h
  exact (of_decide_eq_true h).2

theorem dEnter_fst_ne_root (c : Cfg W) (u : W) (s : DS W) (h : TInv c s)
    (hg : (dEnter c u s).1 = true) : u ≠ c.root := by
  unfold dEnter at hg
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2] at hg <;>
    exact fun e => h.2 (e ▸ h2)

theorem dloopF_vp (c : Cfg W) (k0 : Nat) (ex : W → Prop) (rec : W → DS W → DS W)
    (hrec : ∀ v s, Good c k0 ex s → PreV c ex s v → Good c k0 ex (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) (hgr : g = true → u ≠ c.root) :
    ∀ (k i : Nat) (s : DS W), Good c k0 ex s → u ∈ s.vis →
      Good c k0 ex (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s h _; exact ⟨h, Rel.refl s⟩
  | succ k ih =>
    intro i s h hu
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨h, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨hT, hB, hV⟩ := h
        have hok := childOK_vc s g v hc
        have hnv := childOK_notvis s g v hc
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        have g1 : Good c k0 ex (childPre c g u v s) :=
          ⟨childPre_inv c g u v s hT hok, h1, childPre_vp c g u v s ex hV hnv⟩
        have pre1 : PreV c ex (childPre c g u v s) v := by
          intro _ p hp
          cases g with
          | false =>
            have hk : v ∈ kidsOf c s.tr u := by
              have := List.mem_of_getElem? hg
              simpa [frameKids] using this
            have e := hT.1.pred u v hk
            have : (childPre c false u v s) = s := by simp [childPre]
            rw [this] at hp ⊢
            rw [e] at hp
            exact Or.inr (by rw [← Option.some.inj hp]; exact hu)
          | true =>
            have e := pullD_pred_self c u v s (hgr rfl)
            have : (childPre c true u v s) = pullD c u v s := by simp [childPre]
            rw [this] at hp ⊢
            rw [e] at hp
            exact Or.inr (by rw [pullD_vis, ← Option.some.inj hp]; exact hu)
        obtain ⟨g2, r2⟩ := hrec v _ g1 pre1
        obtain ⟨gT, gB, gV⟩ := g2
        obtain ⟨h3, r3⟩ := same_br k0 gB (dCheck_same c v (rec v (childPre c g u v s)))
        have g3 : Good c k0 ex (dCheck c v (rec v (childPre c g u v s))) :=
          ⟨dCheck_inv c v _ gT, h3, dCheck_vp c v _ ex gV gB.vcvis⟩
        have hu3 : u ∈ (dCheck c v (rec v (childPre c g u v s))).vis :=
          r3.vis u (r2.vis u (r1.vis u hu))
        obtain ⟨g4, r4⟩ := ih (i + 1) _ g3 hu3
        exact ⟨g4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ h hu
        
theorem dvisit_vp (c : Cfg W) (k0 : Nat) (ex : W → Prop) :
    ∀ (n : Nat) (u : W) (s : DS W), Good c k0 ex s → PreV c ex s u →
      Good c k0 ex (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h _; exact ⟨h, Rel.refl s⟩
  | succ n ih =>
    intro u s h hp
    unfold dvisit
    obtain ⟨hT, hB, hV⟩ := h
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    have g1 : Good c k0 ex (dEnter c u s).2 :=
      ⟨dEnter_inv c u s hT, h1, dEnter_vp c u s ex hV hp⟩
    obtain ⟨g2, r2⟩ := dloopF_vp c k0 ex (dvisit c n) ih u (dEnter c u s).1
      (fun hg => dEnter_fst_ne_root c u s hT hg) c.bud 0 _ g1 hu
    have hu2 := r2.vis u hu
    obtain ⟨gT, gB, gV⟩ := g2
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ gB hu2
    exact ⟨⟨dExit_inv c u _ gT, h3, dExit_vp c u _ ex gV⟩, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
