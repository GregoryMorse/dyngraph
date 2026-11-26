module

public import LNF.Reducible.DfsDeletionBook
import LNF.Reducible.DfsDeletionStack

public section

/-! The pending set `vc` only shrinks along the whole traversal.  Hence any property of the form
    "no graph edge from `f` into `vc`" (the stack invariant AN) is preserved once established. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem dExit_vc_eq (u : W) (s : DS W) : (dExit u s).vc = s.vc := by
  unfold dExit
  split <;> rfl

theorem locateNext_vc_eq (c : Cfg W) (s : DS W) : (locateNext c s).vc = s.vc := by
  unfold locateNext
  split <;> rfl

theorem dCheck_vc_eq (c : Cfg W) (v : W) (s : DS W) : (dCheck c v s).vc = s.vc := by
  unfold dCheck
  by_cases h : s.trig = some v
  · by_cases h2 : s.vc = []
    · simp [h, h2]
    · simp [h, h2, locateNext_vc_eq]
  · simp [h]

theorem pullD_vc_eq (c : Cfg W) (a v : W) (s : DS W) : (pullD c a v s).vc = s.vc := by
  unfold pullD
  split <;> rfl

theorem childPre_vc_eq (c : Cfg W) (g : Bool) (a v : W) (s : DS W) : (childPre c g a v s).vc = s.vc := by
  unfold childPre
  split
  · exact pullD_vc_eq c a v s
  · rfl

theorem dloopF_vc_sub (c : Cfg W) (rec : W → DS W → DS W)
    (hrec : ∀ v s, ∀ w, w ∈ (rec v s).vc → w ∈ s.vc) (a : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W) (w : W), w ∈ (dloopF c rec a g k i s).vc → w ∈ s.vc := by
  intro k
  induction k with
  | zero => intro i s w h; exact h
  | succ k ih =>
    intro i s w h
    unfold dloopF at h
    cases hg : (frameKids c g a s)[i]? with
    | none => rw [hg] at h; exact h
    | some v =>
      rw [hg] at h
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true] at h
        have h1 := ih (i + 1) _ w h
        rw [dCheck_vc_eq] at h1
        have h2 := hrec v _ w h1
        rw [childPre_vc_eq] at h2
        exact h2
      · simp only [hc] at h
        exact ih (i + 1) _ w h

theorem dvisit_vc_sub (c : Cfg W) :
    ∀ (n : Nat) (a : W) (s : DS W) (w : W), w ∈ (dvisit c n a s).vc → w ∈ s.vc := by
  intro n
  induction n with
  | zero => intro a s w h; exact h
  | succ n ih =>
    intro a s w h
    unfold dvisit at h
    rw [dExit_vc_eq] at h
    have h1 := dloopF_vc_sub c (dvisit c n) ih a (dEnter c a s).1 c.bud 0 _ w h
    exact ((dEnter_vc c a s w).mp h1).1

end LNF.Reducible.DfsDel
