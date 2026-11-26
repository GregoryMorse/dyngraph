module

public import LNF.Reducible.DfsDeletionBundle
import LNF.Reducible.DfsDeletionStack

public section

/-! RV: `rev` records the vertex of every stamp: `rev (k0 + k)` is the vertex of the `k`-th log entry.
    In particular `rev (ts - 1)` is the vertex of the last log entry. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

def RV (k0 : Nat) (s : DS W) : Prop := ∀ k e, s.lg[k]? = some e → s.rev (k0 + k) = e.1

theorem dEnter_rv_cases (c : Cfg W) (u : W) (s : DS W) :
    ((dEnter c u s).2.lg = s.lg ∧ (dEnter c u s).2.rev = s.rev) ∨
    ((dEnter c u s).2.lg = s.lg ++ [(u, false)] ∧ (dEnter c u s).2.rev = updN s.rev s.ts u) := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dExit_rv_cases (u : W) (s : DS W) :
    ((dExit u s).lg = s.lg ∧ (dExit u s).rev = s.rev) ∨
    ((dExit u s).lg = s.lg ++ [(u, true)] ∧ (dExit u s).rev = updN s.rev s.ts u) := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true <;> simp [hh]

theorem rv_append (k0 : Nat) (s s' : DS W) (u : W) (b : Bool) (h : RV k0 s) (hB : B0 k0 s)
    (hl : s'.lg = s.lg ++ [(u, b)]) (hr : s'.rev = updN s.rev s.ts u) : RV k0 s' := by
  intro k e hk
  rw [hl] at hk
  rw [hr]
  by_cases hlt : k < s.lg.length
  · rw [List.getElem?_append_left hlt] at hk
    have : k0 + k ≠ s.ts := by have := hB.len; omega
    simp only [updN, if_neg this]
    exact h k e hk
  · have hk' : k = s.lg.length := by
      obtain ⟨hlt2, _⟩ := List.getElem?_eq_some_iff.mp hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hlt2
      omega
    subst hk'
    rw [List.getElem?_append_right (by omega)] at hk
    simp at hk
    subst hk
    have : k0 + s.lg.length = s.ts := by have := hB.len; omega
    simp [updN, this]

theorem dEnter_rv (c : Cfg W) (k0 : Nat) (u : W) (s : DS W) (h : RV k0 s) (hB : B0 k0 s) :
    RV k0 (dEnter c u s).2 := by
  rcases dEnter_rv_cases c u s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · intro k e hk; rw [hl] at hk; rw [hr]; exact h k e hk
  · exact rv_append k0 s _ u false h hB hl hr

theorem dExit_rv (k0 : Nat) (u : W) (s : DS W) (h : RV k0 s) (hB : B0 k0 s) : RV k0 (dExit u s) := by
  rcases dExit_rv_cases u s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · intro k e hk; rw [hl] at hk; rw [hr]; exact h k e hk
  · exact rv_append k0 s _ u true h hB hl hr

theorem same_rv (k0 : Nat) (s s' : DS W) (hl : s'.lg = s.lg) (hr : s'.rev = s.rev) (h : RV k0 s) :
    RV k0 s' := by
  intro k e hk; rw [hl] at hk; rw [hr]; exact h k e hk

theorem childPre_rev (c : Cfg W) (g : Bool) (u v : W) (s : DS W) :
    (childPre c g u v s).rev = s.rev := by
  unfold childPre
  cases g with
  | false => simp
  | true => simp only [if_true]; unfold pullD; cases s.tr.pred v <;> rfl

theorem dCheck_rev (c : Cfg W) (v : W) (s : DS W) : (dCheck c v s).rev = s.rev := by
  unfold dCheck
  by_cases ht : s.trig = some v
  · by_cases hv : s.vc = []
    · simp [ht, hv]
    · simp only [ht, hv, if_true, if_false]
      unfold locateNext
      cases minCand c (cand c s) with
      | none => rfl
      | some m => rfl
  · simp [ht]

theorem dloopF_rv (c : Cfg W) (k0 : Nat) (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → RV k0 s → B0 k0 (rec v s) ∧ RV k0 (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → RV k0 s →
      B0 k0 (dloopF c rec u g k i s) ∧ RV k0 (dloopF c rec u g k i s) ∧
        Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s hB hR; exact ⟨hB, hR, Rel.refl s⟩
  | succ k ih =>
    intro i s hB hR
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨hB, hR, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        have rv1 : RV k0 (childPre c g u v s) :=
          same_rv k0 s _ (childPre_same c g u v s).lg (childPre_rev c g u v s) hR
        obtain ⟨h2, rv2, r2⟩ := hrec v _ h1 rv1
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g u v s)))
        have rv3 : RV k0 (dCheck c v (rec v (childPre c g u v s))) :=
          same_rv k0 _ _ (dCheck_same c v _).lg (dCheck_rev c v _) rv2
        obtain ⟨h4, rv4, r4⟩ := ih (i + 1) _ h3 rv3
        exact ⟨h4, rv4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ hB hR

theorem dvisit_rv (c : Cfg W) (k0 : Nat) :
    ∀ (n : Nat) (u : W) (s : DS W), B0 k0 s → RV k0 s →
      B0 k0 (dvisit c n u s) ∧ RV k0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s hB hR; exact ⟨hB, hR, Rel.refl s⟩
  | succ n ih =>
    intro u s hB hR
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    obtain ⟨h2, rv2, r2⟩ := dloopF_rv c k0 (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ h1
      (dEnter_rv c k0 u s hR hB)
    have hu2 := r2.vis u hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ h2 hu2
    exact ⟨h3, dExit_rv k0 u _ rv2 h2, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
