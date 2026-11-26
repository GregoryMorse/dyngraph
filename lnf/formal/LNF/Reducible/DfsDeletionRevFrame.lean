module

public import LNF.Reducible.DfsDeletionRev
import LNF.Reducible.DfsDeletionStack

public section

/-! RF: `rev` is untouched outside the logged window `[k0, k0 + |lg|)`.  With UO and the I2a-type
    statement "unvisited non-`vc` old stamps avoid the window", this gives `rev[pre w] = w` for
    unvisited `w`, the `pre` half of NV. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def RF (k0 : Nat) (rev0 : Nat → W) (s : DS W) : Prop :=
  ∀ j, (j < k0 ∨ k0 + s.lg.length ≤ j) → s.rev j = rev0 j

theorem rf_append (k0 : Nat) (rev0 : Nat → W) (s s' : DS W) (u : W) (b : Bool) (h : RF k0 rev0 s)
    (hB : B0 k0 s) (hl : s'.lg = s.lg ++ [(u, b)]) (hr : s'.rev = updN s.rev s.ts u) :
    RF k0 rev0 s' := by
  intro j hj
  rw [hr]
  have hlen := hB.len
  rw [hl] at hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  have hne : j ≠ s.ts := by omega
  simp only [updN, if_neg hne]
  exact h j (by omega)

theorem same_rf (k0 : Nat) (rev0 : Nat → W) (s s' : DS W) (hl : s'.lg = s.lg) (hr : s'.rev = s.rev)
    (h : RF k0 rev0 s) : RF k0 rev0 s' := by
  intro j hj; rw [hl] at hj; rw [hr]; exact h j hj

theorem dEnter_rf (c : Cfg W) (k0 : Nat) (rev0 : Nat → W) (u : W) (s : DS W) (h : RF k0 rev0 s)
    (hB : B0 k0 s) : RF k0 rev0 (dEnter c u s).2 := by
  rcases dEnter_rv_cases c u s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact same_rf k0 rev0 s _ hl hr h
  · exact rf_append k0 rev0 s _ u false h hB hl hr

theorem dExit_rf (k0 : Nat) (rev0 : Nat → W) (u : W) (s : DS W) (h : RF k0 rev0 s) (hB : B0 k0 s) :
    RF k0 rev0 (dExit u s) := by
  rcases dExit_rv_cases u s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact same_rf k0 rev0 s _ hl hr h
  · exact rf_append k0 rev0 s _ u true h hB hl hr

theorem dloopF_rf (c : Cfg W) (k0 : Nat) (rev0 : Nat → W) (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → RF k0 rev0 s → B0 k0 (rec v s) ∧ RF k0 rev0 (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → RF k0 rev0 s →
      B0 k0 (dloopF c rec u g k i s) ∧ RF k0 rev0 (dloopF c rec u g k i s) ∧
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
        have rv1 : RF k0 rev0 (childPre c g u v s) :=
          same_rf k0 rev0 s _ (childPre_same c g u v s).lg (childPre_rev c g u v s) hR
        obtain ⟨h2, rv2, r2⟩ := hrec v _ h1 rv1
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g u v s)))
        have rv3 : RF k0 rev0 (dCheck c v (rec v (childPre c g u v s))) :=
          same_rf k0 rev0 _ _ (dCheck_same c v _).lg (dCheck_rev c v _) rv2
        obtain ⟨h4, rv4, r4⟩ := ih (i + 1) _ h3 rv3
        exact ⟨h4, rv4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ hB hR

theorem dvisit_rf (c : Cfg W) (k0 : Nat) (rev0 : Nat → W) :
    ∀ (n : Nat) (u : W) (s : DS W), B0 k0 s → RF k0 rev0 s →
      B0 k0 (dvisit c n u s) ∧ RF k0 rev0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s hB hR; exact ⟨hB, hR, Rel.refl s⟩
  | succ n ih =>
    intro u s hB hR
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    obtain ⟨h2, rv2, r2⟩ := dloopF_rf c k0 rev0 (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ h1
      (dEnter_rf c k0 rev0 u s hR hB)
    have hu2 := r2.vis u hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ h2 hu2
    exact ⟨h3, dExit_rf k0 rev0 u _ rv2 h2, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
