module

public import LNF.Reducible.DfsDeletionExo
import LNF.Reducible.DfsDeletionStack

public section

/-! SX: every vertex with a post stamp in the log is visited and its post stamp lies below the
    window start (so it cannot overlap the window).  Needs no freshness argument. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def SX (s : DS W) : Prop := ∀ w, (w, true) ∈ s.lg → w ∈ s.vis ∧ s.post w < s.ci0

theorem dEnter_sx (c : Cfg W) (u : W) (s : DS W) (h : SX s) : SX (dEnter c u s).2 := by
  have hv := dEnter_vis c u s
  have hc := dEnter_ci0 c u s
  have hpost : (dEnter c u s).2.post = s.post := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4]
  intro w hw
  have hlg : (w, true) ∈ s.lg := by
    rcases dEnter_stamp c u s with ⟨_, e⟩ | ⟨_, e⟩
    · rwa [e] at hw
    · rw [e] at hw
      simpa using hw
  obtain ⟨a, b⟩ := h w hlg
  rw [hv, hpost, hc]
  exact ⟨List.mem_cons_of_mem _ a, b⟩

theorem dExit_sx (k0 : Nat) (u : W) (s : DS W) (h : SX s) (hB : B0 k0 s) (hu : u ∈ s.vis) :
    SX (dExit u s) := by
  have hc := hB.ci0le
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true
  · rw [if_pos hh]
    intro w hw
    have hw' : (w, true) ∈ s.lg ∨ w = u := by simpa using hw
    by_cases e : w = u
    · subst e; simp [upd, hu]
    · rcases hw' with hw' | hw'
      · obtain ⟨a, b⟩ := h w hw'
        simp only [upd, if_neg e]
        exact ⟨a, by omega⟩
      · exact absurd hw' e
  · rw [if_neg hh]
    exact h

theorem childPre_sx (c : Cfg W) (g : Bool) (u v : W) (s : DS W) (h : SX s) :
    SX (childPre c g u v s) := by
  have e := childPre_same c g u v s
  obtain ⟨_, f2, _⟩ := childPre_fields c g u v s
  intro w hw
  rw [e.lg] at hw
  obtain ⟨a, b⟩ := h w hw
  rw [e.vis, f2, e.ci0]
  exact ⟨a, b⟩

theorem dCheck_sx (c : Cfg W) (v : W) (s : DS W) (h : SX s) : SX (dCheck c v s) := by
  have e := dCheck_same c v s
  intro w hw
  rw [e.lg] at hw
  obtain ⟨a, b⟩ := h w hw
  have hp : (dCheck c v s).post = s.post := by
    unfold dCheck
    by_cases ht : s.trig = some v
    · by_cases hv : s.vc = []
      · simp [ht, hv]
      · simp only [ht, hv, if_true, if_false]; exact (locateNext_fields c s).2.1
    · simp [ht]
  rw [e.vis, hp, e.ci0]
  exact ⟨a, b⟩

theorem dloopF_sx (c : Cfg W) (k0 : Nat) (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → SX s → B0 k0 (rec v s) ∧ SX (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → SX s →
      B0 k0 (dloopF c rec u g k i s) ∧ SX (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s hB hS; exact ⟨hB, hS, Rel.refl s⟩
  | succ k ih =>
    intro i s hB hS
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨hB, hS, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        obtain ⟨h2, s2, r2⟩ := hrec v _ h1 (childPre_sx c g u v s hS)
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g u v s)))
        obtain ⟨h4, s4, r4⟩ := ih (i + 1) _ h3 (dCheck_sx c v _ s2)
        exact ⟨h4, s4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ hB hS

theorem dvisit_sx (c : Cfg W) (k0 : Nat) :
    ∀ (n : Nat) (u : W) (s : DS W), B0 k0 s → SX s →
      B0 k0 (dvisit c n u s) ∧ SX (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s hB hS; exact ⟨hB, hS, Rel.refl s⟩
  | succ n ih =>
    intro u s hB hS
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    obtain ⟨h2, s2, r2⟩ := dloopF_sx c k0 (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ h1
      (dEnter_sx c u s hS)
    have hu2 := r2.vis u hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ h2 hu2
    exact ⟨h3, dExit_sx k0 u _ s2 h2 hu2, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
