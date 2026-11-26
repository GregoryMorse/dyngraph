module

public import LNF.Reducible.DfsDeletionStart
import LNF.Reducible.DfsDeletionStack

public section

/-! First part of the prefix-closure development: unvisited vertices still carry their OLD stamps
    (`UO`).  This is the bridge between the moment state and the old numbering `a`/`b`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def UO (a b : W → Nat) (s : DS W) : Prop := ∀ w, w ∉ s.vis → s.pre w = a w ∧ s.post w = b w

theorem dEnter_uo (c : Cfg W) (a b : W → Nat) (u : W) (s : DS W) (h : UO a b s) :
    UO a b (dEnter c u s).2 := by
  have hv := dEnter_vis c u s
  have hpost : (dEnter c u s).2.post = s.post := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4]
  intro w hw
  rw [hv] at hw
  have hwu : w ≠ u := fun e => hw (by simp [e])
  have hws : w ∉ s.vis := fun m => hw (List.mem_cons_of_mem _ m)
  have hpre : (dEnter c u s).2.pre w = s.pre w := by
    unfold dEnter
    by_cases h3 : s.ci0 ≤ s.pre u <;> by_cases h4 : u ∈ s.vc <;> simp [h3, h4, upd, hwu]
  rw [hpre, hpost]
  exact h w hws

theorem dExit_uo (a b : W → Nat) (u : W) (s : DS W) (h : UO a b s) (hu : u ∈ s.vis) :
    UO a b (dExit u s) := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true
  · rw [if_pos hh]
    intro w hw
    have hws : w ∉ s.vis := hw
    have hwu : w ≠ u := fun e => hws (e ▸ hu)
    simp only [upd, if_neg hwu]
    exact h w hws
  · rw [if_neg hh]; exact h

theorem childPre_uo (c : Cfg W) (a b : W → Nat) (g : Bool) (u v : W) (s : DS W) (h : UO a b s) :
    UO a b (childPre c g u v s) := by
  have e := childPre_same c g u v s
  obtain ⟨f1, f2, _⟩ := childPre_fields c g u v s
  intro w hw
  rw [e.vis] at hw
  rw [f1, f2]
  exact h w hw

theorem dCheck_uo (c : Cfg W) (a b : W → Nat) (v : W) (s : DS W) (h : UO a b s) :
    UO a b (dCheck c v s) := by
  have e := dCheck_same c v s
  have hp : (dCheck c v s).post = s.post ∧ (dCheck c v s).pre = s.pre := by
    unfold dCheck
    by_cases ht : s.trig = some v
    · by_cases hv : s.vc = []
      · simp [ht, hv]
      · simp only [ht, hv, if_true, if_false]
        exact ⟨(locateNext_fields c s).2.1, (locateNext_fields c s).1⟩
    · simp [ht]
  intro w hw
  rw [e.vis] at hw
  rw [hp.1, hp.2]
  exact h w hw

theorem dloopF_uo (c : Cfg W) (k0 : Nat) (a b : W → Nat) (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → UO a b s → B0 k0 (rec v s) ∧ UO a b (rec v s) ∧ Rel s (rec v s))
    (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → UO a b s →
      B0 k0 (dloopF c rec u g k i s) ∧ UO a b (dloopF c rec u g k i s) ∧
        Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s hB hU; exact ⟨hB, hU, Rel.refl s⟩
  | succ k ih =>
    intro i s hB hU
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨hB, hU, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g u v s)
        obtain ⟨h2, u2, r2⟩ := hrec v _ h1 (childPre_uo c a b g u v s hU)
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g u v s)))
        obtain ⟨h4, u4, r4⟩ := ih (i + 1) _ h3 (dCheck_uo c a b v _ u2)
        exact ⟨h4, u4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ hB hU

theorem dvisit_uo (c : Cfg W) (k0 : Nat) (a b : W → Nat) :
    ∀ (n : Nat) (u : W) (s : DS W), B0 k0 s → UO a b s →
      B0 k0 (dvisit c n u s) ∧ UO a b (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s hB hU; exact ⟨hB, hU, Rel.refl s⟩
  | succ n ih =>
    intro u s hB hU
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s hB
    obtain ⟨h2, u2, r2⟩ := dloopF_uo c k0 a b (dvisit c n) ih u (dEnter c u s).1 c.bud 0 _ h1
      (dEnter_uo c a b u s hU)
    have hu2 := r2.vis u hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ h2 hu2
    exact ⟨h3, dExit_uo a b u _ u2 hu2, Rel.trans r1 (Rel.trans r2 r3)⟩

theorem delInit_uo (c : Cfg W) (s s1 : DS W) (h : delInit c s = some s1) :
    UO s.pre s.post s1 := by
  unfold delInit at h
  split at h
  · injection h with h
    rw [← h]
    intro w _
    exact ⟨congrFun (locateNext_fields c _).1 w, congrFun (locateNext_fields c _).2.1 w⟩
  · exact absurd h (by simp)

/-- prefix closure: visited non-`V0` vertices have every earlier (old order, from `c0`) non-`V0`
    vertex visited -/
def PC (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W) : Prop :=
  ∀ w z, w ∈ s.vis → ¬ V0 w → ¬ V0 z → c0 ≤ a z → a z < a w → z ∈ s.vis

/-- the entry precondition of `u` -/
def EP (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s : DS W) (u : W) : Prop :=
  ¬ V0 u → ∀ z, ¬ V0 z → c0 ≤ a z → a z < a u → z ∈ s.vis

theorem dEnter_pc (c : Cfg W) (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (u : W) (s : DS W)
    (h : PC c0 V0 a s) (hep : EP c0 V0 a s u) : PC c0 V0 a (dEnter c u s).2 := by
  have hv := dEnter_vis c u s
  intro w z hw hnw hnz hc hlt
  rw [hv] at hw ⊢
  rcases List.mem_cons.mp hw with e | e
  · subst e
    exact List.mem_cons_of_mem _ (hep hnw z hnz hc hlt)
  · exact List.mem_cons_of_mem _ (h w z e hnw hnz hc hlt)

theorem same_vis_pc (c0 : Nat) (V0 : W → Prop) (a : W → Nat) (s s' : DS W) (e : s'.vis = s.vis)
    (h : PC c0 V0 a s) : PC c0 V0 a s' := by
  intro w z hw hnw hnz hc hlt
  rw [e] at hw ⊢
  exact h w z hw hnw hnz hc hlt

end LNF.Reducible.DfsDel
