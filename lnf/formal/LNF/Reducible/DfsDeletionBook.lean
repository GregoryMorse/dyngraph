module

public import LNF.Reducible.DfsDeletionWF
import LNF.Reducible.DfsDeletionStack

public section

/-! Bookkeeping invariant of the deletion traversal (no freshness assumption): `vc` and `vis`
    stay disjoint, the window start never passes the clock, the clock counts the stamp log, and
    pre-stamped / exited vertices are visited.  `Rel` records the monotone growth of the state
    across any sub-run. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

structure B0 (k0 : Nat) (s : DS W) : Prop where
  vcvis : ∀ w ∈ s.vc, w ∉ s.vis
  ci0le : s.ci0 ≤ s.ts
  len : s.ts = k0 + s.lg.length
  preVis : ∀ v, (v, false) ∈ s.lg → v ∈ s.vis
  doneVis : ∀ w ∈ s.done, w ∈ s.vis

/-- monotone growth across a sub-run -/
structure Rel (s s' : DS W) : Prop where
  vis : ∀ w, w ∈ s.vis → w ∈ s'.vis
  done : ∀ w, w ∈ s.done → w ∈ s'.done
  lg : ∃ l, s'.lg = s.lg ++ l
  ts : s.ts ≤ s'.ts
  ci0 : s.ci0 ≤ s'.ci0
  vc : ∀ w, w ∈ s'.vc → w ∈ s.vc

theorem Rel.refl (s : DS W) : Rel s s :=
  ⟨fun _ h => h, fun _ h => h, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _, fun _ h => h⟩

theorem Rel.trans {s t r : DS W} (h1 : Rel s t) (h2 : Rel t r) : Rel s r := by
  refine ⟨fun w h => h2.vis w (h1.vis w h), fun w h => h2.done w (h1.done w h), ?_,
    Nat.le_trans h1.ts h2.ts, Nat.le_trans h1.ci0 h2.ci0, fun w h => h1.vc w (h2.vc w h)⟩
  obtain ⟨l1, e1⟩ := h1.lg
  obtain ⟨l2, e2⟩ := h2.lg
  exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

def BR (k0 : Nat) (s s' : DS W) : Prop := B0 k0 s' ∧ Rel s s'

theorem dEnter_vis (c : Cfg W) (u : W) (s : DS W) : (dEnter c u s).2.vis = u :: s.vis := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_done (c : Cfg W) (u : W) (s : DS W) : (dEnter c u s).2.done = s.done := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_ci0 (c : Cfg W) (u : W) (s : DS W) : (dEnter c u s).2.ci0 = s.ci0 := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_vc (c : Cfg W) (u : W) (s : DS W) :
    ∀ w, w ∈ (dEnter c u s).2.vc ↔ w ∈ s.vc ∧ (u ∈ s.vc → w ≠ u) := by
  intro w
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_stamp (c : Cfg W) (u : W) (s : DS W) :
    ((dEnter c u s).2.ts = s.ts ∧ (dEnter c u s).2.lg = s.lg) ∨
    ((dEnter c u s).2.ts = s.ts + 1 ∧ (dEnter c u s).2.lg = s.lg ++ [(u, false)]) := by
  unfold dEnter
  by_cases h1 : s.ci0 ≤ s.pre u <;> by_cases h2 : u ∈ s.vc <;> simp [h1, h2]

theorem dEnter_br (c : Cfg W) (k0 : Nat) (u : W) (s : DS W) (h : B0 k0 s) :
    B0 k0 (dEnter c u s).2 ∧ Rel s (dEnter c u s).2 ∧ u ∈ (dEnter c u s).2.vis := by
  have hv := dEnter_vis c u s
  have hd := dEnter_done c u s
  have hc := dEnter_ci0 c u s
  have hvc := dEnter_vc c u s
  have hst := dEnter_stamp c u s
  have hvcsub : ∀ w, w ∈ (dEnter c u s).2.vc → w ∈ s.vc := by
    intro w hw
    exact ((hvc w).mp hw).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, hvcsub⟩, ?_⟩
  · intro w hw
    rw [hv]
    intro m
    have h' := (hvc w).mp hw
    rcases List.mem_cons.mp m with m | m
    · by_cases hu : u ∈ s.vc
      · exact h'.2 hu m
      · exact hu (m ▸ h'.1)
    · exact h.vcvis w h'.1 m
  · rw [hc]; rcases hst with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> have := h.ci0le <;> omega
  · rcases hst with ⟨e, e2⟩ | ⟨e, e2⟩
    · rw [e, e2]; exact h.len
    · rw [e, e2]; simp [h.len]; omega
  · intro v hvl
    rw [hv]
    rcases hst with ⟨e, e2⟩ | ⟨e, e2⟩
    · rw [e2] at hvl; exact List.mem_cons_of_mem _ (h.preVis v hvl)
    · rw [e2] at hvl
      rcases List.mem_append.mp hvl with m | m
      · exact List.mem_cons_of_mem _ (h.preVis v m)
      · have := List.mem_singleton.mp m
        have e3 : v = u := (Prod.mk.inj this).1
        exact e3 ▸ List.mem_cons_self
  · intro w hw
    rw [hv, hd] at *
    exact List.mem_cons_of_mem _ (h.doneVis w hw)
  · intro w hw; rw [hv]; exact List.mem_cons_of_mem _ hw
  · intro w hw; rw [hd]; exact hw
  · rcases hst with ⟨e, e2⟩ | ⟨e, e2⟩
    · exact ⟨[], by rw [e2]; simp⟩
    · exact ⟨[(u, false)], e2⟩
  · rcases hst with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · rw [hc]; exact Nat.le_refl _
  · rw [hv]; exact List.mem_cons_self

/-- the book-keeping fields are untouched (tree, window end, trigger and `r` may change) -/
structure Same (s s' : DS W) : Prop where
  vis : s'.vis = s.vis
  done : s'.done = s.done
  lg : s'.lg = s.lg
  ts : s'.ts = s.ts
  ci0 : s'.ci0 = s.ci0
  vc : s'.vc = s.vc

theorem same_br (k0 : Nat) {s s' : DS W} (h : B0 k0 s) (e : Same s s') : B0 k0 s' ∧ Rel s s' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ⟨[], ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [e.vc, e.vis]; exact h.vcvis
  · rw [e.ci0, e.ts]; exact h.ci0le
  · rw [e.ts, e.lg]; exact h.len
  · rw [e.lg, e.vis]; exact h.preVis
  · rw [e.done, e.vis]; exact h.doneVis
  · rw [e.vis]; exact fun _ h => h
  · rw [e.done]; exact fun _ h => h
  · rw [e.lg]; simp
  · rw [e.ts]; exact Nat.le_refl _
  · rw [e.ci0]; exact Nat.le_refl _
  · rw [e.vc]; exact fun _ h => h

theorem locateNext_same (c : Cfg W) (s : DS W) : Same s (locateNext c s) := by
  unfold locateNext
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dCheck_same (c : Cfg W) (v : W) (s : DS W) : Same s (dCheck c v s) := by
  unfold dCheck
  by_cases h1 : s.trig = some v
  · rw [if_pos h1]
    by_cases h2 : s.vc = []
    · rw [if_pos h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg h2]; exact locateNext_same c s
  · rw [if_neg h1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem childPre_same (c : Cfg W) (g : Bool) (u v : W) (s : DS W) : Same s (childPre c g u v s) := by
  unfold childPre
  cases g with
  | false => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [ite_true]
    unfold pullD
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dExit_br (c : Cfg W) (k0 : Nat) (u : W) (s : DS W) (h : B0 k0 s) (hu : u ∈ s.vis) :
    B0 k0 (dExit u s) ∧ Rel s (dExit u s) := by
  unfold dExit
  by_cases hh : leB (s.post u) s.ci1 = true
  · rw [if_pos hh]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ⟨[(u, true)], rfl⟩, ?_, ?_, ?_⟩⟩
    · exact h.vcvis
    · exact Nat.le_refl _
    · simp [h.len]; omega
    · intro v hv
      rcases List.mem_append.mp hv with m | m
      · exact h.preVis v m
      · have := List.mem_singleton.mp m
        exact absurd (Prod.mk.inj this).2 (by simp)
    · intro w hw
      rcases List.mem_cons.mp hw with m | m
      · exact m ▸ hu
      · exact h.doneVis w m
    · exact fun _ h => h
    · exact fun w hw => List.mem_cons_of_mem _ hw
    · exact Nat.le_succ _
    · have := h.ci0le; show s.ci0 ≤ s.ts + 1; omega
    · exact fun _ h => h
  · rw [if_neg hh]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ⟨[], by simp⟩, ?_, ?_, ?_⟩⟩
    · exact h.vcvis
    · exact h.ci0le
    · exact h.len
    · exact h.preVis
    · intro w hw
      rcases List.mem_cons.mp hw with m | m
      · exact m ▸ hu
      · exact h.doneVis w m
    · exact fun _ h => h
    · exact fun w hw => List.mem_cons_of_mem _ hw
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact fun _ h => h

theorem dloopF_br (c : Cfg W) (k0 : Nat) (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → B0 k0 (rec v s) ∧ Rel s (rec v s)) (u : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → B0 k0 (dloopF c rec u g k i s) ∧ Rel s (dloopF c rec u g k i s) := by
  intro k
  induction k with
  | zero => intro i s h; exact ⟨h, Rel.refl s⟩
  | succ k ih =>
    intro i s h
    unfold dloopF
    cases hg : (frameKids c g u s)[i]? with
    | none => exact ⟨h, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨h1, r1⟩ := same_br k0 h (childPre_same c g u v s)
        obtain ⟨h2, r2⟩ := hrec v _ h1
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g u v s)))
        obtain ⟨h4, r4⟩ := ih (i + 1) _ h3
        exact ⟨h4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ h

theorem dvisit_br (c : Cfg W) (k0 : Nat) :
    ∀ (n : Nat) (u : W) (s : DS W), B0 k0 s → B0 k0 (dvisit c n u s) ∧ Rel s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h; exact ⟨h, Rel.refl s⟩
  | succ n ih =>
    intro u s h
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 u s h
    obtain ⟨h2, r2⟩ := dloopF_br c k0 (dvisit c n) ih u _ _ _ _ h1
    have hu2 : u ∈ (dloopF c (dvisit c n) u (dEnter c u s).1 c.bud 0 (dEnter c u s).2).vis := r2.vis u hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 u _ h2 hu2
    exact ⟨h3, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
