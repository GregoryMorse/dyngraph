module

public import LNF.Reducible.DfsInsertionStamps

public section

/-! Event order: whenever `(z,false)` and `(z,true)` are both logged, the new `pre z` is
    smaller than the new `post z`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def OrdS (s : IState W) : Prop :=
  ∀ z, (z, false) ∈ s.log → (z, true) ∈ s.log → s.pre z < s.post z

theorem ordS_enter (c0 : Nat) (t u : W) (s : IState W) (hG : InsInv c0 s) (hF : ∀ v, (v, true) ∈ s.log → v ∈ s.vis)
    (hu : u ∉ s.vis) (h : OrdS s) : OrdS (enterStep t u s) := by
  by_cases g : s.pre t ≤ s.pre u
  · intro z m1 m2
    simp only [enterStep, g, ite_true] at m1 m2 ⊢
    have m2' : (z, true) ∈ s.log := by
      rcases List.mem_append.mp m2 with m | m
      · exact m
      · simp at m
    have hzu : z ≠ u := fun e => hu (by rw [← e]; exact hF z m2')
    have m1' : (z, false) ∈ s.log := by
      rcases List.mem_append.mp m1 with m | m
      · exact m
      · simp at m
        exact absurd m hzu
    rw [upd_other _ _ _ _ hzu]
    exact h z m1' m2'
  · intro z m1 m2
    simp only [enterStep, g, ite_false] at m1 m2 ⊢
    exact h z m1 m2

theorem ordS_exit (c0 : Nat) (u : W) (s : IState W) (hG : InsInv c0 s) (h : OrdS s) :
    OrdS (exitStep u s) := by
  by_cases g : s.post u ≤ s.chi
  · intro z m1 m2
    simp only [exitStep, g, ite_true] at m1 m2 ⊢
    have m1' : (z, false) ∈ s.log := by
      rcases List.mem_append.mp m1 with m | m
      · exact m
      · simp at m
    by_cases hzu : z = u
    · subst hzu
      rw [upd_same]
      have := (hG.range _ m1').2
      simpa [stamp] using this
    · have m2' : (z, true) ∈ s.log := by
        rcases List.mem_append.mp m2 with m | m
        · exact m
        · simp at m
          exact absurd m hzu
      rw [upd_other _ _ _ _ hzu]
      exact h z m1' m2'
  · intro z m1 m2
    simp only [exitStep, g, ite_false] at m1 m2 ⊢
    exact h z m1 m2

theorem ordI_childStep (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, Good c.c0 q → v ∉ q.s.vis → OrdS q.s → OrdS (rec v q).s)
    (g : Bool) (u v : W) (q : PState W) (hq : Good c.c0 q) (h : OrdS q.s) :
    OrdS (childStep c rec g u v q).s := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact hrec v q hq hv h
    · rw [if_neg hc]; exact h
  · simp only [ite_true]
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have hq' : Good c.c0 (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs },
          setPar q.par v u⟩ : PState W) := by
        obtain ⟨⟨a, b, c', d, e⟩, f⟩ := hq
        exact ⟨⟨a, b, c', d, e⟩, f⟩
      exact hrec v _ hq' hv h
    · rw [if_neg hc]; exact h

theorem visit_ord (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), Good c.c0 p →
    u ∉ p.s.vis → OrdS p.s → OrdS (visit c n u p).s := by
  intro n
  induction n with
  | zero => intro u p _ _ h; exact h
  | succ n ih =>
    intro u p hp hu ho
    have e1 := enter_rel c p u hp hu
    have o1 := ordS_enter c.c0 c.t u p.s hp.1 hp.2 hu ho
    have key : ∀ p2 : PState W, p2.s = enterStep c.t u p.s → Good c.c0 p2 → ∀ (g : Bool) (kids : List W),
        OrdS (exitStep u (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s) := by
      intro p2 hs2 g2 g kids
      have F := fold_inv c (visit c n) g u (fun q => Good c.c0 q ∧ OrdS q.s)
        (fun v q hq => ⟨(childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw)
            g u v q hq.1).1,
          ordI_childStep c (visit c n) (fun w q' hq' hw ho' => ih w q' hq' hw ho') g u v q hq.1 hq.2⟩)
        kids p2 ⟨g2, by rw [hs2]; exact o1⟩
      exact ordS_exit c.c0 u _ F.1.1 F.2
    simp only [visit]
    split
    · exact key ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ rfl e1.1 _ _
    · exact key _ rfl e1.1 _ _

end LNF.Reducible.DfsIns
