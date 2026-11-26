module

public import LNF.Reducible.DfsInsertionNest

public section

/-! `GP`: every graph-search vertex other than the target `t` hangs under a visited graph-search
    vertex.  Preserved by every call, with no chain argument: a pull hangs the new vertex under the
    running graph frame, and the clearing of a graph frame's children at its entry never touches a
    graph-search vertex, whose parent is already visited while the entered frame is not. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def GP (c : Cfg W) (q : PState W) : Prop :=
  ∀ v ∈ q.s.gs, v = c.t ∨ ∃ w, q.par v = some w ∧ w ∈ q.s.gs ∧ w ∈ q.s.vis

theorem gp_pull (c : Cfg W) (q : PState W) (u v : W) (hu : u ∈ q.s.gs ∧ u ∈ q.s.vis) (h : GP c q) :
    GP c (pull q u v) := by
  intro v' m
  have m' : v' ∈ v :: q.s.gs := m
  by_cases e : v' = v
  · right
    refine ⟨u, ?_, List.mem_cons_of_mem _ hu.1, hu.2⟩
    show setPar q.par v u v' = some u
    simp [setPar, e]
  · have m2 : v' ∈ q.s.gs := by
      rcases List.mem_cons.mp m' with h1 | h1
      · exact absurd h1 e
      · exact h1
    rcases h v' m2 with h1 | ⟨w, hw, hg, hv⟩
    · exact Or.inl h1
    · right
      refine ⟨w, ?_, List.mem_cons_of_mem _ hg, hv⟩
      show setPar q.par v u v' = some w
      simp [setPar, e, hw]

theorem childStep_gp (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, v ∉ q.s.vis → GP c q → GP c (rec v q))
    (g : Bool) (u v : W) (q : PState W) (h : GP c q) (hu : g = true → u ∈ q.s.gs ∧ u ∈ q.s.vis) :
    GP c (childStep c rec g u v q) := by
  cases g with
  | false =>
    unfold childStep
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hc
      exact hrec v q (by simpa using (Bool.and_eq_true_iff.mp hc).2) h
    · exact h
  | true =>
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [childStep_pull c rec u v q hc]
      have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact hrec v _ hnv (gp_pull c q u v (hu rfl) h)
    · rw [childStep_skip c rec u v q hc]
      exact h

theorem fold_gp (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, v ∉ q.s.vis → GP c q → GP c (f v q))
    (hk : ∀ v q, v ∉ q.s.vis → PKeep q (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, GP c acc → (g = true → u ∈ acc.s.gs ∧ u ∈ acc.s.vis) →
      GP c (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h _; exact h
  | cons v rest ih =>
    intro acc h hu
    simp only [List.foldl_cons]
    have pk := childStep_pkeep c f hk g u v acc
    exact ih _ (childStep_gp c f hf g u v acc h hu) (fun e => ⟨pk.1 u (hu e).1, pk.2.1 u (hu e).2⟩)

theorem visit_gp (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis → GP c p →
    GP c (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _ h; exact h
  | succ n ih =>
    intro u p hu h
    have pexit : ∀ q : PState W, GP c q → GP c (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq v m
      have m' : v ∈ q.s.gs := by rw [← exitStep_gs u q.s]; exact m
      rcases hq v m' with h1 | ⟨w, hw, hg, hv⟩
      · exact Or.inl h1
      · right
        refine ⟨w, hw, ?_, ?_⟩
        · show w ∈ (exitStep u q.s).gs
          rw [exitStep_gs]; exact hg
        · show w ∈ (exitStep u q.s).vis
          rw [exitStep_vis]; exact hv
    have hent : ∀ v w, p.par v = some w → w ∈ p.s.gs → w ∈ p.s.vis →
        w ∈ (enterStep c.t u p.s).gs ∧ w ∈ (enterStep c.t u p.s).vis := by
      intro v w _ hg hv
      exact ⟨by rw [enterStep_gs]; exact hg, enterStep_vis c.t u p.s w hv⟩
    simp only [visit]
    split
    · rename_i hg
      have hug : u ∈ p.s.gs := by
        have := of_decide_eq_true hg
        rwa [enterStep_gs] at this
      have h2 : GP c (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v m
        have m' : v ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
        rcases h v m' with h1 | ⟨w, hw, hg', hv⟩
        · exact Or.inl h1
        · right
          have hne : p.par v ≠ some u := by
            rw [hw]; intro e
            have := Option.some.inj e
            exact hu (by rw [← this]; exact hv)
          refine ⟨w, ?_, hent v w hw hg' hv⟩
          show clearKids c.root p.par u v = some w
          unfold clearKids
          rw [ite_eq_right hne]; exact hw
      exact pexit _ (fold_gp c (visit c n) (fun v q hv hq => ih v q hv hq)
        (fun v q hv => visit_pkeep c n v q hv) _ u (c.gsucc u) _ h2
        (fun _ => ⟨by show u ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact hug,
          enterStep_visited c.t u p.s⟩))
    · rename_i hg
      have h1 : GP c (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
        intro v m
        have m' : v ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
        rcases h v m' with h1 | ⟨w, hw, hg', hv⟩
        · exact Or.inl h1
        · exact Or.inr ⟨w, hw, hent v w hw hg' hv⟩
      exact pexit _ (fold_gp c (visit c n) (fun v q hv hq => ih v q hv hq)
        (fun v q hv => visit_pkeep c n v q hv) _ u (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ h1
        (fun e => by simp at e; exact absurd (by simpa using e) hg))

end LNF.Reducible.DfsIns
