module

public import LNF.Reducible.DfsInsertionGraph

public section

/-! Parent-map provenance: an unvisited vertex keeps an old parent, was re-hung to the root,
    or is queued in `gs` (pulled under a graph frame, entered immediately). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def PI3 (root : W) (par0 : W → Option W) (q : PState W) : Prop :=
  ∀ v w, q.par v = some w → v ∉ q.s.vis → w = root ∨ par0 v = some w ∨ v ∈ q.s.gs

theorem childStep_pi3 (c : Cfg W) (par0 : W → Option W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, PI3 c.root par0 q → PI3 c.root par0 (rec v q)) (g : Bool) (u v : W)
    (q : PState W) (h : PI3 c.root par0 q) : PI3 c.root par0 (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q h
    · exact h
  · simp only [ite_true]
    split
    · apply hrec
      intro x w m nv
      unfold setPar at m
      by_cases e : x = v
      · right; right; subst e; exact List.mem_cons_self
      · simp only [e, ite_false] at m
        rcases h x w m nv with r | r | r
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ r))
    · exact h

theorem fold_pi3 (c : Cfg W) (par0 : W → Option W) (f : W → PState W → PState W)
    (hf : ∀ v q, PI3 c.root par0 q → PI3 c.root par0 (f v q)) (g : Bool) (u : W)
    (kids : List W) :
    ∀ acc : PState W, PI3 c.root par0 acc →
      PI3 c.root par0 (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h; exact h
  | cons v rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (childStep_pi3 c par0 f hf g u v acc h)

theorem visit_pi3 (c : Cfg W) (par0 : W → Option W) : ∀ (n : Nat) (u : W) (p : PState W),
    PI3 c.root par0 p → PI3 c.root par0 (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p h; exact h
  | succ n ih =>
    intro u p h
    simp only [visit]
    have h1 : PI3 c.root par0 (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro v w m nv
      have := h v w m (fun mem => nv (enterStep_vis c.t u p.s v mem))
      rw [show (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.gs = p.s.gs from enterStep_gs c.t u p.s]
      exact this
    have pexit : ∀ q : PState W, PI3 c.root par0 q →
        PI3 c.root par0 (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq v w m nv
      have : v ∉ q.s.vis := by rw [exitStep_vis] at nv; exact nv
      rw [show (⟨exitStep u q.s, q.par⟩ : PState W).s.gs = q.s.gs from exitStep_gs u q.s]
      exact hq v w m this
    split
    · have h2 : PI3 c.root par0 (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v w m nv
        unfold clearKids at m
        by_cases e : p.par v = some u
        · simp only [e, ite_true, Option.some.injEq] at m
          exact Or.inl m.symm
        · simp only [e, ite_false] at m
          exact h1 v w m nv
      exact pexit _ (fold_pi3 c par0 (visit c n) ih _ u (c.gsucc u) _ h2)
    · exact pexit _ (fold_pi3 c par0 (visit c n) ih _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ h1)

@[expose] def PTot (root : W) (q : PState W) : Prop := ∀ v, v ≠ root → ∃ w, q.par v = some w

theorem childStep_ptot (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, PTot c.root q → PTot c.root (rec v q)) (g : Bool) (u v : W)
    (q : PState W) (h : PTot c.root q) : PTot c.root (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q h
    · exact h
  · simp only [ite_true]
    split
    · apply hrec
      intro x hx
      by_cases e : x = v
      · exact ⟨u, by simp [setPar, e]⟩
      · obtain ⟨w, hw⟩ := h x hx
        exact ⟨w, by simp [setPar, e, hw]⟩
    · exact h

theorem fold_ptot (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, PTot c.root q → PTot c.root (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PTot c.root acc →
      PTot c.root (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h; exact h
  | cons v rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (childStep_ptot c f hf g u v acc h)

theorem visit_ptot (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W),
    PTot c.root p → PTot c.root (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p h; exact h
  | succ n ih =>
    intro u p h
    simp only [visit]
    have h1 : PTot c.root (⟨enterStep c.t u p.s, p.par⟩ : PState W) := h
    have pexit : ∀ q : PState W, PTot c.root q →
        PTot c.root (⟨exitStep u q.s, q.par⟩ : PState W) := fun q hq => hq
    split
    · have h2 : PTot c.root (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v hv
        obtain ⟨w, hw⟩ := h v hv
        by_cases e : p.par v = some u
        · exact ⟨c.root, by show clearKids c.root p.par u v = _; unfold clearKids; rw [if_pos e]⟩
        · exact ⟨w, by show clearKids c.root p.par u v = _; unfold clearKids; rw [if_neg e]; exact hw⟩
      exact pexit _ (fold_ptot c (visit c n) ih _ u (c.gsucc u) _ h2)
    · exact pexit _ (fold_ptot c (visit c n) ih _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ h1)

end LNF.Reducible.DfsIns
