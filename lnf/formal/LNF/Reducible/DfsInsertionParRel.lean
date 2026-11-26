module

public import LNF.Reducible.DfsInsertionStamps

public section

/-! How the parent map evolves: an unvisited vertex's parent after a call is its old parent,
    the root (re-hung), or the vertex is queued in `gs`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def PRel (root : W) (p q : PState W) : Prop :=
  (∀ g ∈ p.s.gs, g ∈ q.s.gs) ∧ (∀ x ∈ p.s.vis, x ∈ q.s.vis) ∧
    ∀ x, x ∉ q.s.vis → q.par x = p.par x ∨ q.par x = some root ∨ x ∈ q.s.gs

theorem prel_refl (root : W) (p : PState W) : PRel root p p :=
  ⟨fun _ m => m, fun _ m => m, fun _ _ => Or.inl rfl⟩

theorem prel_trans (root : W) {p q r : PState W} (h1 : PRel root p q) (h2 : PRel root q r) :
    PRel root p r := by
  refine ⟨fun g m => h2.1 g (h1.1 g m), fun x m => h2.2.1 x (h1.2.1 x m), ?_⟩
  intro x nx
  have nxq : x ∉ q.s.vis := fun m => nx (h2.2.1 x m)
  rcases h2.2.2 x nx with e | e | e
  · rcases h1.2.2 x nxq with e' | e' | e'
    · exact Or.inl (e.trans e')
    · exact Or.inr (Or.inl (e.trans e'))
    · exact Or.inr (Or.inr (h2.1 x e'))
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

theorem prel_pull (root : W) (p : PState W) (u v : W) (mx : Nat) :
    PRel root p ⟨{ p.s with chi := mx, gs := v :: p.s.gs }, setPar p.par v u⟩ := by
  refine ⟨fun g m => List.mem_cons_of_mem _ m, fun _ m => m, ?_⟩
  intro x nx
  by_cases e : x = v
  · exact Or.inr (Or.inr (by rw [e]; exact List.mem_cons_self))
  · left
    simp [setPar, e]

theorem childStep_prel (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, PRel c.root q (rec v q)) (g : Bool) (u v : W) (q : PState W) :
    PRel c.root q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q
    · exact prel_refl _ _
  · simp only [ite_true]
    split
    · exact prel_trans _ (prel_pull c.root q u v _) (hrec v _)
    · exact prel_refl _ _

theorem fold_prel (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, PRel c.root q (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PRel c.root acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc; exact prel_refl _ _
  | cons v rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact prel_trans _ (childStep_prel c f hf g u v acc) (ih _)

theorem visit_prel (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W),
    PRel c.root p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p; exact prel_refl _ _
  | succ n ih =>
    intro u p
    simp only [visit]
    have h1 : PRel c.root p (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨fun g m => by
          show g ∈ (enterStep c.t u p.s).gs
          rw [enterStep_gs]; exact m,
        fun x m => enterStep_vis c.t u p.s x m,
        fun x nx => Or.inl rfl⟩
    have pexit : ∀ q : PState W, PRel c.root q (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q
      refine ⟨fun g m => ?_, fun x m => ?_, fun x nx => Or.inl rfl⟩
      · show g ∈ (exitStep u q.s).gs
        rw [exitStep_gs]; exact m
      · show x ∈ (exitStep u q.s).vis
        rw [exitStep_vis]; exact m
    split
    · have h2 : PRel c.root (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        refine ⟨fun _ m => m, fun _ m => m, fun x nx => ?_⟩
        show clearKids c.root p.par u x = p.par x ∨ _ ∨ _
        unfold clearKids
        by_cases e : p.par x = some u
        · right; left; simp [e]
        · left; simp [e]
      exact prel_trans _ h1 (prel_trans _ h2 (prel_trans _ (fold_prel c (visit c n) ih _ u
        (c.gsucc u) _) (pexit _)))
    · exact prel_trans _ h1 (prel_trans _ (fold_prel c (visit c n) ih _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _) (pexit _))

end LNF.Reducible.DfsIns
