module

public import LNF.Reducible.DfsDeletionSemantics

public section

/-! `min` of python tuples: the fold-based `minPair` / `minCand` return an element that no list
    element is strictly below.  This is the minimality of the chosen trigger tuple, the starting point
    of the trigger-minimality argument behind AN. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u v
variable {W : Type u} [DecidableEq W]

/-- first-minimal fold: no element is strictly below the result (strict weak order) -/
theorem foldl_min {α : Type v} (lt : α → α → Bool) (irr : ∀ x, lt x x = false)
    (asy : ∀ x y, lt x y = true → lt y x = false)
    (nt : ∀ x y z, lt x z = true → lt x y = true ∨ lt y z = true) :
    ∀ (l : List α) (a0 : α), ∃ m, l.foldl (fun m b => if lt b m then b else m) a0 = m ∧
      (m = a0 ∨ m ∈ l) ∧ ∀ e, (e = a0 ∨ e ∈ l) → lt e m = false := by
  intro l
  induction l with
  | nil =>
    intro a0
    refine ⟨a0, rfl, Or.inl rfl, ?_⟩
    intro e he
    rcases he with h | h
    · subst h; exact irr _
    · exact absurd h (by simp)
  | cons b l ih =>
    intro a0
    obtain ⟨m, hm, hmem, hmin⟩ := ih (if lt b a0 then b else a0)
    refine ⟨m, by simpa [List.foldl] using hm, ?_, ?_⟩
    · rcases hmem with h | h
      · by_cases hb : lt b a0 = true
        · simp only [hb, if_true] at h; exact Or.inr (h ▸ List.mem_cons_self)
        · simp only [hb] at h; exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro e he
      by_cases hb : lt b a0 = true
      · simp only [hb, if_true] at hmin
        rcases he with h | h
        · subst h
          cases hc : lt e m with
          | false => rfl
          | true =>
            rcases nt e b m hc with h1 | h2
            · rw [asy b e hb] at h1; exact absurd h1 (by simp)
            · rw [hmin b (Or.inl rfl)] at h2; exact absurd h2 (by simp)
        · rcases List.mem_cons.mp h with h | h
          · exact hmin e (Or.inl h)
          · exact hmin e (Or.inr h)
      · have hb' : lt b a0 = false := by simpa using hb
        simp only [hb'] at hmin
        simp only [hb', Bool.false_eq_true, if_false] at hmin
        rcases he with h | h
        · exact hmin e (Or.inl h)
        · rcases List.mem_cons.mp h with h | h
          · subst h
            cases hc : lt e m with
            | false => rfl
            | true =>
              rcases nt e a0 m hc with h1 | h2
              · rw [hb'] at h1; exact absurd h1 (by simp)
              · rw [hmin a0 (Or.inl rfl)] at h2; exact absurd h2 (by simp)
          · exact hmin e (Or.inr h)

/-- the minimal pair: no list element is strictly below it -/
theorem minPair_min (c : Cfg W) (l : List (Nat × W)) (m : Nat × W) (h : minPair c l = some m) :
    m ∈ l ∧ ∀ e ∈ l, keyLt c e m = false := by
  cases l with
  | nil => simp [minPair] at h
  | cons a l =>
    simp only [minPair, Option.some.injEq] at h
    obtain ⟨m', hm', hmem, hmin⟩ := foldl_min (keyLt c)
      (by intro x; simp [keyLt])
      (by intro x y; simp only [keyLt, decide_eq_true_eq, decide_eq_false_iff_not]; intro h; omega)
      (by intro x y z; simp only [keyLt, decide_eq_true_eq]; intro h; omega) l a
    rw [hm'] at h
    subst h
    refine ⟨?_, fun e he => hmin e ?_⟩
    · rcases hmem with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons.mp he

/-- the minimal candidate tuple (python compares labels, so `lab` is injective) -/
theorem minCand_min (c : Cfg W) (hinj : ∀ x y : W, c.lab x = c.lab y → x = y)
    (l : List (Nat × W × Nat × W)) (m : Nat × W × Nat × W) (h : minCand c l = some m) :
    m ∈ l ∧ ∀ e ∈ l, candLt c e m = false := by
  have hp : ∀ x y : W, (x = y) = (c.lab x = c.lab y) := fun x y =>
    propext ⟨fun e => e ▸ rfl, hinj x y⟩
  cases l with
  | nil => simp [minCand] at h
  | cons a l =>
    simp only [minCand, Option.some.injEq] at h
    obtain ⟨m', hm', hmem, hmin⟩ := foldl_min (candLt c)
      (by intro x; simp only [candLt, hp]; simp)
      (by intro x y; simp only [candLt, hp, decide_eq_true_eq, decide_eq_false_iff_not]; intro h; omega)
      (by intro x y z; simp only [candLt, hp, decide_eq_true_eq]; intro h; omega) l a
    rw [hm'] at h
    subst h
    refine ⟨?_, fun e he => hmin e ?_⟩
    · rcases hmem with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons.mp he

end LNF.Reducible.DfsDel
