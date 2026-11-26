module

public import SccReach.Proof.NuutilaTree2

/-! X03: list lemmas for the stack pops and the counting argument of the early exit. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- `popUntil` splits the list at the first occurrence of `v`. -/
theorem popUntil_spec (v : Fin n) : ∀ (l : List (Fin n)), v ∈ l →
    ∃ A', (popUntil v l).1 = A' ++ [v] ∧ v ∉ A' ∧ l = A' ++ v :: (popUntil v l).2
  | [], h => by simp at h
  | x :: t, h => by
    by_cases e : x = v
    · subst e
      refine ⟨[], ?_, ?_, ?_⟩ <;> simp [popUntil]
    · have hvt : v ∈ t := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨A', h1, h2, h3⟩ := popUntil_spec v t hvt
      refine ⟨x :: A', ?_, ?_, ?_⟩
      · simp [popUntil, e, h1]
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => e h.symm, h2⟩
      · simp only [popUntil, if_neg e]
        simp only [List.cons_append, List.cons.injEq, true_and]
        exact h3

/-- Two decompositions of a list by a predicate that is true on a prefix and false on the rest coincide. -/
theorem split_unique {α : Type} (p : α → Prop) :
    ∀ (X s0 A R : List α), X ++ s0 = A ++ R → (∀ x ∈ X, p x) → (∀ x ∈ s0, ¬ p x) → (∀ x ∈ A, p x) →
      (∀ x ∈ R, ¬ p x) → X = A ∧ s0 = R
  | [], s0, A, R, h, _, h0, hA, _ => by
    cases A with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons a A' =>
      have hm : a ∈ s0 := by
        have : s0 = a :: A' ++ R := by simpa using h
        rw [this]; simp
      exact absurd (hA a (by simp)) (h0 a hm)
  | x :: X', s0, A, R, h, hX, h0, hA, hR => by
    cases A with
    | nil =>
      have hm : x ∈ R := by
        have : x :: X' ++ s0 = R := by simpa using h
        rw [← this]; simp
      exact absurd (hX x (by simp)) (hR x hm)
    | cons a A' =>
      have h' : x = a ∧ X' ++ s0 = A' ++ R := by simpa using h
      obtain ⟨rfl, h2⟩ := h'
      obtain ⟨h3, h4⟩ := split_unique p X' s0 A' R h2 (fun y hy => hX y (List.mem_cons_of_mem _ hy)) h0
        (fun y hy => hA y (List.mem_cons_of_mem _ hy)) hR
      exact ⟨by rw [h3], h4⟩

/-- A duplicate-free list contained in a list is not longer. -/
theorem nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (l T : List α), l.Nodup → (∀ x ∈ l, x ∈ T) → l.length ≤ T.length
  | [], T, _, _ => by simp
  | a :: l, T, hnd, hsub => by
    have haT : a ∈ T := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have h1 : l.length ≤ (T.erase a).length := nodup_len_le l (T.erase a) hnd'.2 (fun x hx => by
      have hxa : x ≠ a := fun e => hnd'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hsub x (List.mem_cons_of_mem _ hx)))
    have h2 := List.length_erase_of_mem haT
    have h3 : 0 < T.length := List.length_pos_of_mem haT
    simp only [List.length_cons]
    omega

end Nuutila

end

end SccReach
