module

public import LNF.Irreducible.SteensgaardRecursion

public section

/-! Steensgaard's region recursion: the lower-bound family (round M05, `irred:inline:steensgaard_recursion`, part 2).

`k` nested two-entry irreducible loops (FIXES I17/I19): the root `0` enters the pair `{1, 2}` (`a_0 = 1`,
`b_0 = 2`); the pair `a_i = 2i+1`, `b_i = 2i+2` has the edges `a_i ↔ b_i`, the forward chain edges
`a_i → a_{i+1}`, `b_i → b_{i+1}` and the back edges `a_{i+1} → a_i`, `b_{i+1} → b_i`.  Steensgaard's recursion on
this graph makes one call on every region `R_i = {x | 2i < x ≤ 2k}`, `i < k`: the call on `R_i` cuts the in-edges of
its two entries `a_i, b_i` and finds the component `R_{i+1}` (`family_reg`).  So the recursion has `k` nested
calls on regions of `2(k - i)` vertices (`SteenFamilyCount`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The family graph on the vertices `0 .. 2k`. -/
@[expose] def famE (k : Nat) (x y : Nat) : Prop :=
  (x = 0 ∧ 1 ≤ k ∧ (y = 1 ∨ y = 2)) ∨
  (1 ≤ x ∧ x ≤ 2 * k ∧ ((x % 2 = 1 ∧ y = x + 1) ∨ (x % 2 = 0 ∧ y + 1 = x))) ∨
  (1 ≤ x ∧ x + 2 ≤ 2 * k ∧ y = x + 2) ∨
  (3 ≤ x ∧ x ≤ 2 * k ∧ y + 2 = x)

/-- The region of the `i`-th call. -/
@[expose] def famR (k i x : Nat) : Prop := 2 * i < x ∧ x ≤ 2 * k

/-- The cut set of the `i`-th call: the entries of the enclosing regions. -/
@[expose] def famA (i x : Nat) : Prop := 0 < x ∧ x ≤ 2 * i

theorem famE_target {k x y : Nat} (h : famE k x y) : 1 ≤ y ∧ y ≤ 2 * k := by
  simp only [famE] at h
  omega

theorem fam_reach_up {k i : Nat} :
    ∀ v, 2 * i + 3 ≤ v → v ≤ 2 * k →
      Reach (cutE (famE k) (famA (i + 1))) (2 * i + 3) v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro lo hi
    by_cases e1 : v = 2 * i + 3
    · rw [e1]; exact Reach.refl
    · by_cases e2 : v = 2 * i + 4
      · rw [e2]
        refine Reach.tail Reach.refl ⟨?_, ?_⟩
        · unfold famE; omega
        · unfold famA; omega
      · have p := ih (v - 2) (by omega) (by omega) (by omega)
        refine Reach.tail p ⟨?_, ?_⟩
        · unfold famE; omega
        · unfold famA; omega

theorem fam_reach_down {k i : Nat} :
    ∀ v, 2 * i + 3 ≤ v → v ≤ 2 * k →
      Reach (cutE (famE k) (famA (i + 1))) v (2 * i + 3) := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro lo hi
    by_cases e1 : v = 2 * i + 3
    · rw [e1]; exact Reach.refl
    · by_cases e2 : v = 2 * i + 4
      · have : Reach (cutE (famE k) (famA (i + 1))) (2 * i + 3) (2 * i + 3) := Reach.refl
        rw [e2]
        exact reach_trans (Reach.tail Reach.refl ⟨by unfold famE; omega, by unfold famA; omega⟩) this
      · have p := ih (v - 2) (by omega) (by omega) (by omega)
        exact reach_trans (Reach.tail Reach.refl ⟨by unfold famE; omega, by unfold famA; omega⟩) p

theorem fam_scc {k i : Nat} (hi : i + 1 < k) (v : Nat) :
    SccIn (cutE (famE k) (famA (i + 1))) (2 * i + 3) v ↔ famR k (i + 1) v := by
  constructor
  · rintro ⟨p, _⟩
    have key : ∀ y, Reach (cutE (famE k) (famA (i + 1))) (2 * i + 3) y → famR k (i + 1) y := by
      intro y py
      induction py with
      | refl => unfold famR; omega
      | tail _ e _ =>
        obtain ⟨e1, e2⟩ := e
        have := famE_target e1
        unfold famA at e2
        unfold famR
        omega
    exact key v p
  · intro h
    unfold famR at h
    exact ⟨fam_reach_up v (by omega) (by omega), fam_reach_down v (by omega) (by omega)⟩

theorem fam_entries {k i : Nat} (hi : i + 1 < k) (x : Nat) :
    Entries (cutE (famE k) (famA i)) 0 (famR k i) x ↔ x = 2 * i + 1 ∨ x = 2 * i + 2 := by
  constructor
  · rintro ⟨hx, h⟩
    unfold famR at hx
    rcases h with h | ⟨f, nf, ef, _⟩
    · omega
    · unfold famR at nf
      unfold famE at ef
      omega
  · intro h
    refine ⟨by unfold famR; omega, Or.inr ?_⟩
    by_cases i0 : i = 0
    · refine ⟨0, by unfold famR; omega, ?_, by unfold famA; omega⟩
      unfold famE
      omega
    · refine ⟨x - 2, by unfold famR; omega, ?_, by unfold famA; omega⟩
      unfold famE
      omega

/-- **Every `R_i`, `i < k`, is a call of the recursion** (started on the outermost region `R_0`, root `0`). -/
theorem family_reg (k : Nat) :
    ∀ i, i < k → SteenReg (famE k) 0 (famR k 0) (famA i) (famR k i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have e : famA 0 = fun _ => False := by
      funext x; apply propext; unfold famA; constructor
      · intro h; omega
      · intro h; exact h.elim
    rw [e]
    exact SteenReg.top
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    have eA : (fun x => famA i x ∨ Entries (cutE (famE k) (famA i)) 0 (famR k i) x) = famA (i + 1) := by
      funext x
      apply propext
      rw [fam_entries (by omega) x]
      unfold famA
      omega
    have ch := SteenReg.child (c := 2 * i + 3) (famR k (i + 1)) prev (by unfold famR; omega)
      (fun v => by
        rw [eA]
        exact (fam_scc (by omega) v).symm)
      (by
        rw [eA]
        left
        exact ⟨2 * i + 3, 2 * i + 4, by unfold famR; omega, by unfold famR; omega, by omega⟩)
    rw [eA] at ch
    exact ch

end LNF.Irreducible
